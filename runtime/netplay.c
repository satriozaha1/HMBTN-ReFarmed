/* Online co-op (netplay): up to four copies of the game, one on each PC, kept in lockstep.
 *
 * The emulation is deterministic (a recorded session replays exactly from the same memory card
 * and the same pad input), so it is enough that every copy starts alike and gets the same pad
 * input on every frame. The host sends its memory cards and the settings that change what the
 * game does to every guest; then each player sends its own buttons for frame f + delay while
 * running frame f. Guests send to the host, the host relays every player's input to the other
 * guests, and a frame only runs once every active player's input for it has arrived.
 * Every second everyone sends a hash of the game's RAM: different hashes mean copies drifted.
 *
 * Star topology: the host holds one TCP connection per guest (port 7845), a guest holds one
 * connection to the host. After the handshake every message is 12 bytes (see send_msg_to);
 * the value field of INPUT/BYE carries the player id (host 0, guests 1..3), HASH carries the
 * sender id in the buttons field, EMOTE packs emote | sender id << 8. Guests play on copies
 * of the host's cards in saves/netplay, so their own saves are never touched. A guest that
 * drops is marked gone (its input reads 0) and the rest play on; if the host drops, guests
 * go on alone.
 *
 * Fork satriozaha1: NET_VERSION 5 added MSG_PING/MSG_PONG (round-trip shown in the status)
 * and a desync log (netplay-desync.log); 6 added a room code (--room CODE) and MSG_EMOTE
 * (Shift+1..4); 7 generalises to four players (--players N on the host, default 2).
 * Status messages are in Indonesian. The room code is a shared secret against strangers
 * joining first, not encryption: traffic stays plaintext, so a private network
 * (Radmin/ZeroTier) is still advised. Farmers 3-4 are not drawn by the game yet: this is
 * the protocol stage, g_p2_buttons still carries player 1 for the existing second farmer. */
#include "psx.h"
#ifdef _WIN32
#include <winsock2.h>
#include <ws2tcpip.h>
typedef SOCKET sock_t;
#define close_sock closesocket
#else
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <time.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <sys/select.h>
#include <sys/socket.h>
#include <unistd.h>
typedef int sock_t;
#define INVALID_SOCKET (-1)
#define close_sock close
#endif

#define NET_VERSION 7   /* fork: 5 = PING/PONG, 6 = room+EMOTE, 7 = up to 4 players (upstream 4) */
#define MAX_PLAYERS 4
#define RING 256                /* frames of input kept (more than any delay) */
#define HASH_EVERY 60
#define HASH_SLOTS (RING / HASH_EVERY + 2)
#define TIMEOUT_MS 15000
#define CARDS_TIMEOUT_MS 300000  /* the host waits this long for a guest to get its cards */

enum { MSG_INPUT = 1, MSG_HASH = 2, MSG_BYE = 3, MSG_PING = 4, MSG_PONG = 5, MSG_EMOTE = 6 };

static sock_t conns[MAX_PLAYERS];   /* host: conns[guest id]; guest: conns[0] is the host link */
static int role;                /* 0 off, 1 host, 2 guest */
static int active;              /* connected and in lockstep */
static int delay = 3;
static int port = 7845;
static int want_players = 2;    /* host: --players N (2..4) */
static int player_count = 1;    /* players in this session, host included */
static int player_id;           /* 0 host, 1..3 guests */
static int player_gone[MAX_PLAYERS];
static char host_addr[256];
static char room_code[32];      /* --room CODE; empty = no code required (host) */
static uint16_t inputs[MAX_PLAYERS][RING];
static int upto[MAX_PLAYERS];   /* input known for frames <= this, per player */
static uint16_t last_buttons[MAX_PLAYERS];
static uint32_t local_hash[HASH_SLOTS];
static int local_hash_f[HASH_SLOTS];
static uint32_t remote_hash[MAX_PLAYERS][HASH_SLOTS];
static int remote_hash_f[MAX_PLAYERS][HASH_SLOTS];
static char status[96];
static int status_dirty;
static int desynced;
static int desync_logged;       /* mismatches written to netplay-desync.log (capped) */
static int ping_ms = -1;        /* smoothed round-trip time, -1 = not measured yet */
static uint8_t rx[MAX_PLAYERS][64];
static int rx_n[MAX_PLAYERS];

static void set_status(const char *s) {
    snprintf(status, sizeof status, "%s", s);
    status_dirty = 1;
    LOGI("netplay: %s", s);
}

const char *netplay_status(int *changed) {
    if (changed) { *changed = status_dirty; status_dirty = 0; }
    return role ? status : NULL;
}

int netplay_role(void) { return role; }
int netplay_active(void) { return active; }
int netplay_ping_ms(void) { return active ? ping_ms : -1; }
int netplay_player_count(void) { return active ? player_count : 1; }
int netplay_player_id(void) { return player_id; }
uint16_t netplay_player_buttons(int id) {
    return (id >= 0 && id < MAX_PLAYERS && !player_gone[id]) ? last_buttons[id] : 0;
}

/* --host PORT / --join ADDRESS[:PORT] / --netdelay N / --players N */
void netplay_host(int p) { role = 1; if (p > 0) port = p; }
void netplay_join(const char *a) {
    const char *c = strrchr(a, ':');
    role = 2;
    if (c && !strchr(c + 1, ']') && strchr(a, ':') == c) {   /* "addr:port" (not a bare IPv6 address) */
        snprintf(host_addr, sizeof host_addr, "%.*s", (int)(c - a), a);
        port = atoi(c + 1);
    } else {
        snprintf(host_addr, sizeof host_addr, "%s", a);
    }
    if (host_addr[0] == '[') {                                /* "[v6]:port" */
        size_t n = strlen(host_addr);
        memmove(host_addr, host_addr + 1, n);
        if (n > 1 && host_addr[n - 2] == ']') host_addr[n - 2] = 0;
    }
}
void netplay_set_delay(int d) { delay = d < 1 ? 1 : d > 30 ? 30 : d; }
void netplay_set_players(int n) { want_players = n < 2 ? 2 : n > MAX_PLAYERS ? MAX_PLAYERS : n; }
void netplay_set_room(const char *code) {
    snprintf(room_code, sizeof room_code, "%s", code ? code : "");
    for (char *c = room_code; *c; c++) if (*c == ' ' || *c == '\n') *c = '_';
}
static const char *emote_text(int id) {
    static const char *t[] = { "Halo!", "Kerja bagus!", "Tolong!", "Istirahat dulu yuk" };
    return t[id & 3];
}
void netplay_send_emote(int id);   /* below, after send_msg_to */

/* ------------------------------------------------------------------ socket helpers */
static int closing(void) {      /* the player closed the window while waiting */
    if (!g_cfg.headless && platform_poll_quit()) g_quit = 1;
    return g_quit;
}

static uint64_t now_ms(void) {
#ifdef _WIN32
    return GetTickCount64();
#else
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000u + (uint64_t)t.tv_nsec / 1000000u;
#endif
}

static int would_block(void) {
#ifdef _WIN32
    return WSAGetLastError() == WSAEWOULDBLOCK;
#else
    return errno == EAGAIN || errno == EWOULDBLOCK || errno == EINTR;
#endif
}

/* wait until any live connection is readable (or the one connection, for a guest) */
static int wait_readable(int ms) {
    fd_set r;
    struct timeval tv = { ms / 1000, (ms % 1000) * 1000 };
    FD_ZERO(&r);
    int top = -1;
    for (int i = 0; i < MAX_PLAYERS; i++)
        if (conns[i] != INVALID_SOCKET) { FD_SET(conns[i], &r); if ((int)conns[i] > top) top = (int)conns[i]; }
    if (top < 0) return 0;
    return select(top + 1, &r, NULL, NULL, &tv) > 0;
}

static int wait_writable(sock_t s, int ms) {
    fd_set w;
    struct timeval tv = { ms / 1000, (ms % 1000) * 1000 };
    FD_ZERO(&w);
    FD_SET(s, &w);
    return select((int)s + 1, NULL, &w, NULL, &tv) > 0;
}

/* also on the non-blocking socket of the game: a full send buffer (the cards still on their way
 * over a slow link) is waited out, not taken for a lost connection */
static int send_all_to(sock_t s, const void *p, int n) {
    const char *c = p;
    while (n > 0) {
        int k = send(s, c, n, 0);
        if (k < 0 && would_block()) {
            if (!wait_writable(s, TIMEOUT_MS)) return 0;
            continue;
        }
        if (k <= 0) return 0;
        c += k;
        n -= k;
    }
    return 1;
}

/* blocking read of exactly n bytes from one connection (handshake only) */
static int recv_wait_from(sock_t s, void *p, int n, int ms) {
    char *c = p;
    while (n > 0) {
        int waited = 0;
        for (;;) {
            fd_set r;
            struct timeval tv = { 0, 50000 };
            FD_ZERO(&r);
            FD_SET(s, &r);
            if (select((int)s + 1, &r, NULL, NULL, &tv) > 0) break;
            if (closing() || (waited += 50) > ms) return 0;
        }
        int k = recv(s, c, n, 0);
        if (k <= 0) return 0;
        c += k;
        n -= k;
    }
    return 1;
}

static int recv_line_from(sock_t s, char *out, int n, int ms) {
    int i = 0;
    while (i < n - 1) {
        if (!recv_wait_from(s, out + i, 1, ms)) return 0;
        if (out[i] == '\n') break;
        i++;
    }
    out[i] = 0;
    return 1;
}

static void put32(uint8_t *p, uint32_t v) { p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8); p[2] = (uint8_t)(v >> 16); p[3] = (uint8_t)(v >> 24); }
static uint32_t get32(const uint8_t *p) { return p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24; }

static void peer_gone(int id, const char *why);
static void drop_all(const char *why);

static void send_msg_to(int conn, int type, uint16_t buttons, uint32_t frame, uint32_t value) {
    if (conns[conn] == INVALID_SOCKET) return;
    uint8_t m[12] = { (uint8_t)type, 0, (uint8_t)buttons, (uint8_t)(buttons >> 8) };
    put32(m + 4, frame);
    put32(m + 8, value);
    if (active && !send_all_to(conns[conn], m, 12)) {
        if (role == 1) peer_gone(conn, "Coop: seorang petani terputus, yang lain lanjut");
        else drop_all("Coop: koneksi putus (main sendiri)");
    }
}

/* host: to every guest except `except` (-1 = all). guest: to the host. */
static void broadcast(int except, int type, uint16_t buttons, uint32_t frame, uint32_t value) {
    if (role == 2) { send_msg_to(0, type, buttons, frame, value); return; }
    for (int i = 1; i < player_count; i++)
        if (i != except && !player_gone[i]) send_msg_to(i, type, buttons, frame, value);
}

static int any_guest_left(void) {
    for (int i = 1; i < player_count; i++) if (!player_gone[i]) return 1;
    return 0;
}

/* a guest left or dropped: its input reads 0 from now on, the rest play on */
static void peer_gone(int id, const char *why) {
    if (id <= 0 || id >= MAX_PLAYERS || player_gone[id]) return;
    player_gone[id] = 1;
    last_buttons[id] = 0;
    if (conns[id] != INVALID_SOCKET) { close_sock(conns[id]); conns[id] = INVALID_SOCKET; }
    rx_n[id] = 0;
    p2_leave_player(id);            /* that farmer's things back in the storages */
    if (role == 1) {
        broadcast(id, MSG_BYE, 0, 0, (uint32_t)id);
        if (!any_guest_left()) { active = 0; ping_ms = -1; }
    }
    if (why) set_status(why);
}

/* the whole session ends here: guest lost the host, or the host is shutting down */
static void drop_all(const char *why) {
    for (int i = 0; i < MAX_PLAYERS; i++)
        if (conns[i] != INVALID_SOCKET) { close_sock(conns[i]); conns[i] = INVALID_SOCKET; }
    if (active && role == 1) p2_leave();
    active = 0;
    ping_ms = -1;
    if (why) set_status(why);
}

/* both sides must run a build of the same sources (another one would drift): tools/compile.py
 * hashes the runtime and the recompiled code into HMBTN_BUILD_ID, the same on any PC */
#ifndef HMBTN_BUILD_ID
#define HMBTN_BUILD_ID 0
#endif
#define BUILD_TEXT2(x) #x
#define BUILD_TEXT(x) BUILD_TEXT2(x)
/* ... also as text in the executable, where the launcher reads it without running it */
__attribute__((used)) static const char build_tag[] = "HMBTN-BUILD " BUILD_TEXT(HMBTN_BUILD_ID);

unsigned netplay_build_id(void) { return HMBTN_BUILD_ID; }

void netplay_send_emote(int id) {
    if (!active) return;
    broadcast(-1, MSG_EMOTE, 0, 0, (uint32_t)(id & 3) | (uint32_t)player_id << 8);
    char t[96];
    snprintf(t, sizeof t, "Coop: kamu (petani %d): %s", player_id + 1, emote_text(id));
    set_status(t);
}

static uint32_t ram_hash(void) {
    const uint32_t *w = (const uint32_t *)ram_ptr(0x80000000u);
    uint32_t h = 2166136261u;
    for (int i = 0; i < 0x200000 / 4; i++) h = (h ^ w[i]) * 16777619u;
    return machine_hash(h);         /* the second machine's too, the farmers apart */
}


/* ------------------------------------------------------------------ start */
static const char *card_name(char *out, size_t n, const char *dir, int b) {
    if (b == 0) snprintf(out, n, "%s/card1.mcd", dir);
    else snprintf(out, n, "%s/card1_%d.mcd", dir, b + 1);
    return out;
}

/* the settings that change what the game does: both sides must use the host's */
static void settings_line(char *s, size_t n) {
    snprintf(s, n, "fastcd=%d autoslot=%d quickui=%d ws=%d:%d skipscenes=%d textspeed=%d overclock=%d emptybag=%d "
             "earlycabinet=%d cropwalk=%d fastcard=%d fastload=%d p2=%d cheats=%d:%d:%d:%d:%d:%d split=%d staminabar=%d bulkfood=%d spritehire=%d sturdygreenhouse=%d biggreenhouse=%d buildorder=%d runthrough=%d precisecull=%d spritechair=%d dualshock=%d randomnames=%d shipreach=%d friendpage=%d birthdays=%d bellherd=%d animalmarks=%d doorreach=%d mailmark=%d tvmark=%d spritespeed=%d nowilddog=%d eggreach=%d bagstack=%d shipopen=%d eggmarks=%d outfitshop=%d bigfridge=%d edgefill=%d mapext=%d pileamount=%d dogfollow=%d petstats=%d festivalwool=%d clockspeed=%d spriteskill=%d shopcount=%d hardmode=%d horsetown=%d queenbed=%d giftback=%d swapitem=%d\n", g_cfg.fast_cd, g_cfg.autoslot, g_cfg.quickui,
             g_cfg.ws_w, g_cfg.ws_h, g_cfg.skipscenes, g_cfg.textspeed, g_cfg.overclock, g_cfg.emptybag, g_cfg.earlycabinet, g_cfg.cropwalk, g_cfg.fastcard,
             g_cfg.fastload, g_p2_enabled, g_cfg.cheat_money, g_cfg.cheat_stamina, g_cfg.cheat_clock, g_cfg.cheat_bag,
             g_cfg.cheat_items, g_cfg.cheat_tools, g_split, g_cfg.staminabar, g_cfg.bulkfood, g_cfg.spritehire, g_cfg.sturdygreenhouse, g_cfg.biggreenhouse, g_cfg.buildorder, g_cfg.runthrough, g_cfg.precisecull, g_cfg.spritechair, g_cfg.dualshock, g_cfg.randomnames, g_cfg.shipreach, g_cfg.friendpage, g_cfg.birthdays, g_cfg.bellherd, g_cfg.animalmarks, g_cfg.doorreach, g_cfg.mailmark, g_cfg.tvmark, g_cfg.spritespeed, g_cfg.nowilddog, g_cfg.eggreach, g_cfg.bagstack, g_cfg.shipopen, g_cfg.eggmarks, g_cfg.outfitshop, g_cfg.bigfridge, g_cfg.edgefill, g_cfg.mapext, g_cfg.pileamount, g_cfg.dogfollow, g_cfg.petstats, g_cfg.festivalwool, g_cfg.clockspeed, g_cfg.spriteskill, g_cfg.shopcount, g_cfg.hardmode, g_cfg.horsetown, g_cfg.queenbed, g_cfg.giftback, g_cfg.swapitem);
}

static void apply_settings(const char *s) {
    sscanf(s, "fastcd=%d autoslot=%d quickui=%d ws=%d:%d skipscenes=%d textspeed=%d overclock=%d emptybag=%d "
           "earlycabinet=%d cropwalk=%d fastcard=%d fastload=%d p2=%d cheats=%d:%d:%d:%d:%d:%d split=%d staminabar=%d bulkfood=%d spritehire=%d sturdygreenhouse=%d biggreenhouse=%d buildorder=%d runthrough=%d precisecull=%d spritechair=%d dualshock=%d randomnames=%d shipreach=%d friendpage=%d birthdays=%d bellherd=%d animalmarks=%d doorreach=%d mailmark=%d tvmark=%d spritespeed=%d nowilddog=%d eggreach=%d bagstack=%d shipopen=%d eggmarks=%d outfitshop=%d bigfridge=%d edgefill=%d mapext=%d pileamount=%d dogfollow=%d petstats=%d festivalwool=%d clockspeed=%d spriteskill=%d shopcount=%d hardmode=%d horsetown=%d queenbed=%d giftback=%d swapitem=%d", &g_cfg.fast_cd, &g_cfg.autoslot, &g_cfg.quickui,
           &g_cfg.ws_w, &g_cfg.ws_h, &g_cfg.skipscenes, &g_cfg.textspeed, &g_cfg.overclock, &g_cfg.emptybag, &g_cfg.earlycabinet, &g_cfg.cropwalk,
           &g_cfg.fastcard, &g_cfg.fastload, &g_p2_enabled, &g_cfg.cheat_money, &g_cfg.cheat_stamina,
           &g_cfg.cheat_clock, &g_cfg.cheat_bag, &g_cfg.cheat_items, &g_cfg.cheat_tools, &g_split, &g_cfg.staminabar, &g_cfg.bulkfood, &g_cfg.spritehire, &g_cfg.sturdygreenhouse, &g_cfg.biggreenhouse, &g_cfg.buildorder, &g_cfg.runthrough, &g_cfg.precisecull, &g_cfg.spritechair, &g_cfg.dualshock, &g_cfg.randomnames, &g_cfg.shipreach, &g_cfg.friendpage, &g_cfg.birthdays, &g_cfg.bellherd, &g_cfg.animalmarks, &g_cfg.doorreach, &g_cfg.mailmark, &g_cfg.tvmark, &g_cfg.spritespeed, &g_cfg.nowilddog, &g_cfg.eggreach, &g_cfg.bagstack, &g_cfg.shipopen, &g_cfg.eggmarks, &g_cfg.outfitshop, &g_cfg.bigfridge, &g_cfg.edgefill, &g_cfg.mapext, &g_cfg.pileamount, &g_cfg.dogfollow, &g_cfg.petstats, &g_cfg.festivalwool, &g_cfg.clockspeed, &g_cfg.spriteskill, &g_cfg.shopcount, &g_cfg.hardmode, &g_cfg.horsetown, &g_cfg.queenbed, &g_cfg.giftback, &g_cfg.swapitem);
    g_p2_demo = 0;
}


static sock_t host_listen(void) {
    char t[96];
    struct sockaddr_in6 a;
    sock_t ls = socket(AF_INET6, SOCK_STREAM, 0);
    int no = 0, yes = 1;
    if (ls == INVALID_SOCKET) return INVALID_SOCKET;
    setsockopt(ls, IPPROTO_IPV6, IPV6_V6ONLY, (const char *)&no, sizeof no);   /* IPv4 and IPv6 */
    setsockopt(ls, SOL_SOCKET, SO_REUSEADDR, (const char *)&yes, sizeof yes);
    memset(&a, 0, sizeof a);
    a.sin6_family = AF_INET6;
    a.sin6_port = htons((uint16_t)port);
    if (bind(ls, (struct sockaddr *)&a, sizeof a) != 0 || listen(ls, MAX_PLAYERS) != 0) {
        close_sock(ls);
        snprintf(t, sizeof t, "Coop: port %d sedang dipakai", port);
        set_status(t);
        return INVALID_SOCKET;
    }
    return ls;
}

static sock_t host_accept_one(sock_t ls, int joined) {
    char t[96];
    snprintf(t, sizeof t, "Coop: menunggu petani masuk (%d/%d, port %d)...", joined, want_players, port);
    set_status(t);
    for (;;) {
        fd_set r;
        struct timeval tv = { 0, 50000 };
        FD_ZERO(&r);
        FD_SET(ls, &r);
        if (select((int)ls + 1, &r, NULL, NULL, &tv) > 0) {
            sock_t s = accept(ls, NULL, NULL);
            if (s != INVALID_SOCKET) return s;
        }
        if (closing()) return INVALID_SOCKET;
    }
}

static int guest_connect(void) {
    char t[320], ps[16];
    struct addrinfo hints, *res = NULL, *ai;
    memset(&hints, 0, sizeof hints);
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;
    snprintf(ps, sizeof ps, "%d", port);
    snprintf(t, sizeof t, "Coop: menghubungkan ke %s:%d...", host_addr, port);
    set_status(t);
    for (int tries = 0; tries < 20 && !closing(); tries++) {   /* the host may still be starting */
        if (getaddrinfo(host_addr, ps, &hints, &res) != 0) { set_status("Coop: alamat tidak ditemukan"); return 0; }
        for (ai = res; ai; ai = ai->ai_next) {
            conns[0] = socket(ai->ai_family, ai->ai_socktype, ai->ai_protocol);
            if (conns[0] == INVALID_SOCKET) continue;
            if (connect(conns[0], ai->ai_addr, (int)ai->ai_addrlen) == 0) break;
            close_sock(conns[0]);
            conns[0] = INVALID_SOCKET;
        }
        freeaddrinfo(res);
        if (conns[0] != INVALID_SOCKET) return 1;
        for (int w = 0; w < 10 && !closing(); w++) {   /* half a second */
#ifdef _WIN32
            Sleep(50);
#else
            usleep(50000);
#endif
        }
    }
    set_status("Coop: tidak bisa menghubungi host");
    return 0;
}

static void set_nonblocking(sock_t s) {
#ifdef _WIN32
    u_long nb = 1; ioctlsocket(s, FIONBIO, &nb);
#else
    fcntl(s, F_SETFL, fcntl(s, F_GETFL) | O_NONBLOCK);
#endif
}

/* host side of one guest's handshake; 1 = guest ready, 0 = refused/dropped (keep waiting) */
static int host_guest_handshake(sock_t s, int id, int bank, uint32_t me) {
    char line[1024];
    unsigned v = 0, h = 0;
    char guest_room[32] = "";
    if (!recv_line_from(s, line, sizeof line, TIMEOUT_MS) ||
        sscanf(line, "HMBTN-NETPLAY %u %x %31s", &v, &h, guest_room) < 2) return 0;
    if (room_code[0] && strcmp(guest_room, room_code)) {
        send_all_to(s, "ERR room\n", 9);
        set_status("Coop: seorang calon petani ditolak, kode room tidak sama");
        return 0;
    }
    if (v != NET_VERSION || h != me) {
        snprintf(line, sizeof line, "ERR version %08x\n", me);
        send_all_to(s, line, (int)strlen(line));
        set_status("Coop: seorang calon petani ditolak, versi game berbeda");
        return 0;
    }
    snprintf(line, sizeof line, "OK %d %d %d %d\n", delay, bank, id, want_players);
    if (!send_all_to(s, line, (int)strlen(line))) return 0;
    settings_line(line, sizeof line);
    if (!send_all_to(s, line, (int)strlen(line))) return 0;
    set_status("Coop: mengirim save ke petani yang baru masuk...");
    for (int i = 0; i < CARD_BANKS; i++) {
        char p[1200];
        uint8_t n4[4];
        uint8_t *data = NULL;
        long n = 0;
        FILE *f = fopen(card_name(p, sizeof p, g_cfg.save_dir, i), "rb");
        if (i == bank - 1) {                   /* the card in slot 1 as it is now (maybe not written yet) */
            data = memcard_data(0);
            n = 128 * 1024;
        } else if (f) {
            fseek(f, 0, SEEK_END);
            n = ftell(f);
            fseek(f, 0, SEEK_SET);
            data = malloc((size_t)n);
            if (fread(data, 1, (size_t)n, f) != (size_t)n) n = 0;
        }
        if (f) fclose(f);
        put32(n4, (uint32_t)n);
        int ok = send_all_to(s, n4, 4) && (!n || send_all_to(s, data, (int)n));
        if (data && i != bank - 1) free(data);
        if (!ok) return 0;
    }
    if (!recv_line_from(s, line, sizeof line, CARDS_TIMEOUT_MS) || strcmp(line, "READY")) return 0;
    return 1;
}

/* Connects and makes every copy start alike. Guests call it before opening their memory cards
 * (they get the host's), the host after (it sends them). *bank is the 1-based card in slot 1.
 * The host waits until --players farmers have joined and are ready, then sends START to all.
 * Returns 0 when there is no co-op (then the game runs alone as usual). */
int netplay_start(int *bank, const char *guest_dir) {
    char line[1024];  /* the settings line alone is ~500 letters */
    int yes = 1;
    for (int i = 0; i < MAX_PLAYERS; i++) {
        conns[i] = INVALID_SOCKET;
        player_gone[i] = 0;
        upto[i] = -1;
        last_buttons[i] = 0;
        rx_n[i] = 0;
        local_hash_f[i % HASH_SLOTS] = -1;
        for (int k = 0; k < HASH_SLOTS; k++) remote_hash_f[i][k] = -1;
    }
#ifdef _WIN32
    WSADATA wsa;
    if (WSAStartup(MAKEWORD(2, 2), &wsa) != 0) { set_status("Coop: jaringan tidak tersedia"); return 0; }
#else
    signal(SIGPIPE, SIG_IGN);
#endif
    uint32_t me = HMBTN_BUILD_ID;
    if (role == 2) {
        player_id = -1;
        if (!guest_connect()) { role = role && !g_quit ? role : 0; return 0; }
        setsockopt(conns[0], IPPROTO_TCP, TCP_NODELAY, (const char *)&yes, sizeof yes);
        snprintf(line, sizeof line, "HMBTN-NETPLAY %d %08x %s\n", NET_VERSION, me, room_code[0] ? room_code : "-");
        if (!send_all_to(conns[0], line, (int)strlen(line)) ||
            !recv_line_from(conns[0], line, sizeof line, TIMEOUT_MS)) { drop_all("Coop: host tidak merespons"); return 0; }
        if (strncmp(line, "OK ", 3)) {
            unsigned theirs = 0;
            if (sscanf(line, "ERR version %x", &theirs) == 1) {
                char why[160];
                snprintf(why, sizeof why, "Coop: versi game berbeda (punyamu: %08x, punya host: %08x)", me, theirs);
                drop_all(why);
            } else drop_all(!strcmp(line, "ERR version") ? "Coop: versi game berbeda (semua harus memakai build yang sama)"
                        : !strcmp(line, "ERR room") ? "Coop: kode room salah (samakan --room dengan host)"
                                                     : "Coop: host menolak koneksi");
            return 0;
        }
        int d = 0, b = 1, id = 1, count = 2;
        sscanf(line + 3, "%d %d %d %d", &d, &b, &id, &count);
        netplay_set_delay(d);
        *bank = b;
        player_id = id < 1 || id >= MAX_PLAYERS ? 1 : id;
        player_count = count < 2 || count > MAX_PLAYERS ? 2 : count;
        if (!recv_line_from(conns[0], line, sizeof line, TIMEOUT_MS)) { drop_all("Coop: koneksi terputus"); return 0; }
        apply_settings(line);
        set_status("Coop: menerima save dari host...");
        for (int i = 0; i < CARD_BANKS; i++) {      /* the host's cards, into saves/netplay */
            uint8_t n4[4];
            char p[1200];
            if (!recv_wait_from(conns[0], n4, 4, TIMEOUT_MS)) { drop_all("Coop: koneksi terputus"); return 0; }
            uint32_t n = get32(n4);
            card_name(p, sizeof p, guest_dir, i);
            if (n == 0) { remove(p); continue; }
            if (n > (1u << 20)) { drop_all("Coop: data tidak valid"); return 0; }
            uint8_t *data = malloc(n);
            if (!recv_wait_from(conns[0], data, (int)n, TIMEOUT_MS)) { free(data); drop_all("Coop: koneksi terputus"); return 0; }
            FILE *f = fopen(p, "wb");
            if (f) { fwrite(data, 1, n, f); fclose(f); }
            free(data);
        }
        if (!send_all_to(conns[0], "READY\n", 6)) { drop_all("Coop: koneksi terputus"); return 0; }
        snprintf(g_cfg.save_dir, sizeof g_cfg.save_dir, "%s", guest_dir);
        set_status("Coop: menunggu petani lain masuk...");
        if (!recv_line_from(conns[0], line, sizeof line, CARDS_TIMEOUT_MS) || strcmp(line, "START")) {
            drop_all("Coop: host tidak memulai permainan");
            return 0;
        }
    } else {
        player_id = 0;
        player_count = want_players;
        sock_t ls = host_listen();
        if (ls == INVALID_SOCKET) { role = role && !g_quit ? role : 0; return 0; }
        int joined = 1;
        while (joined < want_players) {
            sock_t s = host_accept_one(ls, joined);
            if (s == INVALID_SOCKET) { close_sock(ls); drop_all("Coop: dibatalkan"); return 0; }
            setsockopt(s, IPPROTO_TCP, TCP_NODELAY, (const char *)&yes, sizeof yes);
            if (host_guest_handshake(s, joined, *bank, me)) {
                conns[joined] = s;
                joined++;
            } else {
                close_sock(s);      /* refused: a stranger must not kill the lobby */
                if (closing()) { close_sock(ls); drop_all("Coop: dibatalkan"); return 0; }
            }
        }
        close_sock(ls);
        for (int i = 1; i < player_count; i++)
            if (!send_all_to(conns[i], "START\n", 6)) peer_gone(i, NULL);
        if (!any_guest_left()) { drop_all("Coop: semua petani terputus sebelum mulai"); return 0; }
    }
    for (int i = 0; i < MAX_PLAYERS; i++)
        if (conns[i] != INVALID_SOCKET) set_nonblocking(conns[i]);
    g_cfg.allow_fast_forward = 0;   /* Tab would only make the others wait */
    active = 1;
    atexit(netplay_quit);           /* the game quits with exit(): tell the others */
    snprintf(line, sizeof line, "Coop: %d petani terhubung, kamu petani %d (delay %d frame)",
             player_count, player_id + 1, delay);
    set_status(line);
    { extern int g_p2_online; g_p2_online = role; }   /* whose menu sounds are heard (p2.c) */
    return 1;
}

/* ------------------------------------------------------------------ per frame */
/* conn is the player id on the host, 0 (the host link) on a guest */
static void got_msg(int conn, const uint8_t *m) {
    uint32_t f = get32(m + 4), v = get32(m + 8);
    uint16_t buttons = (uint16_t)(m[2] | m[3] << 8);
    if (m[0] == MSG_INPUT) {
        int id = (int)v;
        if (role == 1) id = conn;               /* a guest only speaks for itself */
        if (id < 0 || id >= player_count || id == player_id) return;
        inputs[id][f % RING] = buttons;
        if ((int)f > upto[id]) upto[id] = (int)f;
        if (role == 1) broadcast(conn, MSG_INPUT, buttons, f, (uint32_t)id);
    } else if (m[0] == MSG_HASH) {
        int id = buttons;
        if (role == 1) id = conn;
        if (id < 0 || id >= player_count || id == player_id) return;
        int k = (int)(f / HASH_EVERY) % HASH_SLOTS;
        remote_hash[id][k] = v;
        remote_hash_f[id][k] = (int)f;
        if (role == 1) broadcast(conn, MSG_HASH, (uint16_t)id, f, v);
    } else if (m[0] == MSG_PING) {
        send_msg_to(conn, MSG_PONG, 0, f, v);   /* echo the sender's timestamp straight back */
    } else if (m[0] == MSG_PONG) {
        int rtt = (int)(uint32_t)((uint32_t)now_ms() - v);
        if (rtt >= 0 && rtt < 10000)
            ping_ms = ping_ms < 0 ? rtt : (ping_ms * 3 + rtt) / 4;
    } else if (m[0] == MSG_EMOTE) {
        int id = (int)(v >> 8);
        if (role == 1) { id = conn; broadcast(conn, MSG_EMOTE, 0, 0, (v & 3) | (uint32_t)id << 8); }
        char t[96];
        snprintf(t, sizeof t, "Coop: petani %d: %s", id + 1, emote_text((int)v));
        set_status(t);
    } else if (m[0] == MSG_BYE) {
        if (role == 1) {
            char t[96];
            snprintf(t, sizeof t, "Coop: petani %d keluar, yang lain lanjut", conn + 1);
            peer_gone(conn, t);
        } else if ((int)v == 0) {
            drop_all("Coop: host keluar (main sendiri)");
        } else if ((int)v < MAX_PLAYERS) {
            char t[96];
            snprintf(t, sizeof t, "Coop: petani %d keluar, yang lain lanjut", (int)v + 1);
            peer_gone((int)v, t);
        }
    }
}

static void pump_conn(int conn) {
    while (active && conns[conn] != INVALID_SOCKET) {
        int k = recv(conns[conn], (char *)rx[conn] + rx_n[conn], (int)sizeof rx[conn] - rx_n[conn], 0);
        if (k == 0) {
            if (role == 1) peer_gone(conn, "Coop: seorang petani keluar, yang lain lanjut");
            else drop_all("Coop: host keluar (main sendiri)");
            return;
        }
        if (k < 0) {
            if (would_block()) return;
            if (role == 1) peer_gone(conn, "Coop: seorang petani terputus, yang lain lanjut");
            else drop_all("Coop: host keluar atau koneksi putus (main sendiri)");
            return;
        }
        rx_n[conn] += k;
        int i = 0;
        for (; i + 12 <= rx_n[conn] && active; i += 12) got_msg(conn, rx[conn] + i);
        memmove(rx[conn], rx[conn] + i, (size_t)(rx_n[conn] - i));
        rx_n[conn] -= i;
    }
}

static void pump(void) {
    if (role == 2) { pump_conn(0); return; }
    for (int i = 1; i < player_count && active; i++)
        if (!player_gone[i]) pump_conn(i);
}

static void check_hash(int f) {
    int k = (f / HASH_EVERY) % HASH_SLOTS;
    if (local_hash_f[k] != f) return;
    for (int id = 0; id < player_count; id++) {
        if (id == player_id || player_gone[id] || remote_hash_f[id][k] != f) continue;
        if (local_hash[k] != remote_hash[id][k]) {
            if (desync_logged < 100) {          /* evidence, not just a status line */
                char path[1200];
                snprintf(path, sizeof path, "%s/netplay-desync.log", g_cfg.save_dir);
                FILE *log = fopen(path, "a");
                if (log) {
                    fprintf(log, "desync frame=%d player=%d remote_player=%d delay=%d ping_ms=%d build=%08x local=%08x remote=%08x\n",
                            f, player_id, id, delay, ping_ms,
                            netplay_build_id(), local_hash[k], remote_hash[id][k]);
                    fclose(log);
                }
                desync_logged++;
            }
            if (!desynced) {
                char t[96];
                desynced = 1;
                snprintf(t, sizeof t, "Coop: game tidak sinkron lagi (frame %d, lihat netplay-desync.log)", f);
                set_status(t);
            }
        }
        remote_hash_f[id][k] = -1;
    }
}

static int all_inputs_in(int frame) {
    for (int id = 0; id < player_count; id++) {
        if (id == player_id || player_gone[id]) continue;
        if (upto[id] < frame) return 0;
    }
    return 1;
}

/* The pad input for this frame: this player's buttons go out for frame + delay, and the frame
 * plays once every active player's buttons for it have arrived. Returns the host farmer's
 * buttons (player 1's go to g_p2_buttons; every player's are in netplay_player_buttons), or
 * the OR of everyone's when the second farmer is off, as before. */
uint16_t netplay_frame(int frame, uint16_t local) {
    if (!active) return local;
    if (frame % HASH_EVERY == 0) {     /* the state at the start of this frame, the same everywhere */
        int k = (frame / HASH_EVERY) % HASH_SLOTS;
        local_hash[k] = ram_hash();
        local_hash_f[k] = frame;
        broadcast(-1, MSG_HASH, (uint16_t)player_id, (uint32_t)frame, local_hash[k]);
    }
    if (frame == 0)
        for (int id = 0; id < MAX_PLAYERS; id++)
            for (int f = 0; f < delay; f++) inputs[id][f] = 0;   /* the first frames: nobody */
    inputs[player_id][(frame + delay) % RING] = local;
    upto[player_id] = frame + delay;
    broadcast(-1, MSG_INPUT, local, (uint32_t)(frame + delay), (uint32_t)player_id);
    if (frame % HASH_EVERY == HASH_EVERY / 2)    /* once a second, between the hashes */
        broadcast(-1, MSG_PING, 0, (uint32_t)frame, (uint32_t)now_ms());
    int waited = 0;
    static int waiting_shown;
    uint64_t t0 = now_ms();
    while (active && frame >= delay && !all_inputs_in(frame)) {
        pump();
        if (!active || all_inputs_in(frame)) break;
        wait_readable(2);
        if (closing()) { broadcast(-1, MSG_BYE, 0, 0, (uint32_t)player_id); drop_all("Coop: keluar"); break; }
        waited = (int)(now_ms() - t0);
        if (waited > TIMEOUT_MS) {
            if (role == 2) { drop_all("Coop: host berhenti merespons (main sendiri)"); break; }
            for (int id = 1; id < player_count; id++)   /* silent guests are gone, the rest play on */
                if (!player_gone[id] && upto[id] < frame)
                    peer_gone(id, "Coop: seorang petani berhenti merespons, yang lain lanjut");
            break;
        }
        if (waited > 1000 && !waiting_shown) { waiting_shown = 1; set_status("Coop: menunggu petani lain..."); }
    }
    pump();
    if (waiting_shown && active) {
        waiting_shown = 0;
        char t[96];
        snprintf(t, sizeof t, "Coop: %d petani terhubung lagi (delay %d frame)", player_count, delay);
        set_status(t);
    }
    if (frame >= HASH_EVERY) check_hash((frame / HASH_EVERY) * HASH_EVERY);
    if (active && !desynced && ping_ms >= 0 && frame % 120 == 0) {
        char t[96];
        snprintf(t, sizeof t, "Coop: %d petani, kamu petani %d (delay %d frame, ping %d ms)",
                 player_count, player_id + 1, delay, ping_ms);
        set_status(t);
    }
    if (!active) return local;
    for (int id = 0; id < MAX_PLAYERS; id++)
        last_buttons[id] = (frame < delay || (player_gone[id] && frame > upto[id])) ? 0 : inputs[id][frame % RING];
    if (player_count > 1) g_p2_buttons = last_buttons[1];
    if (frame < delay) return 0;
    if (g_p2_enabled) return last_buttons[0];   /* host farmer; farmer 2 is player 1, as before */
    uint16_t all = 0;
    for (int id = 0; id < player_count; id++) all |= last_buttons[id];
    return all;
}

void netplay_quit(void) {
    if (active) broadcast(-1, MSG_BYE, 0, 0, (uint32_t)player_id);
    for (int i = 0; i < MAX_PLAYERS; i++)
        if (conns[i] != INVALID_SOCKET) {
            shutdown(conns[i], 1);          /* the BYE reaches the others before the close */
            close_sock(conns[i]);
            conns[i] = INVALID_SOCKET;
        }
    active = 0;
}
