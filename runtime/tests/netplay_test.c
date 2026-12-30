/* Fork test: N processes on localhost exercise the co-op protocol
 * (handshake + room code, player ids, lockstep input relay, ping/pong,
 * emote, and stage 3: names/roster, chat, per-farmer ping, the sidecar
 * handover) without the game data.
 * Build: gcc -Iruntime runtime/tests/netplay_test.c runtime/netplay.c
 * Run 4 farmers: ./netplay_test host 17845 KEBUN /tmp/host-saves 4 Budi &
 *                ./netplay_test guest 17845 KEBUN /tmp/g1-saves 4 Sari &
 *                ./netplay_test guest 17845 KEBUN /tmp/g2-saves 4 Joko &
 *                ./netplay_test guest 17845 KEBUN /tmp/g3-saves 4 Rina
 * Each farmer holds buttons 0x10<<id; every process must see all of them,
 * every name, a ping for every farmer, and the last farmer's chat line.
 * A guest with the wrong room code is refused (exit 3) and the host
 * keeps waiting for a guest with the right code. */
#include "psx.h"
#include <string.h>
#include <unistd.h>

Config g_cfg;
uint8_t g_ram[0x200000];
volatile int g_quit;
int g_log_level, g_p2_enabled, g_p2_demo, g_p2_online, g_split;
uint16_t g_p2_buttons;
static uint8_t card[128 * 1024];
static int pending_calls;

void log_msg(int level, const char *fmt, ...) { (void)level; (void)fmt; }
uint32_t machine_hash(uint32_t h) { return h; }
uint8_t *memcard_data(int slot) { (void)slot; return card; }
void p2_leave(void) {}
void p2_leave_player(int id) { (void)id; }
void p2_set_pending_carried(int id, const uint8_t *carried) { (void)id; (void)carried; pending_calls++; }
void p2_carried_snapshot(uint8_t out[3][P2_CARRIED_SIZE]) { memset(out, 0, 3 * P2_CARRIED_SIZE); }
int platform_poll_quit(void) { return 0; }

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: %s host|guest PORT ROOM SAVEDIR [PLAYERS] [NAME]\n", argv[0]); return 2; }
    int host = !strcmp(argv[1], "host");
    int port = atoi(argv[2]);
    int players = argc > 5 ? atoi(argv[5]) : 2;
    const char *name = argc > 6 ? argv[6] : "";
    snprintf(g_cfg.save_dir, sizeof g_cfg.save_dir, "%s", argv[4]);
    memset(g_ram, 0x5A, sizeof g_ram);          /* identical RAM: hashes must match */
    netplay_set_room(argv[3]);
    netplay_set_name(name);
    if (host) { netplay_set_players(players); netplay_host(port); }
    else { char addr[64]; snprintf(addr, sizeof addr, "127.0.0.1:%d", port); netplay_join(addr); }
    int bank = 1;
    if (!netplay_start(&bank, argv[4])) {
        printf("%s refused: %s\n", argv[1], netplay_status(NULL));
        fflush(stdout);
        return 3;
    }
    int id = netplay_player_id(), count = netplay_player_count();
    uint16_t mine = (uint16_t)(0x10 << id), last = 0;
    for (int f = 0; f < 240; f++) {
        if (f == 70) netplay_send_emote(id);
        if (f == 90 && id == count - 1) netplay_send_chat("halo-kebun dari petani terakhir");
        last = netplay_frame(f, mine);
        usleep(2000);
    }
    uint16_t want = 0;
    int seen_ok = 1, names_ok = 1, pings_ok = 1;
    for (int i = 0; i < count; i++) {
        want |= (uint16_t)(0x10 << i);
        if (netplay_player_buttons(i) != (uint16_t)(0x10 << i)) seen_ok = 0;
        if (!netplay_player_name(i)[0]) names_ok = 0;
        if (netplay_player_ping_ms(i) < 0) pings_ok = 0;
    }
    if (name[0] && strcmp(netplay_player_name(id), name)) names_ok = 0;
    int chat_ok = strstr(netplay_last_chat(), "halo-kebun") != NULL;
    printf("%s id=%d players=%d active=%d ping_ms=%d combined=%04x seen=%04x%04x%04x%04x "
           "names=%s/%s/%s/%s pings=%d/%d/%d/%d chat=%s pending=%d status=%s\n",
           argv[1], id, count, netplay_active(), netplay_ping_ms(), last,
           netplay_player_buttons(0), netplay_player_buttons(1),
           netplay_player_buttons(2), netplay_player_buttons(3),
           netplay_player_name(0), netplay_player_name(1),
           netplay_player_name(2), netplay_player_name(3),
           netplay_player_ping_ms(0), netplay_player_ping_ms(1),
           netplay_player_ping_ms(2), netplay_player_ping_ms(3),
           netplay_last_chat(), pending_calls, netplay_status(NULL));
    fflush(stdout);
    usleep(500000);   /* stay in the session until everyone has finished their frames */
    int ok = netplay_active() && netplay_ping_ms() >= 0 && last == want && seen_ok &&
             names_ok && pings_ok && chat_ok && pending_calls == 3 &&
             count == (host ? players : count) && id >= 0 && id < count;
    netplay_quit();
    return ok ? 0 : 1;
}
