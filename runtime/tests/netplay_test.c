/* Fork test: N processes on localhost exercise the co-op protocol
 * (handshake + room code, player ids, lockstep input relay, ping/pong,
 * emote) without the game data.
 * Build: gcc -Iruntime runtime/tests/netplay_test.c runtime/netplay.c
 * Run 4 farmers: ./netplay_test host 17845 KEBUN /tmp/host-saves 4 &
 *                ./netplay_test guest 17845 KEBUN /tmp/g1-saves &
 *                ./netplay_test guest 17845 KEBUN /tmp/g2-saves &
 *                ./netplay_test guest 17845 KEBUN /tmp/g3-saves
 * Each farmer holds buttons 0x10<<id; every process must see all of them.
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

void log_msg(int level, const char *fmt, ...) { (void)level; (void)fmt; }
uint32_t machine_hash(uint32_t h) { return h; }
uint8_t *memcard_data(int slot) { (void)slot; return card; }
void p2_leave(void) {}
void p2_leave_player(int id) { (void)id; }
int platform_poll_quit(void) { return 0; }

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: %s host|guest PORT ROOM SAVEDIR [PLAYERS]\n", argv[0]); return 2; }
    int host = !strcmp(argv[1], "host");
    int port = atoi(argv[2]);
    int players = argc > 5 ? atoi(argv[5]) : 2;
    snprintf(g_cfg.save_dir, sizeof g_cfg.save_dir, "%s", argv[4]);
    memset(g_ram, 0x5A, sizeof g_ram);          /* identical RAM: hashes must match */
    netplay_set_room(argv[3]);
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
    for (int f = 0; f < 180; f++) {
        if (f == 70) netplay_send_emote(id);
        last = netplay_frame(f, mine);
        usleep(2000);
    }
    uint16_t want = 0;
    int seen_ok = 1;
    for (int i = 0; i < count; i++) {
        want |= (uint16_t)(0x10 << i);
        if (netplay_player_buttons(i) != (uint16_t)(0x10 << i)) seen_ok = 0;
    }
    printf("%s id=%d players=%d active=%d ping_ms=%d combined=%04x seen=%04x%04x%04x%04x status=%s\n",
           argv[1], id, count, netplay_active(), netplay_ping_ms(), last,
           netplay_player_buttons(0), netplay_player_buttons(1),
           netplay_player_buttons(2), netplay_player_buttons(3), netplay_status(NULL));
    fflush(stdout);
    usleep(500000);   /* stay in the session until everyone has finished their frames */
    int ok = netplay_active() && netplay_ping_ms() >= 0 && last == want && seen_ok &&
             count == (host ? players : count) && id >= 0 && id < count;
    netplay_quit();
    return ok ? 0 : 1;
}
