/* Fork test: two processes on localhost exercise the co-op protocol
 * (handshake + room code, lockstep input, ping/pong, emote) without the
 * game data. Build: gcc -Iruntime runtime/tests/netplay_test.c runtime/netplay.c
 * Run:  ./netplay_test host 17845 KEBUN /tmp/host-saves &
 *       ./netplay_test guest 17845 KEBUN /tmp/guest-saves
 * A guest with the wrong room code must be refused (exit 3). */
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
int platform_poll_quit(void) { return 0; }

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: %s host|guest PORT ROOM SAVEDIR\n", argv[0]); return 2; }
    int host = !strcmp(argv[1], "host");
    int port = atoi(argv[2]);
    snprintf(g_cfg.save_dir, sizeof g_cfg.save_dir, "%s", argv[4]);
    memset(g_ram, 0x5A, sizeof g_ram);          /* identical RAM: hashes must match */
    netplay_set_room(argv[3]);
    if (host) netplay_host(port);
    else { char addr[64]; snprintf(addr, sizeof addr, "127.0.0.1:%d", port); netplay_join(addr); }
    int bank = 1;
    if (!netplay_start(&bank, argv[4])) {
        printf("%s refused: %s\n", argv[1], netplay_status(NULL));
        return 3;
    }
    uint16_t mine = host ? 0x0010 : 0x0020, last = 0;
    for (int f = 0; f < 180; f++) {
        if (f == 70) netplay_send_emote(host ? 0 : 1);
        last = netplay_frame(f, mine);
        usleep(2000);
    }
    printf("%s active=%d ping_ms=%d combined=%04x status=%s\n",
           argv[1], netplay_active(), netplay_ping_ms(), last, netplay_status(NULL));
    int ok = netplay_active() && netplay_ping_ms() >= 0 && last == 0x0030;
    netplay_quit();
    return ok ? 0 : 1;
}
