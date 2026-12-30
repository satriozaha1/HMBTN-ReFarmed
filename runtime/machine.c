/* The other machines (the farmers in different places): more copies of the game, each with RAM,
 * CPU, timers, CD, BIOS, pads, cards and sound chip of its own, running the area its farmer is
 * in while the first machine runs farmer 1's. Upstream had one such machine for farmer 2; fork
 * stage 2 generalises it to one machine per area the farmers are spread over (at most 4, one per
 * farmer): a machine's player is one farmer (its host), and the farmers in the same area are
 * extra farmers in it (p2.c), so farmers who meet again are in one machine and see each other.
 *
 * The recompiled game runs on the native stack (the platform's frame is called from inside the
 * game's code, at each vblank), so each machine has a stack of its own: the others run on fibers.
 * At each vblank the first machine stops, its state is put aside and each other machine's put in
 * its place in turn, and it runs till its own vblank; then the first goes on. What a machine
 * keeps is listed by each module (*_machine: the RAM, the CPU, ...); what all share stays (the
 * disc, the windows, the pads' buttons, the configuration). The other machines draw on the second
 * GPU (gpu_view2.c, g_gpu_route 2) in turn: each keeps that GPU's state aside (gs[]) while
 * another runs, and before the picture is shown the second GPU is given back the state of the
 * machine this PC's farmer is in (or of the second view's run, when that farmer is in the first
 * machine), so every window follows its own farmer. A machine apart has no window and is heard
 * only on its farmer's PC.
 *
 * --mirror (testing): the second machine starts at the boot as the first and gets the same
 * buttons; at each vblank the two are compared: everything must be the same.
 *
 * Parked: a machine can stop at the entry of the farm's frame (800C14A0, the hook
 * machine_farm_frame) and wait there while the others go on. To take it up again, the machine it
 * parts from, at the entry of its own farm's frame, gives it all its state: it goes on from
 * there as that machine does, with the parting farmer as its player. That is right only if the
 * native calls under the two hooks are the same ones (the game's functions keep everything in
 * the CPU struct and the RAM, but each returns to the native code that called it), so the two
 * chains of return addresses are compared first; if they differ, the next farm's frame is tried.
 * --mirror-park F / --mirror-resume F (testing): park at the first farm's frame after frame F,
 * take it up again at the first after the other F; the comparison goes on after that.
 *
 * Parting: an extra farmer through a door gets a parked machine of its own
 * (machine_split_request, taken up at the next farm's frame); a machine's player through a door
 * leaves the farmers with it behind in a parked machine that goes on from this frame's start,
 * kept while the player was at the door (machine_split_player). Meeting: when two machines are
 * on the same map, no door being taken and no menu or talk in the one that joins, that machine
 * parks at its next farm's frame and its farmers come back into the other machine where they
 * are. Fork stage 4: a way out (the town, the mountain) is a door like any other in any
 * area: a farmer apart takes one alone, and a machine's player taking one leaves the
 * farmers with it behind (machine_split_player); nobody is brought back any more
 * (machine_bring_back is kept unused). Story events are farmer 1's (p2.c). */
#include "psx.h"
#include "gpu.h"
#include "gte.h"
#if defined(_WIN32)
#include <windows.h>
#define MACHINE_FIBERS 1
#elif defined(__linux__)
#include <ucontext.h>
#include <execinfo.h>
#define MACHINE_FIBERS 1
#endif

#define MAXM 4                  /* machines: the first and one per other farmer */
int g_machine;
int g_mirror;
int g_split;
int g_machine_probe;
int g_heard;
static int route_first;                 /* the first's GPU route (1 with the second window) */
static int nmachines = 1;               /* machines there are, the first counted */
static int mstate[MAXM];                /* what each other machine does (below) */
static int host_farmer[MAXM];           /* its player: 0 farmer 1, 1..3 that farmer, -1 parked spare, -2 parked, joining */
static int members[MAXM];               /* the farmers in it, a bit each */
static int split_asked[MAXM];           /* a farmer parting from it through a door (its index), 0 none */
static int join_asked[MAXM];            /* it parks and its farmers join that machine (+1), 0 none */
static int join_beside[MAXM];           /* ... placed beside farmer 1 (it left the farm) */
static int join_members[MAXM];          /* the farmers it brings when it joins */
static int join_host[MAXM];             /* ... and which of them was its player */
static int parted_from[MAXM];           /* the machine it parted from (for the log) */
static int pending_src[MAXM];           /* machines parked whose farmers join this one at its next farm's frame (bits) */
static int become_id[MAXM];             /* the farmer who becomes its player when it is taken up */
static int become_members[MAXM];
static int farm_ran[MAXM];              /* each machine ran the farm's frame since the last world sync */
static int armed[MAXM];                 /* this farm's frame's start kept for its player's door */
static uint64_t armed_frame[MAXM];
static uint8_t *armed_state[MAXM];
static void *gs_armed[MAXM];
#define MAP 0x8009F790u                 /* the loaded area's map number (fixes.c) */
#define FRAME_STATE 0x800A0490u         /* 0: no door or way out being taken */
#define MENU_FLAGS 0x8006C844u          /* 08000000: a menu or a talk has the game */
#define PLAYER_FLAGS 0x80071A6Cu        /* +06C: 00800000 an event leads the player */

/* The world: what the save keeps, merged between the machines each farm's frame. Found by
 * comparing two RAMs with the farmers in different places: in 80070000-80080000 they differ only
 * in the player's struct, the farm module's state and a pointer at 70C8C, the clock and the
 * places of the things that move (the dog, ...); the places' own data is elsewhere, but for
 * 80070000-80070C88, which an area's load writes (and the two had the same there then). So a byte
 * there that only one machine changed since the last time goes to the others; changed by more
 * than one, the first machine's (then the lowest apart) stays. Left out: the player's struct
 * (each machine's own farmer: its money is all of theirs, added up, and its rucksack the
 * biggest), the farm module's state (70CC0), 70C88-70C8F, the player's extra animations.
 * The clock (the date, the hour, the minutes): see clock_seen. */
#define WORLD_LO 0x70000u
#define WORLD_N 0x10000u
enum { W_MERGE, W_SKIP, W_FIRST };
static uint8_t *world_kind, *world_seen;
#define GH_ROWS_AT 0x9B9E0u              /* the building picked at the carpenter's (buildorder.c, 16 bytes) and the
                                          * bigger greenhouse's rows 7-18 (greenhouse.c), out of the block */
#define GH_ROWS_N (0x9C400u + 1064u + 212u - GH_ROWS_AT)   /* ... the wide one's rows 19-37 (8009C400)
                                          * and the shipping bin's list (shipbin.c, 8009C828) */
static uint8_t gh_seen[GH_ROWS_N];
#define UNCOUNTED_AT 0x9CAC0u            /* the bin's list's uncounted ones (shipbin.c, past its menu's own) */
#define UNCOUNTED_N 50u
static uint8_t uncounted_seen[UNCOUNTED_N];
static int32_t money_seen;              /* the money at the last sync, and each machine's then */
static int32_t money_seen_m[MAXM];
/* The clock: the minute goes on when a counter (a word at 8006C90C) reaches the hour's pace; in the
 * houses neither moves. Each machine has its own, so the clock is the one of a machine whose clock
 * went on since the last time: the first's if more than one did (then the others' counters take
 * it, all in step: had all gone on, the time went that many times as fast), else the lowest such
 * machine's (farmer 1 in a house, a farmer out on the farm: the time goes on). */
#define CLOCK_LO 0x70CF4u
#define CLOCK_N 0x10u
#define SUBMINUTE 0x6C90Cu
static uint8_t clock_seen[CLOCK_N];
static uint32_t sub_seen;
#define PLAYER_AT 0x71A00u
#define MONEY_AT (PLAYER_AT + 0x5C)
#define BAG_AT (PLAYER_AT + 0x1E)
static void world_init(void);
static void world_sync_all(void);
static void world_parted(int m, const uint8_t *ram);
void view2_gpu_load_state(const void *src);
void view2_gpu_save_state(void *dst);
extern int view2_follows_player;    /* gpu.c (the second GPU): its in-between pictures follow the player */
extern int g_view2_mirror;          /* dma.c: the second window shows the game's picture */

typedef struct { const char *name; void *p; size_t n, off; int compare; } Region;
#define MAX_REGIONS 192
static Region reg[MAX_REGIONS];
static int nreg;
static size_t total;
static size_t f_off;                /* p2's F array in a machine's state */
static uint8_t *state[MAXM + 1];    /* what each machine keeps while another runs; [MAXM] machine_hold's */
static void *gs[MAXM];              /* the second GPU's state for each machine apart */
static int gs_valid[MAXM];
static void *gs_view;               /* ... for the second view's run (this PC's farmer in the first) */
static int gs_view_valid;
static void *gs_member;             /* a member farmer's own picture in its machine apart */
static void *gs_member_game;        /* that machine's GPU as the game left it, over the picture */
static int gs_member_machine = -1;  /* the machine gs_member belongs to, -1: none */
static void (*boot_fn)(void);
static int started;
static uint64_t compared, differed;
static int reported;
int g_mirror_park, g_mirror_resume;     /* testing: frames */
enum { RUNS, PARKING, PARKED, RESUMED };
#define CHAIN 128
static void *chain[MAXM][CHAIN];        /* the native return addresses under each parked hook */
static int chain_n[MAXM];               /* ... the game's part of them (above the fiber's start) */
static void *armed_chain[MAXM][CHAIN];
static int armed_chain_n[MAXM];
#ifdef _WIN32
static void *fiber[MAXM];
#elif defined(__linux__)
static ucontext_t fiber_ctx[MAXM];
static void *fiber_stack[MAXM];
#endif
#ifdef MACHINE_FIBERS
/* switch to machine `to` from machine `from`: a Windows fiber, a Linux ucontext */
static void machine_switch(int from, int to) {
#ifdef _WIN32
    (void)from;
    SwitchToFiber(fiber[to]);
#else
    if (swapcontext(&fiber_ctx[from], &fiber_ctx[to]) != 0) fatal("machine: swapcontext failed");
#endif
}
#endif

static int active(int m) { return m == 0 || host_farmer[m] >= 0; }
static int any_apart(void) {
    for (int m = 1; m < nmachines; m++) if (host_farmer[m] >= 0) return 1;
    return 0;
}
int machine_split(void) { return g_split && any_apart(); }
int machine_count(void) { return nmachines; }

/* this PC's farmer, and the machine it is in */
static int local_farmer(void) {
    if (netplay_active()) return netplay_player_id();
    return g_view2 == 1 ? 1 : 0;        /* one PC: the second window is farmer 2's */
}
static int local_machine(void) {
    int id = local_farmer();
    for (int m = 0; m < nmachines; m++)
        if (active(m) && (members[m] & (1 << id))) return m;
    return 0;
}
int machine_local_split(void) { return g_split && local_machine() > 0; }
int machine_local_member(void) {
    int lm = local_machine();
    return g_split && g_view2 > 0 && lm > 0 && g_machine == lm && host_farmer[lm] != local_farmer();
}

/* A member farmer's window draws the lists its own run built (dma.c), but the machine's GPU
 * is the game's: the game reads GPUSTAT back (the wait at 80032C48 stores it in its stack),
 * so the member's lists must not leave their drawing state in it. Measured in the stage 2
 * tail scenario: the stale built list left texture page 896 where the game's list left 832,
 * that word landed in the kernel TCB/stack on the member's PC only, and the hash desynced
 * at frame 42960. So the game's own lists are drawn first (dma.c), the member's picture is
 * drawn over a copy kept apart, and the game's GPU state is put back for the game. */
void machine_member_picture_begin(void) {
    if (!gs_member) return;
    view2_gpu_save_state(gs_member_game);   /* the picture starts from the game's VRAM, uploads and all */
}
void machine_member_picture_end(void) {
    if (!gs_member) return;
    view2_gpu_save_state(gs_member);
    gs_member_machine = g_machine;
    view2_gpu_load_state(gs_member_game);
}

static void add(const char *name, void *p, size_t n) {
    if (nreg == MAX_REGIONS) fatal("machine: too many regions");
    /* jump buffers hold each machine's own stack, and only the first writes the cards' files:
     * not the same in the two */
    int cmp = strcmp(name, "exc_jb") != 0 && strcmp(name, "card_dirty") != 0;
    if (!strcmp(name, "p2.F")) f_off = total;
    reg[nreg++] = (Region){ name, p, n, total, cmp };
    total += n;
}

static void save(uint8_t *b) {
    for (int i = 0; i < nreg; i++) memcpy(b + reg[i].off, reg[i].p, reg[i].n);
}

static void load(const uint8_t *b) {
    for (int i = 0; i < nreg; i++) memcpy(reg[i].p, b + reg[i].off, reg[i].n);
}

#ifdef MACHINE_FIBERS
#ifdef _WIN32
static void CALLBACK second_main(void *arg) {
    (void)arg;
#else
static void second_main(void) {
#endif
    boot_fn();
    fatal("another machine's game returned");
}

/* the native return addresses above this function's caller (inlined: the caller's frame is skipped
 * wherever it is called from in it) */
static inline __attribute__((always_inline)) int capture(void **out) {
#ifdef _WIN32
    return RtlCaptureStackBackTrace(1, CHAIN, out, NULL);
#else
    int n = backtrace(out, CHAIN);      /* backtrace() keeps the caller's frame too: drop it */
    if (n > 0) memmove(out, out + 1, (size_t)(n - 1) * sizeof *out);
    return n > 0 ? n - 1 : 0;
#endif
}
/* a parked spare whose native calls under its hook are those under this one (t, n captured here),
 * or -1: the machine it parts from gives it its state only then */
static int spare_for(void **t, int n) {
    for (int m = 1; m < nmachines; m++) {
        if (mstate[m] != PARKED || host_farmer[m] != -1) continue;
        if (n >= chain_n[m] && !memcmp(t, chain[m], (size_t)chain_n[m] * sizeof *t)) return m;
    }
    return -1;
}
#endif

/* the second GPU, as the second view sets it up (p2view.c) */
static void second_gpu(void) {
    int up = gpu_upscale();
    if (g_cfg.p2view_upscale > 0 && g_cfg.p2view_upscale < up) up = g_cfg.p2view_upscale;
    view2_gpu_init();
    view2_g_pgxp_cracks = g_pgxp_cracks;
    view2_gpu_set_upscale(up);
    view2_gpu_set_threads(gpu_threads());
    view2_g_pgxp = g_pgxp && view2_gpu_upscale() > 1;
    view2_g_pgxp_persp = g_pgxp_persp && view2_g_pgxp;
    view2_g_sprite_depth = g_sprite_depth && view2_g_pgxp;
    view2_g_sprite_ws = g_sprite_ws;
    view2_g_sprite_tags = g_sprite_tags;
    view2_g_scene_3d = g_scene_3d;
}

/* what a machine keeps (but the GPU's): here and in a save state (savestate.c) */
void machine_parts(MachineAdd add) {
    mem_machine(add);
    add("cpu", &g_cpu, sizeof g_cpu);
    gte_machine(add);
    sched_machine(add);
    dma_machine(add);
    cdrom_machine(add);
    sio_machine(add);
    bios_machine(add);
    memcard_machine(add);
    spu_machine(add);
    quick_machine(add);
    cheats_machine(add);
    p2_machine(add);
    add("gp0_addr", &g_gp0_addr, sizeof g_gp0_addr);
    add("hud_call", &g_hud_call, sizeof g_hud_call);
    add("held_call", &g_held_call, sizeof g_held_call);
    add("item_call", &g_item_call, sizeof g_item_call);
    add("menu_tile", &g_menu_tile, sizeof g_menu_tile);
    horse_machine(add);
}

/* before the boot: the other machines start from the state the first boots from, run as it does
 * (the same buttons) and park at the first farm's frame, ready to be taken up */
void machine_init(void (*boot)(void)) {
    /* on one PC: with farmer 2's window; online: every PC runs every machine in step, each window
     * showing its own farmer's machine */
    if (g_split && (!g_p2_enabled || (!netplay_role() && g_view2 != 1))) {
        LOGW("--split: only with farmer 2 (and its window, on one PC)");
        g_split = 0;
    }
    /* on one PC the other machines cost too much: the farmers follow farmer 1 there; the split is
     * for the online co-op only (a replay of an online session still gets it) */
    if (g_split && !netplay_role() && !g_cfg.input_script[0]) {
        LOGW("split: online co-op only");
        g_split = 0;
    }
    if (g_mirror && g_split) g_mirror = 0;
    if (!g_mirror && !g_split) return;
#ifndef MACHINE_FIBERS
    LOGW("the other machines: only on Windows and Linux for now");
    g_mirror = g_split = 0;
    return;
#else
    if (g_mirror && g_view2 > 0) {
        LOGW("--mirror: not with the second window");
        g_mirror = 0;
        return;
    }
    machine_parts(add);
    nmachines = g_mirror ? 2 : p2_farmer_count();
    if (nmachines < 2) nmachines = 2;
    if (nmachines > MAXM) nmachines = MAXM;
    for (int m = 0; m <= MAXM; m++) {
        state[m] = malloc(total);
        if (!state[m]) fatal("machine: not enough memory");
    }
    for (int m = 0; m < MAXM; m++) {
        armed_state[m] = malloc(total);
        gs[m] = malloc(gpu_state_size());
        gs_armed[m] = malloc(gpu_state_size());
        if (!armed_state[m] || !gs[m] || !gs_armed[m]) fatal("machine: not enough memory");
        host_farmer[m] = m == 0 ? 0 : -1;
        mstate[m] = RUNS;
    }
    gs_view = malloc(gpu_state_size());
    gs_member = malloc(gpu_state_size());
    gs_member_game = malloc(gpu_state_size());
    if (!gs_view || !gs_member || !gs_member_game) fatal("machine: not enough memory");
    members[0] = (1 << p2_farmer_count()) - 1;
    if (g_view2 <= 0) second_gpu();     /* else the second view set it up (p2view.c) */
    route_first = g_gpu_route;
    if (g_split) {
        for (int m = 1; m < nmachines; m++) mstate[m] = PARKING;
        /* till they park only they feed the second GPU: they send what the first does, and both
         * feeding it mixed their drawing states (shadows came out as squares at the start) */
        g_gpu_route = 0;
    }
    if (g_mirror) { host_farmer[1] = 0; members[1] = members[0]; }
    for (int m = 1; m < nmachines; m++) save(state[m]);
    boot_fn = boot;
#ifdef _WIN32
    fiber[0] = ConvertThreadToFiber(NULL);
    if (!fiber[0]) fatal("machine: no fiber (%lu)", (unsigned long)GetLastError());
    for (int m = 1; m < nmachines; m++) {
        fiber[m] = CreateFiberEx(64 * 1024, 16 * 1024 * 1024, FIBER_FLAG_FLOAT_SWITCH, second_main, NULL);
        if (!fiber[m]) fatal("machine: no fiber (%lu)", (unsigned long)GetLastError());
    }
#else
    for (int m = 1; m < nmachines; m++) {
        fiber_stack[m] = malloc(16 * 1024 * 1024);
        if (!fiber_stack[m] || getcontext(&fiber_ctx[m]) != 0) fatal("machine: no fiber");
        fiber_ctx[m].uc_stack.ss_sp = fiber_stack[m];
        fiber_ctx[m].uc_stack.ss_size = 16 * 1024 * 1024;
        fiber_ctx[m].uc_link = NULL;
        makecontext(&fiber_ctx[m], second_main, 0);
    }
#endif
    started = 1;
    LOGI("%s: %d machines run as the first (%zu KB of state each, %d parts)",
         g_split ? "split" : "mirror", nmachines, total / 1024, nreg);
#endif
}

static void compare(void) {
    compared++;
    int same = 1;
    for (int i = 0; i < nreg; i++) {
        const Region *r = &reg[i];
        if (!r->compare) continue;
        const uint8_t *a = state[0] + r->off, *b = state[1] + r->off;
        if (!memcmp(a, b, r->n)) continue;
        same = 0;
        if (reported >= 12) continue;
        size_t first = 0, n = 0;
        for (size_t k = 0; k < r->n; k++)
            if (a[k] != b[k]) { if (!n) first = k; n++; }
        reported++;
        if (r->p == (void *)g_ram)
            LOGI("mirror: DIFFERENT at frame %llu: ram, %zu bytes, first %08X (%02X / %02X)",
                 (unsigned long long)frame_count(), n, 0x80000000u + (unsigned)first, a[first], b[first]);
        else
            LOGI("mirror: DIFFERENT at frame %llu: %s, %zu bytes, first +%zX (%02X / %02X)",
                 (unsigned long long)frame_count(), r->name, n, first, a[first], b[first]);
    }
    if (!same) differed++;
    if (compared % 600 == 0)
        LOGI("mirror: %llu frames compared, %llu different", (unsigned long long)compared, (unsigned long long)differed);
}

/* this machine's GPU state (the first's is the game's GPU, the others' the second GPU) into dst */
static void gpu_capture(int m, void *dst) {
    if (m == 0) gpu_save_state(dst);
    else view2_gpu_save_state(dst);
}

/* a farmer parts from machine x into spare y, which goes on from x's state as it is now (the
 * farm's frame's start, or the start kept when x's player was at its door: armed_state[x]) */
static void part_into(int x, int y, int farmer, int new_members, const uint8_t *from) {
    if (from) memcpy(state[y], from, total);
    else save(state[y]);
    if (from) memcpy(gs[y], gs_armed[x], gpu_state_size());
    else gpu_capture(x, gs[y]);
    gs_valid[y] = 1;
    members[y] = new_members;
    members[x] &= ~new_members;
    host_farmer[y] = farmer;
    become_id[y] = farmer;
    become_members[y] = new_members;
    mstate[y] = RESUMED;
    farm_ran[y] = 0;
    world_parted(y, state[y]);          /* the RAM is the state's first part */
    view2_follows_player = 1;
    LOGI("split: farmer %d apart in machine %d (farmers %d, frame %llu)", farmer + 1, y,
         new_members, (unsigned long long)frame_count());
}

/* the farm's frame begins (800C14A0, before the second view's run) */
void machine_farm_frame(CPU *c) {
    (void)c;
    if (!started || g_view2_run) return;    /* not the second window's run of the frame (p2view.c) */
    int x = g_machine;
    farm_ran[x] = 1;
#ifdef MACHINE_FIBERS
    /* farmers parked to join this machine come back first, where they are */
    if (pending_src[x]) {
        for (int m = 1; m < nmachines; m++) {
            if (!(pending_src[x] & (1 << m))) continue;
            for (int id = 1; id < 4; id++)
                if (join_members[m] & (1 << id))
                    p2_come_back_id(state[m], state[m] + f_off, id, 0, join_host[m]);
            host_farmer[m] = -1;        /* a spare again */
            LOGI("split: the farmers meet again in machine %d (frame %llu)", x,
                 (unsigned long long)frame_count());
        }
        pending_src[x] = 0;
    }
    if (x > 0 && (mstate[x] == PARKING || join_asked[x])) {
        /* parked here: the game's part of the chain is what lies above second_main */
        void *t[CHAIN];
        int n = capture(t);
        chain_n[x] = -1;
        for (int i = 0; i < n; i++)
            if ((uintptr_t)t[i] - (uintptr_t)second_main < 256) { chain_n[x] = i; break; }
        if (chain_n[x] < 0) fatal("machine: a machine's stack has no start");
        memcpy(chain[x], t, sizeof t);
        mstate[x] = PARKED;
        split_asked[x] = armed[x] = 0;
        LOGI("mirror: machine %d parked at frame %llu (%d native calls)", x,
             (unsigned long long)frame_count(), chain_n[x]);
        save(state[x]);
        view2_gpu_save_state(gs[x]);
        gs_valid[x] = 1;
        load(state[0]);
        g_machine = 0;
        machine_switch(x, 0);
        /* taken up again: the state it parts from was put in place (machine_vblank) */
        LOGI("mirror: machine %d going on from machine %d's state at frame %llu", x, parted_from[x],
             (unsigned long long)frame_count());
        if (become_id[x]) {
            p2_become_player_id(become_id[x], become_members[x]);
            become_id[x] = 0;
        }
        return;
    }
    if (g_mirror && x == 0 && mstate[1] == RUNS && g_mirror_park &&
        frame_count() >= (uint64_t)g_mirror_park) {
        mstate[1] = PARKING;
        g_mirror_park = 0;              /* once */
        return;
    }
    if (split_asked[x]) {
        int f = split_asked[x];
        void *t[CHAIN];
        int n = capture(t);
        int y = spare_for(t, n);
        if (y < 0) {
            static uint64_t told;
            if (frame_count() - told >= 600) {
                told = frame_count();
                LOGI("split: no parked machine for farmer %d yet (frame %llu)", f + 1,
                     (unsigned long long)frame_count());
            }
            return;
        }
        split_asked[x] = 0;
        parted_from[y] = x;
        part_into(x, y, f, 1 << f, NULL);
        p2_away_id(f);                  /* farmer f is machine y's now */
        LOGI("split: farmer %d goes through a door: machine %d is farmer %d's (frame %llu)",
             f + 1, y, f + 1, (unsigned long long)frame_count());
        return;
    }
    if (g_mirror && x == 0 && mstate[1] == PARKED && g_mirror_resume &&
        frame_count() >= (uint64_t)g_mirror_resume) {
        void *t[CHAIN];
        int n = capture(t);
        if (spare_for(t, n) != 1 && !(n >= chain_n[1] &&
                                      !memcmp(t, chain[1], (size_t)chain_n[1] * sizeof *t)))
            return;
        save(state[1]);
        gpu_capture(0, gs[1]);
        gs_valid[1] = 1;
        mstate[1] = RESUMED;
        g_mirror_resume = 0;
        LOGI("mirror: taken up at frame %llu", (unsigned long long)frame_count());
        return;
    }
    /* the player at a door with farmers about: this frame's start is kept, in case the door
     * takes the player through (then they stay here, in another machine: machine_split_player) */
    armed[x] = 0;
    if (g_split && members[x] & (members[x] - 1) && p2_player_at_door()) {
        void *t[CHAIN];
        int n = capture(t);
        if (spare_for(t, n) >= 0) {
            save(armed_state[x]);
            gpu_capture(x, gs_armed[x]);
            memcpy(armed_chain[x], t, sizeof t);
            armed_chain_n[x] = n;
            armed[x] = 1;
            armed_frame[x] = frame_count();
        }
    }
#endif
}

/* machine m parked to join another: the world is merged and its farmers come back */
static void do_join(int m) {
    int b = join_asked[m] - 1, beside = join_beside[m];
    int was_local = local_machine() == m;
    world_sync_all();
    join_members[m] = members[m];
    join_host[m] = host_farmer[m];
    members[b] |= members[m];
    members[m] = 0;
    if (gs_member_machine == m) gs_member_machine = -1;   /* its picture is the joined machine's now */
    join_asked[m] = join_beside[m] = 0;
    farm_ran[m] = 0;
    if (b == 0) {
        for (int id = 1; id < 4; id++)
            if (join_members[m] & (1 << id))
                p2_come_back_id(state[m], state[m] + f_off, id, beside, join_host[m]);
        host_farmer[m] = -1;
        if (was_local) {
            p2view_rejoin();
            gpu_save_state(gs_view);    /* the second window: the second view's again (p2view.c) */
            gs_view_valid = 1;
        }
        if (!any_apart()) view2_follows_player = 0;
        LOGI("split: the farmers meet again on map %u: machine %d's farmers are back (frame %llu)",
             ram_r32(MAP), m, (unsigned long long)frame_count());
    } else {
        pending_src[b] |= 1 << m;
        host_farmer[m] = -2;            /* parked, its state kept till they have joined */
        LOGI("split: machine %d's farmers join machine %d (frame %llu)", m, b,
             (unsigned long long)frame_count());
    }
}

/* two machines on the same map meet: the apart one parks and its farmers join the other */
static void join_detect(void) {
    for (int a = 1; a < nmachines; a++) {
        if (!active(a) || join_asked[a] || pending_src[a]) continue;
        const uint8_t *ra = state[a];
        uint32_t ma, fa, na, la;
        memcpy(&ma, ra + (MAP & 0x1FFFFF), 4);
        memcpy(&fa, ra + (FRAME_STATE & 0x1FFFFF), 4);
        memcpy(&na, ra + (MENU_FLAGS & 0x1FFFFF), 4);
        memcpy(&la, ra + (PLAYER_FLAGS & 0x1FFFFF), 4);
        /* no door being taken, no menu or talk in it, its farmer not led */
        if (fa || (na & 0x08000000u) || (la & 0x00800000u)) continue;
        for (int b = 0; b < nmachines; b++) {
            if (b == a || !active(b) || join_asked[b]) continue;
            const uint8_t *rb = b == 0 ? g_ram : state[b];
            uint32_t mb, fb;
            memcpy(&mb, rb + (MAP & 0x1FFFFF), 4);
            memcpy(&fb, rb + (FRAME_STATE & 0x1FFFFF), 4);
            if (mb != ma || fb) continue;
            join_asked[a] = b + 1;
            LOGI("split: machines %d and %d both on map %u (frame %llu)", a, b, ma,
                 (unsigned long long)frame_count());
            break;
        }
    }
}

int machine_vblank(void) {
    if (!started) return 0;
#ifdef MACHINE_FIBERS
    int x = g_machine;
    if (x > 0) {
        save(state[x]);
        load(state[0]);
        g_machine = 0;
        machine_switch(x, 0);
        return 1;
    }
    /* the first machine: the others run in turn, then the world is merged */
    int apart = any_apart();
    if (apart && g_view2 > 0 && local_machine() == 0) {
        view2_gpu_save_state(gs_view);  /* the second view's picture, kept over their runs */
        gs_view_valid = 1;
    }
    save(state[0]);
    for (int m = 1; m < nmachines; m++) {
        if (mstate[m] == PARKED) continue;
        if (mstate[m] == RESUMED) mstate[m] = RUNS;
        uint16_t mine = g_pad_buttons[0];
        if (g_split && host_farmer[m] > 0)
            g_pad_buttons[0] = netplay_active() ? netplay_player_buttons(host_farmer[m])
                                                : host_farmer[m] == 1 ? g_p2_buttons : 0;
        load(state[m]);
        g_machine = m;
        g_gpu_route = 2;
        if (gs_valid[m]) view2_gpu_load_state(gs[m]);
        /* its farmer's window: on one PC its effects, mixed into the first's sound; online only
         * its farmer's PC hears it */
        g_spu_effects_only = g_split && host_farmer[m] > 0 && !netplay_role();
        g_heard = local_machine();
        machine_switch(0, m);
        g_spu_effects_only = 0;
        g_pad_buttons[0] = mine;
        /* it reached the same vblank (or parked) and put the first back */
        view2_gpu_save_state(gs[m]);
        gs_valid[m] = 1;
        if (g_mirror && m == 1 && mstate[m] == RUNS) compare();
        if (g_split && mstate[m] == PARKED && join_asked[m]) {
            do_join(m);
            save(state[0]);             /* the first's state as the join left it, for the next park */
        }
    }
    apart = any_apart();
    if (g_split && apart) {
        int all = farm_ran[0];
        for (int m = 1; m < nmachines && all; m++)
            if (active(m)) all = farm_ran[m];
        if (all) {
            world_sync_all();
            for (int m = 0; m < MAXM; m++) farm_ran[m] = 0;
            join_detect();
        }
    }
    /* the picture: the second GPU shows this PC's farmer's machine, or the second view's run */
    int lm = local_machine();
    g_heard = lm;
    if (g_view2 > 0 && apart) {
        if (lm > 0) {
            if (gs_member_machine == lm) view2_gpu_load_state(gs_member);
            else if (gs_valid[lm]) view2_gpu_load_state(gs[lm]);
            g_view2_mirror = 0;
        } else if (gs_view_valid) {
            view2_gpu_load_state(gs_view);
        }
    }
    g_gpu_route = apart && lm > 0 ? 0 : route_first;
    return 0;
#else
    return 0;
#endif
}

static void world_init(void) {
    world_kind = calloc(WORLD_N, 1);
    world_seen = malloc(WORLD_N);
    if (!world_kind || !world_seen) fatal("machine: not enough memory");
    static const struct { uint32_t lo, hi; uint8_t k; } R[] = {
        { 0x71A00, 0x71DFC, W_SKIP },       /* the player */
        /* written by an area's load (a machine that loads one wrote 1.7 KB there: in another,
         * which was elsewhere, an animation was not found and the game froze; nothing of the
         * world is known below the date) and a pointer into the area's data */
        { 0x70000, 0x70C88, W_SKIP },
        { 0x75B60, 0x75B68, W_SKIP },
        { 0x70CC0, 0x70CC4, W_SKIP },       /* the farm module's state (800BBC34's table) */
        { 0x70C88, 0x70C90, W_SKIP },
        { 0x7BFF8, 0x7F7F8, W_SKIP },       /* the player's extra animations (p2.c ANIMS) */
        { 0x70CF4, 0x70D04, W_FIRST },      /* the date and the clock */
    };
    for (size_t i = 0; i < sizeof R / sizeof *R; i++)
        memset(world_kind + (R[i].lo - WORLD_LO), R[i].k, R[i].hi - R[i].lo);
}

/* a machine parts: the first time, the world as it starts is what all have seen; later, the new
 * machine starts from another's world, and only its money is its own from here (the change its
 * parent had not merged yet is the parent's to merge, not both of theirs) */
static void world_parted(int m, const uint8_t *ram) {
    int32_t money;
    memcpy(&money, ram + MONEY_AT, 4);
    money_seen_m[m] = money;
    if (world_kind) return;
    world_init();
    memcpy(world_seen, ram + WORLD_LO, WORLD_N);
    memcpy(gh_seen, ram + GH_ROWS_AT, GH_ROWS_N);
    memcpy(uncounted_seen, ram + UNCOUNTED_AT, UNCOUNTED_N);
    money_seen = money;
    for (int i = 0; i < MAXM; i++) money_seen_m[i] = money;
    memcpy(clock_seen, ram + CLOCK_LO, CLOCK_N);
    memcpy(&sub_seen, ram + SUBMINUTE, 4);
}

/* after all ran their farm's frame: the world's changes each way (the RAMs: the first's live,
 * the others' in their states) */
static void world_sync_all(void) {
    if (!world_kind) return;
    uint8_t *ram[MAXM];
    int act[MAXM], n = 0;
    for (int m = 0; m < nmachines; m++) {
        act[m] = active(m);
        ram[m] = m == 0 ? g_ram : state[m];
        if (act[m]) n++;
    }
    if (n < 2) return;
    uint8_t *s = world_seen;
    {   /* the clock: the first machine whose clock went on, else the first's */
        int pick = 0;
        for (int m = 0; m < nmachines; m++) {
            if (!act[m]) continue;
            uint32_t sub;
            memcpy(&sub, ram[m] + SUBMINUTE, 4);
            if (memcmp(ram[m] + CLOCK_LO, clock_seen, CLOCK_N) || sub != sub_seen) { pick = m; break; }
        }
        memcpy(clock_seen, ram[pick] + CLOCK_LO, CLOCK_N);
        memcpy(&sub_seen, ram[pick] + SUBMINUTE, 4);
        for (int m = 0; m < nmachines; m++) {
            if (!act[m]) continue;
            memcpy(ram[m] + CLOCK_LO, clock_seen, CLOCK_N);
            memcpy(ram[m] + SUBMINUTE, &sub_seen, 4);
        }
    }
    for (uint32_t i = 0; i < WORLD_N; i += 64) {     /* most of it changes in none */
        int changed = 0;
        for (int m = 0; m < nmachines && !changed; m++)
            if (act[m] && memcmp(ram[m] + WORLD_LO + i, s + i, 64)) changed = 1;
        if (!changed) continue;
        for (uint32_t k = i; k < i + 64; k++) {
            uint8_t kind = world_kind[k], v = s[k];
            if (kind == W_SKIP) continue;
            if (kind == W_FIRST) v = ram[0][WORLD_LO + k];     /* the clock: set above */
            else
                for (int m = 0; m < nmachines; m++)             /* the first that changed it */
                    if (act[m] && ram[m][WORLD_LO + k] != s[k]) { v = ram[m][WORLD_LO + k]; break; }
            for (int m = 0; m < nmachines; m++)
                if (act[m]) ram[m][WORLD_LO + k] = v;
            s[k] = v;
        }
    }
    {
        static const struct { uint32_t at, n; uint8_t *seen; } X[] = {
            { GH_ROWS_AT, GH_ROWS_N, gh_seen },
            { UNCOUNTED_AT, UNCOUNTED_N, uncounted_seen },
        };
        for (size_t x = 0; x < sizeof X / sizeof *X; x++)
            for (uint32_t k = 0; k < X[x].n; k++) {
                uint8_t v = X[x].seen[k];
                for (int m = 0; m < nmachines; m++)
                    if (act[m] && ram[m][X[x].at + k] != v) { v = ram[m][X[x].at + k]; break; }
                for (int m = 0; m < nmachines; m++)
                    if (act[m]) ram[m][X[x].at + k] = v;
                X[x].seen[k] = v;
            }
    }
    {
        int32_t money = money_seen;
        int16_t bag = 0;
        for (int m = 0; m < nmachines; m++) {
            if (!act[m]) continue;
            int32_t mm;
            int16_t bb;
            memcpy(&mm, ram[m] + MONEY_AT, 4);
            memcpy(&bb, ram[m] + BAG_AT, 2);
            money += mm - money_seen_m[m];
            if (bb > bag) bag = bb;
        }
        for (int m = 0; m < nmachines; m++) {
            if (!act[m]) continue;
            memcpy(ram[m] + MONEY_AT, &money, 4);
            memcpy(ram[m] + BAG_AT, &bag, 2);
            money_seen_m[m] = money;
        }
        money_seen = money;
    }
}

/* This machine's player went through a door (p2.c, right after the player's turn, this farm's
 * frame): the farmers with it stay where they were. A parked machine goes on from this frame's
 * start (kept when the player was at the door, before the door was taken) with the first of them
 * as its player; here they are away. 1: done */
int machine_split_player(void) {
    int x = g_machine;
    if (g_view2_run || !armed[x] || armed_frame[x] != frame_count() || split_asked[x]) return 0;
    int staying = members[x] & ~(1 << host_farmer[x]);
    if (!staying) return 0;
#ifdef MACHINE_FIBERS
    int y = spare_for(armed_chain[x], armed_chain_n[x]);
    if (y < 0) return 0;
    armed[x] = 0;
    int s = 1;
    while (!(staying & (1 << s))) s++;
    parted_from[y] = x;
    part_into(x, y, s, staying, armed_state[x]);
    for (int id = 1; id < 4; id++)
        if (staying & (1 << id)) p2_away_id(id);
    LOGI("split: the player goes through a door, the others stay: machine %d is farmer %d's (frame %llu)",
         y, s + 1, (unsigned long long)frame_count());
    return 1;
#else
    return 0;
#endif
}

/* a question to the game with everything put back after (p2.c: would the doors take a farmer
 * through?): no events run meanwhile */
void machine_hold(void) {
    if (!started) return;
    save(state[MAXM]);
    g_machine_probe = 1;
}

void machine_unhold(void) {
    if (!started) return;
    load(state[MAXM]);
    g_machine_probe = 0;
}

/* farmer id goes through a door: at the next farm's frame a parked machine takes it */
void machine_split_request(int id) {
    int x = g_machine;
    if (!started || g_view2_run || split_asked[x] || join_asked[x]) return;
    if (!(members[x] & (members[x] - 1))) return;   /* alone here: nowhere to part from */
    split_asked[x] = id;
    LOGI("split: farmer %d at a door in machine %d (frame %llu)", id + 1, x,
         (unsigned long long)frame_count());
}

/* upstream: farmer 1 taking a way out brought every farmer back to go along. Fork stage 4
 * does not call this any more (farmers apart stay where they are); kept for the join-beside
 * path's sake and so the change stays easy to undo. */
void machine_bring_back(void) {
    if (!started || g_machine || g_view2_run || !any_apart()) return;
    for (int m = 1; m < nmachines; m++) {
        if (host_farmer[m] == -2) {     /* parked to join another: farmer 1's instead */
            for (int b = 1; b < nmachines; b++)
                if (pending_src[b] & (1 << m)) {
                    pending_src[b] &= ~(1 << m);
                    members[b] &= ~join_members[m];
                }
            members[m] = join_members[m];
            join_asked[m] = 1;
            join_beside[m] = 1;
            do_join(m);
        } else if (host_farmer[m] >= 0 && !join_asked[m]) {
            join_asked[m] = 1;
            join_beside[m] = 1;
        }
    }
    LOGI("split: farmer 1 leaves the farm: the others come along (frame %llu)",
         (unsigned long long)frame_count());
}

uint32_t machine_hash(uint32_t h) {
    if (!machine_split()) return h;
    for (int m = 1; m < nmachines; m++) {
        if (!active(m)) continue;
        const uint32_t *w = (const uint32_t *)state[m];     /* the RAM is the state's first part */
        for (int i = 0; i < 0x200000 / 4; i++) h = (h ^ w[i]) * 16777619u;
        h = (h ^ (uint32_t)(host_farmer[m] + 8) ^ (uint32_t)members[m] << 8) * 16777619u;
    }
    return h;
}
