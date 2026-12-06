#include <stdint.h>
#include <stddef.h>

#ifdef __wasm__
#define EXPORT __attribute__((visibility("default")))
#else
#define EXPORT
#endif

#define N_TWIST 2187
#define N_FLIP 2048
#define N_SLICE 495
#define N_FS (N_SLICE * N_FLIP)
#define N_FS_SYM 64430
#define N_CP 40320
#define N_CP_SYM 2768
#define N_SP 24

// G1 Radius-9 Hash Table: 2^22 slots = 4,194,304 * 8B = 32 MB
#define G1H_BITS 20
#define G1H_SIZE (1u << G1H_BITS)
#define G1H_MASK (G1H_SIZE - 1u)
#define G1Q_CAP 100000

// Precomputed binomial coefficients C(n, k) for getSlice
static const uint16_t CNK[12][5] = {
    {1,0,0,0,0}, {1,1,0,0,0}, {1,2,1,0,0}, {1,3,3,1,0},
    {1,4,6,4,1}, {1,5,10,10,5}, {1,6,15,20,15}, {1,7,21,35,35},
    {1,8,28,56,70}, {1,9,36,84,126}, {1,10,45,120,210}, {1,11,55,165,330}
};
static const uint8_t MOD3[6] = {0, 1, 2, 0, 1, 2};

static uint16_t twistMove[N_TWIST * 18];
static uint16_t flipMove[N_FLIP * 18];
static uint16_t sliceMove[N_SLICE * 18];
static uint16_t twistConj[N_TWIST * 16];

static uint32_t fsToSym[N_FS];
static uint16_t fsSelfSym[N_FS_SYM];
static uint16_t repFlip[N_FS_SYM];
static uint16_t repSlice[N_FS_SYM];

// 4-bit packed P1 pruning table: 64430 * 2187 = 140,908,410 nibbles (~67.2 MB)
// Values: exact 0..9, and 15 means >= 10!
static uint8_t p1Table[(N_FS_SYM * N_TWIST + 1) / 2 + 16];

static uint16_t cpMove[N_CP * 10];
static uint16_t udepMove[N_CP * 10];
static uint8_t  spMove[N_SP * 10];

static uint32_t cpToSym[N_CP];
static uint16_t cpSelfSym[N_CP_SYM];
static uint16_t udepConj[N_CP * 16];
static uint8_t  spConj[N_SP * 16];

static uint8_t p2CpSp[N_CP * N_SP];
static uint8_t p2EpSp[N_CP * N_SP];

static uint16_t cpMove18[N_CP * 18];
static uint16_t ssMove18[11880 * 18];
static uint16_t maskToSlice[4096];
static uint8_t  fsMinDist[N_FS_SYM];

static uint64_t flOk[4][32];   // 2048 bits for p1Dist <= d (d = 1..3)
static uint64_t slOk[4][8];    // 495 bits for p1Dist <= d (d = 1..3)
static uint64_t twOk[4][35];   // 2187 bits for p1Dist <= d (d = 1..3)

static uint8_t  repCpPerm[N_CP][8];
static uint8_t  repEpPerm[N_CP][8];


// G1 Radius-9 hash table (also reused as temp BFS queue during P1 init!)
static uint64_t g1Hash[G1H_SIZE];
static uint64_t g1Queue[G1Q_CAP];

typedef struct {
    uint8_t cp[8];
    uint8_t co[8];
    uint8_t ep[12];
    uint8_t eo[12];
} Cubie;

static Cubie basicMove[6];
static Cubie allMove[18];
static Cubie symCube[16];
static uint8_t symInv[16];
static Cubie axisRot[3];
static Cubie axisRotInv[3];
static uint8_t axisMoveMap[3][18];
static uint8_t axisMoveInvMap[3][18];

static const uint8_t G1_MOVES[10] = {0, 1, 2, 4, 7, 9, 10, 11, 13, 16};
static uint8_t INV_MOVE[18];
static uint8_t G1_FACE[10];
static uint32_t nextMoveMask[7];
static uint16_t nextG1Mask[7];

static uint8_t ioBuf[1024];

static void memzero(void *p, size_t n) {
    uint32_t *w = (uint32_t *)p;
    size_t nw = n >> 2;
    for (size_t i = 0; i < nw; i++) w[i] = 0;
    uint8_t *b = (uint8_t *)(w + nw);
    for (size_t i = 0; i < (n & 3u); i++) b[i] = 0;
}

static void memfill(void *p, uint8_t v, size_t n) {
    uint32_t wv = (uint32_t)v | ((uint32_t)v << 8) | ((uint32_t)v << 16) | ((uint32_t)v << 24);
    uint32_t *w = (uint32_t *)p;
    size_t nw = n >> 2;
    for (size_t i = 0; i < nw; i++) w[i] = wv;
    uint8_t *b = (uint8_t *)(w + nw);
    for (size_t i = 0; i < (n & 3u); i++) b[i] = v;
}

static Cubie cubieId(void) {
    Cubie c;
    for (int i = 0; i < 8; i++) { c.cp[i] = i; c.co[i] = 0; }
    for (int i = 0; i < 12; i++) { c.ep[i] = i; c.eo[i] = 0; }
    return c;
}

static Cubie cubieMul(const Cubie *a, const Cubie *b) {
    Cubie c;
    for (int i = 0; i < 8; i++) {
        uint8_t from = b->cp[i];
        c.cp[i] = a->cp[from];
        uint8_t oa = a->co[from];
        uint8_t ob = b->co[i];
        int o;
        if (oa < 3 && ob < 3) {
            o = oa + ob; if (o >= 3) o -= 3;
        } else if (oa < 3 && ob >= 3) {
            o = oa + ob; if (o >= 6) o -= 3;
        } else if (oa >= 3 && ob < 3) {
            o = oa - ob; if (o < 3) o += 3;
        } else {
            o = oa - ob; if (o < 0) o += 3;
        }
        c.co[i] = (uint8_t)o;
    }
    for (int i = 0; i < 12; i++) {
        uint8_t from = b->ep[i];
        c.ep[i] = a->ep[from];
        c.eo[i] = a->eo[from] ^ b->eo[i];
    }
    return c;
}

// Fast proper cubie multiply (both proper: co in 0..2)
static inline void cubieMulFast(const Cubie *a, const Cubie *b, Cubie *c) {
    for (int i = 0; i < 8; i++) {
        uint8_t from = b->cp[i];
        c->cp[i] = a->cp[from];
        c->co[i] = MOD3[a->co[from] + b->co[i]];
    }
    for (int i = 0; i < 12; i++) {
        uint8_t from = b->ep[i];
        c->ep[i] = a->ep[from];
        c->eo[i] = a->eo[from] ^ b->eo[i];
    }
}

static Cubie cubieInv(const Cubie *a) {
    Cubie inv;
    for (int i = 0; i < 8; i++) inv.cp[a->cp[i]] = (uint8_t)i;
    for (int i = 0; i < 8; i++) {
        uint8_t ori = a->co[inv.cp[i]];
        inv.co[i] = (ori >= 3) ? ori : ((ori == 0) ? 0 : (uint8_t)(3 - ori));
    }
    for (int i = 0; i < 12; i++) inv.ep[a->ep[i]] = (uint8_t)i;
    for (int i = 0; i < 12; i++) inv.eo[i] = a->eo[inv.ep[i]];
    return inv;
}

static int cubieEq(const Cubie *a, const Cubie *b) {
    for (int i = 0; i < 8; i++) if (a->cp[i] != b->cp[i] || a->co[i] != b->co[i]) return 0;
    for (int i = 0; i < 12; i++) if (a->ep[i] != b->ep[i] || a->eo[i] != b->eo[i]) return 0;
    return 1;
}

static inline int cubieIsSolved(const Cubie *a) {
    for (int i = 0; i < 8; i++) if (a->cp[i] != i || a->co[i] != 0) return 0;
    for (int i = 0; i < 12; i++) if (a->ep[i] != i || a->eo[i] != 0) return 0;
    return 1;
}

static inline int getTwist(const Cubie *c) {
    int ret = 0;
    for (int i = 0; i < 7; i++) ret = ret * 3 + c->co[i];
    return ret;
}

static void setTwist(Cubie *c, int twist) {
    int parity = 0;
    for (int i = 6; i >= 0; i--) {
        int o = twist % 3;
        c->co[i] = (uint8_t)o;
        parity += o;
        twist /= 3;
    }
    c->co[7] = (uint8_t)((3 - (parity % 3)) % 3);
}

static inline int getFlip(const Cubie *c) {
    int ret = 0;
    for (int i = 0; i < 11; i++) ret = (ret << 1) | c->eo[i];
    return ret;
}

static void setFlip(Cubie *c, int flip) {
    int parity = 0;
    for (int i = 10; i >= 0; i--) {
        int o = flip & 1;
        c->eo[i] = (uint8_t)o;
        parity ^= o;
        flip >>= 1;
    }
    c->eo[11] = (uint8_t)parity;
}

static inline int getSlice(const Cubie *c) {
    int a = 0, x = 0;
    for (int j = 11; j >= 0; j--) {
        if (c->ep[j] >= 8) {
            a += CNK[11 - j][++x];
        }
    }
    return a;
}

static void setSlice(Cubie *c, int slice) {
    int x = 4;
    for (int j = 0; j < 12; j++) c->ep[j] = 0;
    for (int j = 0; j < 12; j++) {
        int v = CNK[11 - j][x];
        if (slice >= v) {
            c->ep[j] = 8;
            slice -= v;
            x--;
        }
    }
    int ud = 0, sl = 8;
    for (int j = 0; j < 12; j++) {
        if (c->ep[j] == 8) c->ep[j] = (uint8_t)(sl++);
        else c->ep[j] = (uint8_t)(ud++);
    }
}

static int permToIdx(const uint8_t *p, int n) {
    int idx = 0;
    for (int i = 0; i < n; i++) {
        int cnt = 0;
        for (int j = i + 1; j < n; j++) if (p[j] < p[i]) cnt++;
        idx = idx * (n - i) + cnt;
    }
    return idx;
}

static void idxToPerm(int idx, uint8_t *p, int n) {
    uint8_t used[12] = {0};
    int fact = 1;
    for (int i = 2; i < n; i++) fact *= i;
    for (int i = 0; i < n; i++) {
        int q = idx / fact;
        idx %= fact;
        if (n - 1 - i > 0) fact /= (n - 1 - i);
        int k = 0;
        for (int v = 0; v < n; v++) {
            if (!used[v]) {
                if (k == q) { p[i] = (uint8_t)v; used[v] = 1; break; }
                k++;
            }
        }
    }
}

static inline int getCP(const Cubie *c) { return permToIdx(c->cp, 8); }
static inline int getUDEP(const Cubie *c) { return permToIdx(c->ep, 8); }
static inline int getSP(const Cubie *c) {
    uint8_t sp[4] = {
        (uint8_t)(c->ep[8] - 8), (uint8_t)(c->ep[9] - 8),
        (uint8_t)(c->ep[10] - 8), (uint8_t)(c->ep[11] - 8)
    };
    return permToIdx(sp, 4);
}

static inline int getP1(uint32_t idx) {
    return (p1Table[idx >> 1] >> ((idx & 1u) << 2)) & 15;
}

static inline void setP1(uint32_t idx, int val) {
    uint8_t *p = &p1Table[idx >> 1];
    if (idx & 1u) *p = (uint8_t)((*p & 0x0Fu) | ((val & 15) << 4));
    else          *p = (uint8_t)((*p & 0xF0u) | (val & 15));
}

static inline uint32_t g1HashPos(uint64_t key) {
    uint64_t h = key * 0x9E3779B97F4A7C15ULL;
    h ^= h >> 30;
    h *= 0xBF58476D1CE4E5B9ULL;
    return (uint32_t)(h >> (64 - G1H_BITS));
}

static inline int g1HashGet(uint64_t key) {
    uint32_t pos = g1HashPos(key);
    for (;;) {
        uint64_t e = g1Hash[pos];
        if (e == 0) return -1;
        if ((e >> 4) == key) return (int)(e & 15u) - 1;
        pos = (pos + 1u) & G1H_MASK;
    }
}

static inline int g1HashPut(uint64_t key, int dist) {
    uint32_t pos = g1HashPos(key);
    for (;;) {
        uint64_t e = g1Hash[pos];
        if (e == 0) {
            g1Hash[pos] = (key << 4) | (uint64_t)(dist + 1);
            return 1;
        }
        if ((e >> 4) == key) return 0;
        pos = (pos + 1u) & G1H_MASK;
    }
}

static inline int g1LookupDist(int cp, int udep, int sp) {
    uint32_t cs = cpToSym[cp];
    uint32_t c = cs >> 4;
    uint32_t s = cs & 15u;
    uint32_t u = udepConj[(uint32_t)udep * 16u + s];
    uint32_t p = spConj[(uint32_t)sp * 16u + s];
    uint64_t key = ((uint64_t)c << 21) | ((uint64_t)u << 5) | (uint64_t)p;
    return g1HashGet(key);
}

static int initialized = 0;

EXPORT void initTables(void) {
    if (initialized) return;
    initialized = 1;

    static const uint8_t bcp[6][8] = {
        {3, 0, 1, 2, 4, 5, 6, 7},
        {4, 1, 2, 0, 7, 5, 6, 3},
        {1, 5, 2, 3, 0, 4, 6, 7},
        {0, 1, 2, 3, 5, 6, 7, 4},
        {0, 2, 6, 3, 4, 1, 5, 7},
        {0, 1, 3, 7, 4, 5, 2, 6}
    };
    static const uint8_t bco[6][8] = {
        {0, 0, 0, 0, 0, 0, 0, 0},
        {2, 0, 0, 1, 1, 0, 0, 2},
        {1, 2, 0, 0, 2, 1, 0, 0},
        {0, 0, 0, 0, 0, 0, 0, 0},
        {0, 1, 2, 0, 0, 2, 1, 0},
        {0, 0, 1, 2, 0, 0, 2, 1}
    };
    static const uint8_t bep[6][12] = {
        {3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11},
        {8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0},
        {0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11},
        {0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11},
        {0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11},
        {0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7}
    };
    static const uint8_t beo[6][12] = {
        {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
        {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
        {0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0},
        {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
        {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
        {0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1}
    };

    for (int f = 0; f < 6; f++) {
        for (int i = 0; i < 8; i++) { basicMove[f].cp[i] = bcp[f][i]; basicMove[f].co[i] = bco[f][i]; }
        for (int i = 0; i < 12; i++) { basicMove[f].ep[i] = bep[f][i]; basicMove[f].eo[i] = beo[f][i]; }
        Cubie cur = basicMove[f];
        allMove[f * 3 + 0] = cur;
        cur = cubieMul(&cur, &basicMove[f]);
        allMove[f * 3 + 1] = cur;
        cur = cubieMul(&cur, &basicMove[f]);
        allMove[f * 3 + 2] = cur;
    }

    for (int m = 0; m < 18; m++) INV_MOVE[m] = (uint8_t)((m / 3) * 3 + (2 - (m % 3)));
    for (int i = 0; i < 10; i++) G1_FACE[i] = (uint8_t)(G1_MOVES[i] / 3);

    for (int last = 0; last < 7; last++) {
        uint32_t mask = 0;
        for (int m = 0; m < 18; m++) {
            int f = m / 3;
            if (last < 6 && (f == last || f == last - 3)) continue;
            mask |= (1u << m);
        }
        nextMoveMask[last] = mask;
        uint16_t gmask = 0;
        for (int i = 0; i < 10; i++) {
            int f = G1_FACE[i];
            if (last < 6 && (f == last || f == last - 3)) continue;
            gmask |= (uint16_t)(1u << i);
        }
        nextG1Mask[last] = gmask;
    }

    const Cubie S_F2 = {
        {5, 4, 7, 6, 1, 0, 3, 2}, {0, 0, 0, 0, 0, 0, 0, 0},
        {6, 5, 4, 7, 2, 1, 0, 3, 9, 8, 11, 10}, {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    };
    const Cubie S_U4 = {
        {3, 0, 1, 2, 7, 4, 5, 6}, {0, 0, 0, 0, 0, 0, 0, 0},
        {3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10}, {0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1}
    };
    const Cubie S_LR2 = {
        {1, 0, 3, 2, 5, 4, 7, 6}, {3, 3, 3, 3, 3, 3, 3, 3},
        {2, 1, 0, 3, 6, 5, 4, 7, 9, 8, 11, 10}, {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    };
    const Cubie S_URF3 = {
        {0, 4, 5, 1, 3, 7, 6, 2}, {1, 2, 1, 2, 2, 1, 2, 1},
        {1, 8, 5, 9, 3, 11, 7, 10, 0, 4, 6, 2}, {1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1}
    };

    axisRot[0] = cubieId();
    axisRot[1] = S_URF3;
    axisRot[2] = cubieMul(&S_URF3, &S_URF3);
    for (int a = 0; a < 3; a++) axisRotInv[a] = cubieInv(&axisRot[a]);

    for (int a = 0; a < 3; a++) {
        for (int m = 0; m < 18; m++) {
            Cubie t = cubieMul(&axisRotInv[a], &allMove[m]);
            Cubie orig = cubieMul(&t, &axisRot[a]);
            for (int k = 0; k < 18; k++) {
                if (cubieEq(&orig, &allMove[k])) {
                    axisMoveMap[a][m] = (uint8_t)k;
                    axisMoveInvMap[a][k] = (uint8_t)m;
                    break;
                }
            }
        }
    }

    Cubie c = cubieId();
    int idx = 0;
    for (int f2 = 0; f2 < 2; f2++) {
        for (int u4 = 0; u4 < 4; u4++) {
            for (int lr2 = 0; lr2 < 2; lr2++) {
                symCube[idx++] = c;
                c = cubieMul(&c, &S_LR2);
            }
            c = cubieMul(&c, &S_U4);
        }
        c = cubieMul(&c, &S_F2);
    }

    for (int i = 0; i < 16; i++) {
        for (int j = 0; j < 16; j++) {
            Cubie p = cubieMul(&symCube[i], &symCube[j]);
            if (cubieIsSolved(&p)) { symInv[i] = (uint8_t)j; break; }
        }
    }

    for (int tw = 0; tw < N_TWIST; tw++) {
        Cubie a = cubieId();
        setTwist(&a, tw);
        for (int m = 0; m < 18; m++) {
            Cubie b = cubieMul(&a, &allMove[m]);
            twistMove[tw * 18 + m] = (uint16_t)getTwist(&b);
        }
        for (int s = 0; s < 16; s++) {
            Cubie t = cubieMul(&symCube[s], &a);
            Cubie b = cubieMul(&t, &symCube[symInv[s]]);
            twistConj[tw * 16 + s] = (uint16_t)getTwist(&b);
        }
    }

    static uint16_t flipConj[N_FLIP * 16];
    for (int fl = 0; fl < N_FLIP; fl++) {
        Cubie a = cubieId();
        setFlip(&a, fl);
        for (int m = 0; m < 18; m++) {
            Cubie b = cubieMul(&a, &allMove[m]);
            flipMove[fl * 18 + m] = (uint16_t)getFlip(&b);
        }
        for (int s = 0; s < 16; s++) {
            Cubie t = cubieMul(&symCube[s], &a);
            Cubie b = cubieMul(&t, &symCube[symInv[s]]);
            flipConj[fl * 16 + s] = (uint16_t)getFlip(&b);
        }
    }

    static uint16_t sliceConj[N_SLICE * 16];
    static uint16_t sliceFlipXor[N_SLICE];
    for (int sl = 0; sl < N_SLICE; sl++) {
        Cubie a = cubieId();
        setSlice(&a, sl);
        uint16_t mask = 0;
        for (int i = 0; i < 11; i++) {
            int bit = (a.ep[i] >= 8 ? 1 : 0) ^ (i >= 8 ? 1 : 0);
            mask = (uint16_t)((mask << 1) | bit);
        }
        sliceFlipXor[sl] = mask;
        for (int m = 0; m < 18; m++) {
            Cubie b = cubieMul(&a, &allMove[m]);
            sliceMove[sl * 18 + m] = (uint16_t)getSlice(&b);
        }
        for (int s = 0; s < 16; s++) {
            Cubie t = cubieMul(&symCube[s], &a);
            Cubie b = cubieMul(&t, &symCube[symInv[s]]);
            sliceConj[sl * 16 + s] = (uint16_t)getSlice(&b);
        }
    }

    memfill(fsToSym, 0xFF, sizeof(fsToSym));
    uint32_t classId = 0;
    for (int sl = 0; sl < N_SLICE; sl++) {
        for (int fl = 0; fl < N_FLIP; fl++) {
            uint32_t raw = (uint32_t)sl * N_FLIP + (uint32_t)fl;
            if (fsToSym[raw] != 0xFFFFFFFFu) continue;
            repSlice[classId] = (uint16_t)sl;
            repFlip[classId] = (uint16_t)fl;
            uint16_t selfMask = 0;
            for (int s = 0; s < 16; s++) {
                uint32_t nsl = sliceConj[sl * 16 + s];
                uint32_t nfl = flipConj[fl * 16 + s] ^ (((s >> 1) & 1) ? sliceFlipXor[nsl] : 0u);
                uint32_t raw2 = nsl * N_FLIP + nfl;
                if (raw2 == raw) selfMask |= (uint16_t)(1u << s);
                if (fsToSym[raw2] == 0xFFFFFFFFu) {
                    fsToSym[raw2] = (classId << 4) | (uint32_t)symInv[s];
                }
            }
            fsSelfSym[classId] = selfMask;
            classId++;
        }
    }

    // Fast P1 Pruning Table build:
    // Reuse g1Hash memory (32 MB = 8M uint32s) as BFS queue for depths 0..7!
    memfill(p1Table, 0xFF, sizeof(p1Table));
    setP1(0, 0);

    uint32_t *q = (uint32_t *)g1Hash;
    uint32_t qh = 0, qt = 0;
    q[qt++] = 0; // packed (c << 12) | t (actually idx = c * 2187 + t fits in 28 bits! Use (c << 12) | t -> 28 bits)

    // Queue-based BFS for depths 0..7 (only ~851,000 states total -> fills 0..8 in ~0.3s!)
    for (int d = 0; d <= 7; d++) {
        uint32_t levelEnd = qt;
        while (qh < levelEnd) {
            uint32_t item = q[qh++];
            uint32_t cCls = item >> 12;
            uint32_t t = item & 0xFFFu;
            uint32_t fl0 = repFlip[cCls];
            uint32_t sl0 = repSlice[cCls];
            const uint16_t *tm = &twistMove[t * 18];
            const uint16_t *fm = &flipMove[fl0 * 18];
            const uint16_t *smv = &sliceMove[sl0 * 18];

            for (int m = 0; m < 18; m++) {
                uint32_t cs = fsToSym[(uint32_t)smv[m] * N_FLIP + (uint32_t)fm[m]];
                uint32_t nc = cs >> 4;
                uint32_t ns = cs & 15u;
                uint32_t nt = twistConj[(uint32_t)tm[m] * 16u + ns];
                uint32_t nidx = nc * N_TWIST + nt;
                if (getP1(nidx) == 15) {
                    setP1(nidx, d + 1);
                    if (d < 7) q[qt++] = (nc << 12) | nt;
                    uint16_t sm = fsSelfSym[nc];
                    if (sm != 1) {
                        for (int k = 1; k < 16; k++) {
                            if ((sm >> k) & 1) {
                                uint32_t kt = twistConj[nt * 16u + k];
                                uint32_t kidx = nc * N_TWIST + kt;
                                if (getP1(kidx) == 15) {
                                    setP1(kidx, d + 1);
                                    if (d < 7) q[qt++] = (nc << 12) | kt;
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // One cache-friendly forward scan for depth 8 -> 9 (7.95M states; skips 2 nibbles at a time)
    // Unvisited nibbles stay 15 (meaning >= 10, exact for 97.3% of all 140.9M states!)
    for (uint32_t cCls = 0; cCls < N_FS_SYM; cCls++) {
        uint32_t base = cCls * N_TWIST;
        uint32_t fl0 = repFlip[cCls];
        uint32_t sl0 = repSlice[cCls];
        uint32_t nextBase[18];
        uint32_t nextS[18];
        uint16_t nextSm[18];
        int loaded = 0;

        for (int t = 0; t < N_TWIST; t++) {
            if (getP1(base + (uint32_t)t) != 8) continue;
            if (!loaded) {
                loaded = 1;
                const uint16_t *fm = &flipMove[fl0 * 18];
                const uint16_t *smv = &sliceMove[sl0 * 18];
                for (int m = 0; m < 18; m++) {
                    uint32_t cs = fsToSym[(uint32_t)smv[m] * N_FLIP + (uint32_t)fm[m]];
                    uint32_t nc = cs >> 4;
                    nextBase[m] = nc * N_TWIST;
                    nextS[m] = cs & 15u;
                    nextSm[m] = fsSelfSym[nc];
                }
            }
            const uint16_t *tm = &twistMove[t * 18];
            for (int m = 0; m < 18; m++) {
                uint32_t nbase = nextBase[m];
                uint32_t nt = twistConj[(uint32_t)tm[m] * 16u + nextS[m]];
                uint32_t nidx = nbase + nt;
                if (getP1(nidx) == 15) {
                    setP1(nidx, 9);
                    uint16_t sm = nextSm[m];
                    if (sm != 1) {
                        for (int k = 1; k < 16; k++) {
                            if ((sm >> k) & 1) {
                                setP1(nbase + twistConj[nt * 16u + k], 9);
                            }
                        }
                    }
                }
            }
        }
    }

    // Phase 2 move & conjugation tables (fast perm-only loops)
    static uint16_t cpConj[N_CP * 16];
    for (int i = 0; i < N_CP; i++) {
        idxToPerm(i, repCpPerm[i], 8);
        idxToPerm(i, repEpPerm[i], 8);
    }
    for (int i = 0; i < N_CP; i++) {
        const uint8_t *p = repCpPerm[i];
        for (int g = 0; g < 10; g++) {
            const uint8_t *mcp = allMove[G1_MOVES[g]].cp;
            uint8_t out[8];
            for (int k = 0; k < 8; k++) out[k] = p[mcp[k]];
            cpMove[i * 10 + g] = (uint16_t)permToIdx(out, 8);
        }
        for (int m = 0; m < 18; m++) {
            const uint8_t *mcp = allMove[m].cp;
            uint8_t out[8];
            for (int k = 0; k < 8; k++) out[k] = p[mcp[k]];
            cpMove18[i * 18 + m] = (uint16_t)permToIdx(out, 8);
        }
        for (int s = 0; s < 16; s++) {
            const uint8_t *scp = symCube[s].cp;
            const uint8_t *icp = symCube[symInv[s]].cp;
            uint8_t out[8];
            for (int k = 0; k < 8; k++) out[k] = scp[p[icp[k]]];
            cpConj[i * 16 + s] = (uint16_t)permToIdx(out, 8);
        }
    }
    for (int i = 0; i < N_CP; i++) {
        const uint8_t *p = repEpPerm[i];
        for (int g = 0; g < 10; g++) {
            const uint8_t *mep = allMove[G1_MOVES[g]].ep;
            uint8_t out[8];
            for (int k = 0; k < 8; k++) out[k] = p[mep[k]];
            udepMove[i * 10 + g] = (uint16_t)permToIdx(out, 8);
        }
        for (int s = 0; s < 16; s++) {
            const uint8_t *sep = symCube[s].ep;
            const uint8_t *iep = symCube[symInv[s]].ep;
            uint8_t out[8];
            for (int k = 0; k < 8; k++) out[k] = sep[p[iep[k]]];
            udepConj[i * 16 + s] = (uint16_t)permToIdx(out, 8);
        }
    }
    for (int i = 0; i < N_SP; i++) {
        uint8_t sp[4];
        idxToPerm(i, sp, 4);
        for (int g = 0; g < 10; g++) {
            const uint8_t *mep = allMove[G1_MOVES[g]].ep;
            uint8_t out[4];
            for (int k = 0; k < 4; k++) out[k] = sp[mep[8 + k] - 8];
            spMove[i * 10 + g] = (uint8_t)permToIdx(out, 4);
        }
        for (int s = 0; s < 16; s++) {
            const uint8_t *sep = symCube[s].ep;
            const uint8_t *iep = symCube[symInv[s]].ep;
            uint8_t out[4];
            for (int k = 0; k < 4; k++) out[k] = (uint8_t)(sep[8 + sp[iep[8 + k] - 8]] - 8);
            spConj[i * 16 + s] = (uint8_t)permToIdx(out, 4);
        }
    }
    memfill(cpToSym, 0xFF, sizeof(cpToSym));
    static uint16_t repCp[N_CP_SYM];
    uint32_t cpCls = 0;
    for (int i = 0; i < N_CP; i++) {
        if (cpToSym[i] != 0xFFFFFFFFu) continue;
        repCp[cpCls] = (uint16_t)i;
        uint16_t sm = 0;
        for (int s = 0; s < 16; s++) {
            uint32_t c2 = cpConj[i * 16 + s];
            if (c2 == (uint32_t)i) sm |= (uint16_t)(1u << s);
            if (cpToSym[c2] == 0xFFFFFFFFu) cpToSym[c2] = (cpCls << 4) | (uint32_t)symInv[s];
        }
        cpSelfSym[cpCls] = sm;
        cpCls++;
    }

    // P2 pruning tables via fast queue BFS (reusing g1Hash before clearing it!)
    memfill(p2CpSp, 0xFF, sizeof(p2CpSp));
    p2CpSp[0] = 0;
    qh = 0; qt = 0;
    q[qt++] = 0;
    while (qh < qt) {
        uint32_t cur = q[qh++];
        uint8_t nd = (uint8_t)(p2CpSp[cur] + 1);
        uint32_t cp = cur / N_SP, sp = cur % N_SP;
        for (int g = 0; g < 10; g++) {
            uint32_t nidx = (uint32_t)cpMove[cp * 10 + g] * N_SP + spMove[sp * 10 + g];
            if (p2CpSp[nidx] == 255) { p2CpSp[nidx] = nd; q[qt++] = nidx; }
        }
    }

    memfill(p2EpSp, 0xFF, sizeof(p2EpSp));
    p2EpSp[0] = 0;
    qh = 0; qt = 0;
    q[qt++] = 0;
    while (qh < qt) {
        uint32_t cur = q[qh++];
        uint8_t nd = (uint8_t)(p2EpSp[cur] + 1);
        uint32_t ep = cur / N_SP, sp = cur % N_SP;
        for (int g = 0; g < 10; g++) {
            uint32_t nidx = (uint32_t)udepMove[ep * 10 + g] * N_SP + spMove[sp * 10 + g];
            if (p2EpSp[nidx] == 255) { p2EpSp[nidx] = nd; q[qt++] = nidx; }
        }
    }

    // Build maskToSlice, fsMinDist, cpMove18, ssMove18
    for (int mask = 0; mask < 4096; mask++) {
        int cnt = __builtin_popcount(mask);
        if (cnt == 4) {
            int a = 0, x = 0;
            for (int j = 11; j >= 0; j--) {
                if ((mask >> j) & 1) a += CNK[11 - j][++x];
            }
            maskToSlice[mask] = (uint16_t)a;
        }
    }
    for (uint32_t cCls = 0; cCls < N_FS_SYM; cCls++) {
        uint32_t base = cCls * N_TWIST;
        uint8_t mn = 10;
        for (int t = 0; t < N_TWIST; t++) {
            uint8_t v = (uint8_t)getP1(base + (uint32_t)t);
            if (v < mn) { mn = v; if (mn == 0) break; }
        }
        fsMinDist[cCls] = mn;
    }
    for (int sl = 0; sl < N_SLICE; sl++) {
        Cubie baseA = cubieId();
        setSlice(&baseA, sl);
        for (int sp = 0; sp < N_SP; sp++) {
            uint8_t spa[4];
            idxToPerm(sp, spa, 4);
            Cubie a = baseA;
            int idx = 0;
            for (int k = 0; k < 12; k++) if (a.ep[k] >= 8) a.ep[k] = (uint8_t)(8 + spa[idx++]);
            int ss = sl * 24 + sp;
            for (int m = 0; m < 18; m++) {
                const uint8_t *mep = allMove[m].ep;
                uint16_t mask = 0;
                uint8_t sp2[4]; int k2 = 0;
                for (int k = 0; k < 12; k++) {
                    uint8_t e = a.ep[mep[k]];
                    if (e >= 8) { mask |= (uint16_t)(1u << k); sp2[k2++] = (uint8_t)(e - 8); }
                }
                ssMove18[ss * 18 + m] = (uint16_t)(maskToSlice[mask] * 24 + permToIdx(sp2, 4));
            }
        }
    }


    // Build L1 bitmasks for p1Dist <= 1, 2, 3
    memzero(flOk, sizeof(flOk));
    memzero(slOk, sizeof(slOk));
    memzero(twOk, sizeof(twOk));
    for (uint32_t sl = 0; sl < N_SLICE; sl++) {
        for (uint32_t fl = 0; fl < N_FLIP; fl++) {
            uint32_t cs = fsToSym[sl * N_FLIP + fl];
            uint32_t c = cs >> 4;
            int md = fsMinDist[c];
            if (md > 3) continue;
            uint32_t s = cs & 15u;
            uint32_t base = c * N_TWIST;
            for (int tw = 0; tw < N_TWIST; tw++) {
                int d = getP1(base + twistConj[(uint32_t)tw * 16u + s]);
                if (d <= 3) {
                    for (int dd = d < 1 ? 1 : d; dd <= 3; dd++) {
                        flOk[dd][fl >> 6] |= (1ULL << (fl & 63));
                        slOk[dd][sl >> 6] |= (1ULL << (sl & 63));
                        twOk[dd][tw >> 6] |= (1ULL << (tw & 63));
                    }
                }
            }
        }
    }

    // Build G1 Radius-8 Hash Table (440,856 states in 8MB!)
    memzero(g1Hash, sizeof(g1Hash));
    uint32_t qHead = 0, qTail = 0;
    g1HashPut(0, 0);
    g1Queue[qTail++] = 0;

    while (qHead < qTail) {
        uint64_t item = g1Queue[qHead++];
        int dist = (int)(item >> 40);
        uint32_t cCls = (uint32_t)((item >> 21) & 0xFFFu);
        uint32_t udep = (uint32_t)((item >> 5) & 0xFFFFu);
        uint32_t sp = (uint32_t)(item & 0x1Fu);
        uint32_t cp = repCp[cCls];
        int ndist = dist + 1;

        for (int g = 0; g < 10; g++) {
            uint32_t ncp = cpMove[cp * 10 + g];
            uint32_t nudep = udepMove[udep * 10 + g];
            uint32_t nsp = spMove[sp * 10 + g];

            uint32_t cs = cpToSym[ncp];
            uint32_t ncCls = cs >> 4;
            uint32_t ns = cs & 15u;
            uint32_t cu = udepConj[nudep * 16 + ns];
            uint32_t csp = spConj[nsp * 16 + ns];
            uint64_t key = ((uint64_t)ncCls << 21) | ((uint64_t)cu << 5) | (uint64_t)csp;

            if (g1HashPut(key, ndist)) {
                uint16_t sm = cpSelfSym[ncCls];
                if (sm != 1) {
                    for (int k = 1; k < 16; k++) {
                        if ((sm >> k) & 1) {
                            uint32_t ku = udepConj[cu * 16 + k];
                            uint32_t ksp = spConj[csp * 16 + k];
                            uint64_t kkey = ((uint64_t)ncCls << 21) | ((uint64_t)ku << 5) | (uint64_t)ksp;
                            g1HashPut(kkey, ndist);
                        }
                    }
                }
                if (ndist < 8 && qTail < G1Q_CAP) {
                    g1Queue[qTail++] = key | ((uint64_t)ndist << 40);
                }
            }
        }
    }
}
// ============================================================
// Phase 2 Solver
// ============================================================

static uint8_t p2Path[24];
static int p2FoundLen;
static uint32_t workCounter;

static int reconstructG1R9(int cp, int udep, int sp, int dist, int depth) {
    for (int rem = dist; rem > 0; rem--) {
        int stepped = 0;
        for (int g = 0; g < 10; g++) {
            int ncp = cpMove[cp * 10 + g];
            int nudep = udepMove[udep * 10 + g];
            int nsp = spMove[sp * 10 + g];
            int d = g1LookupDist(ncp, nudep, nsp);
            if (d == rem - 1) {
                p2Path[depth++] = G1_MOVES[g];
                cp = ncp; udep = nudep; sp = nsp;
                stepped = 1;
                break;
            }
        }
        if (!stepped) return 0;
    }
    return 1;
}

static int p2Dfs(int cp, int udep, int sp, int rem, int lastFace, int depth) {
    workCounter++;
    if (rem <= 8) {
        int d = g1LookupDist(cp, udep, sp);
        if (d >= 0 && d <= rem) {
            if (reconstructG1R9(cp, udep, sp, d, depth)) {
                p2FoundLen = depth + d;
                return 1;
            }
        }
        return 0;
    }
    if (p2CpSp[cp * N_SP + sp] > rem) return 0;
    if (p2EpSp[udep * N_SP + sp] > rem) return 0;

    uint16_t mask = nextG1Mask[lastFace];
    while (mask) {
        int g = __builtin_ctz(mask);
        mask &= mask - 1;
        p2Path[depth] = G1_MOVES[g];
        if (p2Dfs(cpMove[cp * 10 + g], udepMove[udep * 10 + g], spMove[sp * 10 + g],
                  rem - 1, G1_FACE[g], depth + 1)) {
            return 1;
        }
    }
    return 0;
}

static int solveG1(int cp, int udep, int sp, int maxD2) {
    if (maxD2 < 0) return -1;
    workCounter++;
    int d9 = g1LookupDist(cp, udep, sp);
    if (d9 >= 0) {
        if (d9 <= maxD2) {
            reconstructG1R9(cp, udep, sp, d9, 0);
            p2FoundLen = d9;
            return d9;
        }
        return -1;
    }
    if (maxD2 <= 8) return -1;

    int h1 = p2CpSp[cp * N_SP + sp];
    int h2 = p2EpSp[udep * N_SP + sp];
    int h = h1 > h2 ? h1 : h2;
    if (h < 9) h = 9;
    if (h > maxD2) return -1;

    for (int d = h; d <= maxD2; d++) {
        if (p2Dfs(cp, udep, sp, d, 6, 0)) return p2FoundLen;
    }
    return -1;
}

// ============================================================
// Solution Recording
// ============================================================

static uint8_t bestMoves[64];
static int bestLen;
static Cubie origCube;

static void recordSolution(const uint8_t *moves, int len) {
    uint8_t tmp[64];
    int n = 0;
    for (int i = 0; i < len; i++) tmp[n++] = moves[i];
    int changed = 1;
    while (changed) {
        changed = 0;
        for (int i = 0; i + 1 < n; i++) {
            int f1 = tmp[i] / 3, f2 = tmp[i + 1] / 3;
            if (f1 == f2) {
                int p = ((tmp[i] % 3) + 1 + (tmp[i + 1] % 3) + 1) % 4;
                if (p == 0) {
                    for (int j = i + 2; j < n; j++) tmp[j - 2] = tmp[j];
                    n -= 2;
                } else {
                    tmp[i] = (uint8_t)(f1 * 3 + (p - 1));
                    for (int j = i + 2; j < n; j++) tmp[j - 1] = tmp[j];
                    n -= 1;
                }
                changed = 1;
                break;
            }
            if (f1 > f2 && f1 - f2 == 3) {
                uint8_t sw = tmp[i]; tmp[i] = tmp[i + 1]; tmp[i + 1] = sw;
                changed = 1;
                break;
            }
        }
    }
    if (n >= bestLen) return;
    Cubie c = origCube, c2;
    for (int i = 0; i < n; i++) { cubieMulFast(&c, &allMove[tmp[i]], &c2); c = c2; }
    if (!cubieIsSolved(&c)) return;
    bestLen = n;
    for (int i = 0; i < n; i++) bestMoves[i] = tmp[i];
}

static void recordViewSandwich(int v, const uint8_t *A, int k1, const uint8_t *M, int d2, const uint8_t *B, int k2) {
    int a = v % 3;
    int isInv = v >= 3;
    uint8_t seq[64];
    int n = 0;
    if (!isInv) {
        for (int i = 0; i < k1; i++) seq[n++] = axisMoveMap[a][A[i]];
        for (int i = 0; i < d2; i++) seq[n++] = axisMoveMap[a][M[i]];
        for (int i = 0; i < k2; i++) seq[n++] = axisMoveMap[a][B[i]];
    } else {
        for (int i = k2 - 1; i >= 0; i--) seq[n++] = axisMoveMap[a][INV_MOVE[B[i]]];
        for (int i = d2 - 1; i >= 0; i--) seq[n++] = axisMoveMap[a][INV_MOVE[M[i]]];
        for (int i = k1 - 1; i >= 0; i--) seq[n++] = axisMoveMap[a][INV_MOVE[A[i]]];
    }
    recordSolution(seq, n);
}

static inline int p1DistRaw(int fl, int sl, int tw) {
    uint32_t cs = fsToSym[(uint32_t)sl * N_FLIP + (uint32_t)fl];
    uint32_t c = cs >> 4;
    uint32_t s = cs & 15u;
    int v = getP1(c * N_TWIST + twistConj[(uint32_t)tw * 16u + s]);
    return (v == 15) ? 10 : v;
}

// ============================================================
// Stage 2: Batch-Shared Multi-Depth G1-Sandwich Search
// ============================================================

#define MAX_BATCH 16

static uint8_t swA[16];
static uint8_t swB[16];
static int swView;
static int swK1, swK2;
static Cubie swBaseY;
static uint32_t swWorkCap;
static int swAborted;
static int swStopLen;

typedef struct {
    Cubie orig;
    Cubie views[6];
    uint8_t bestMoves[64];
    int bestLen;
    uint32_t doneMask;
} CubeState;

static CubeState batch[MAX_BATCH];
static int batchN;
static uint32_t globalWork;
static uint32_t globalWorkCap;

static inline int getSS(const Cubie *c) {
    uint16_t mask = 0;
    uint8_t sp[4]; int k = 0;
    for (int i = 0; i < 12; i++) {
        if (c->ep[i] >= 8) { mask |= (uint16_t)(1u << i); sp[k++] = (uint8_t)(c->ep[i] - 8); }
    }
    return maskToSlice[mask] * 24 + permToIdx(sp, 4);
}

static inline int computeUdepAfterA(const Cubie *base, const uint8_t *A, int k1) {
    uint8_t ep0[12], ep1[12];
    for (int i = 0; i < 12; i++) ep0[i] = base->ep[i];
    uint8_t *a = ep0, *b = ep1;
    for (int step = 0; step < k1; step++) {
        const uint8_t *mep = allMove[A[step]].ep;
        for (int i = 0; i < 12; i++) b[i] = a[mep[i]];
        uint8_t *t = a; a = b; b = t;
    }
    return permToIdx(a, 8);
}

static void swPhase1Dfs(int fl, int sl, int tw, int cp, int ss, int rem, int lastFace, int depth) {
    if (swAborted || bestLen <= swStopLen) return;
    if (rem == 0) {
        int maxD2 = bestLen - 1 - (swK1 + swK2);
        if (maxD2 < 0) return;
        int sp = ss % 24;
        if (p2CpSp[cp * N_SP + sp] > maxD2) return;
        int udep = computeUdepAfterA(&swBaseY, swA, swK1);
        if (p2EpSp[udep * N_SP + sp] > maxD2) return;
        int d2 = solveG1(cp, udep, sp, maxD2);
        if (d2 >= 0) {
            recordViewSandwich(swView, swA, swK1, p2Path, d2, swB, swK2);
        }
        return;
    }

    workCounter++;
    if (workCounter > swWorkCap) {
        swAborted = 1;
        return;
    }

    uint32_t mask = nextMoveMask[lastFace];
    if (rem == 1) {
        mask &= 0x2D168u;
        const uint16_t *fm = &flipMove[fl * 18];
        const uint16_t *smv = &sliceMove[sl * 18];
        const uint16_t *tm = &twistMove[tw * 18];
        while (mask) {
            int m = __builtin_ctz(mask);
            mask &= mask - 1u;
            if (fm[m] != 0 || smv[m] != 0 || tm[m] != 0) continue;
            swA[depth] = (uint8_t)m;
            int ncp = cpMove18[cp * 18 + m];
            int nss = ssMove18[ss * 18 + m];
            swPhase1Dfs(0, 0, 0, ncp, nss, 0, m / 3, depth + 1);
            if (swAborted || bestLen <= swStopLen) return;
        }
        return;
    }

    int rem1 = rem - 1;
    const uint16_t *fm = &flipMove[fl * 18];
    const uint16_t *smv = &sliceMove[sl * 18];
    const uint16_t *tm = &twistMove[tw * 18];
    if (rem1 <= 3) {
        const uint64_t *fOk = flOk[rem1];
        const uint64_t *sOk = slOk[rem1];
        const uint64_t *tOk = twOk[rem1];
        while (mask) {
            int m = __builtin_ctz(mask);
            mask &= mask - 1u;
            int nfl = fm[m];
            if (!((fOk[nfl >> 6] >> (nfl & 63)) & 1ULL)) continue;
            int nsl = smv[m];
            if (!((sOk[nsl >> 6] >> (nsl & 63)) & 1ULL)) continue;
            int ntw = tm[m];
            if (!((tOk[ntw >> 6] >> (ntw & 63)) & 1ULL)) continue;
            uint32_t cs = fsToSym[(uint32_t)nsl * N_FLIP + (uint32_t)nfl];
            uint32_t c = cs >> 4;
            if (fsMinDist[c] > rem1) continue;
            int v = getP1(c * N_TWIST + twistConj[(uint32_t)ntw * 16u + (cs & 15u)]);
            if (v > rem1) continue;
            swA[depth] = (uint8_t)m;
            int ncp = cpMove18[cp * 18 + m];
            int nss = ssMove18[ss * 18 + m];
            swPhase1Dfs(nfl, nsl, ntw, ncp, nss, rem1, m / 3, depth + 1);
            if (swAborted || bestLen <= swStopLen) return;
        }
        return;
    }
    while (mask) {
        int m = __builtin_ctz(mask);
        mask &= mask - 1u;
        int nfl = fm[m];
        int nsl = smv[m];
        uint32_t cs = fsToSym[(uint32_t)nsl * N_FLIP + (uint32_t)nfl];
        uint32_t c = cs >> 4;
        if (fsMinDist[c] > rem1) continue;
        int ntw = tm[m];
        if (rem1 <= 9) {
            int v = getP1(c * N_TWIST + twistConj[(uint32_t)ntw * 16u + (cs & 15u)]);
            if (v > rem1) continue;
        }
        swA[depth] = (uint8_t)m;
        int ncp = cpMove18[cp * 18 + m];
        int nss = ssMove18[ss * 18 + m];
        swPhase1Dfs(nfl, nsl, ntw, ncp, nss, rem1, m / 3, depth + 1);
        if (swAborted || bestLen <= swStopLen) return;
    }
}

static void loadCubeToGlobals(int ci) {
    origCube = batch[ci].orig;
    bestLen = batch[ci].bestLen;
    for (int i = 0; i < bestLen; i++) bestMoves[i] = batch[ci].bestMoves[i];
}
static void saveGlobalsToCube(int ci) {
    if (bestLen < batch[ci].bestLen) {
        batch[ci].bestLen = bestLen;
        for (int i = 0; i < bestLen; i++) batch[ci].bestMoves[i] = bestMoves[i];
    }
}

static void swPremoveSingle(int ci, const Cubie *curY, int remB, int lastFace, int minK1, int maxK1, int v) {
    if (swAborted || bestLen <= swStopLen) return;
    if (remB == 0) {
        workCounter++;
        if (workCounter > swWorkCap) { swAborted = 1; return; }
        int fl = getFlip(curY);
        int sl = getSlice(curY);
        uint32_t cs = fsToSym[(uint32_t)sl * N_FLIP + (uint32_t)fl];
        uint32_t c = cs >> 4;
        int hi = maxK1;
        if (hi + swK2 >= bestLen) hi = bestLen - 1 - swK2;
        if (minK1 > hi) return;
        if (fsMinDist[c] > hi) return;
        int tw = getTwist(curY);
        int pv = getP1(c * N_TWIST + twistConj[(uint32_t)tw * 16u + (cs & 15u)]);
        int h = (pv == 15) ? 10 : pv;
        if (h > hi) return;
        int lo = h > minK1 ? h : minK1;
        swBaseY = *curY;
        int cp = getCP(curY);
        int ss = getSS(curY);
        for (int k1 = lo; k1 <= hi && !swAborted && bestLen > swStopLen; k1++) {
            if (k1 + swK2 >= bestLen) break;
            swK1 = k1;
            swPhase1Dfs(fl, sl, tw, cp, ss, k1, 6, 0);
        }
        return;
    }
    uint32_t mask = nextMoveMask[lastFace];
    if (remB == 1) mask &= 0x2D168u;
    while (mask) {
        int m = __builtin_ctz(mask);
        mask &= mask - 1u;
        swB[remB - 1] = (uint8_t)m;
        Cubie nextY;
        cubieMulFast(&allMove[m], curY, &nextY);
        swPremoveSingle(ci, &nextY, remB - 1, m / 3, minK1, maxK1, v);
        if (swAborted || bestLen <= swStopLen) return;
    }
}

static void runSingleSweepBit(int ci, int k2, int minK1, int maxK1, int vLimit, uint32_t cap, int bitId) {
    if (bitId >= 0 && ((batch[ci].doneMask >> bitId) & 1u)) return;
    if (globalWork >= globalWorkCap) return;
    uint32_t remG = globalWorkCap - globalWork;
    if (cap > remG) cap = remG;
    loadCubeToGlobals(ci);
    swK2 = k2;
    workCounter = 0;
    swWorkCap = cap;
    swAborted = 0;
    swStopLen = 14;
    for (int v = 0; v < vLimit && !swAborted && bestLen > swStopLen; v++) {
        if (k2 + minK1 >= bestLen) break;
        swView = v;
        swPremoveSingle(ci, &batch[ci].views[v], k2, 6, minK1, maxK1, v);
    }
    globalWork += workCounter;
    saveGlobalsToCube(ci);
    if (!swAborted && bitId >= 0) batch[ci].doneMask |= (1u << bitId);
}
static void runSingleSweep(int ci, int k2, int minK1, int maxK1, int vLimit, uint32_t cap) { runSingleSweepBit(ci, k2, minK1, maxK1, vLimit, cap, -1); }

// Batch-shared premove DFS for k2 >= 5: computes premove B ONCE, checks fast (fl, sl, tw) on eligible cubes!
static int shMinLen[MAX_BATCH];
static int shMinK1, shMaxK1, shVLimit;

static void shPremoveWalk(const Cubie *curB, int remB, int lastFace) {
    if (globalWork > globalWorkCap) return;
    if (remB == 0) {
        globalWork++;
        for (int ci = 0; ci < batchN; ci++) {
            if (batch[ci].bestLen < shMinLen[ci]) continue;
            int hi = shMaxK1;
            if (hi + swK2 >= batch[ci].bestLen) hi = batch[ci].bestLen - 1 - swK2;
            if (shMinK1 > hi) continue;

            for (int v = 0; v < shVLimit; v++) {
                if (batch[ci].bestLen < shMinLen[ci]) break;
                hi = shMaxK1;
                if (hi + swK2 >= batch[ci].bestLen) hi = batch[ci].bestLen - 1 - swK2;
                if (shMinK1 > hi) break;

                if (v == 0 && (ci & 3) == 0) { if (++globalWork > globalWorkCap) return; }
                const Cubie *V = &batch[ci].views[v];
                // Fast extract flip & slice of B * V without touching cp/ep arrays!
                uint16_t smask = 0;
                int fl = 0;
                for (int i = 0; i < 11; i++) {
                    uint8_t e = V->ep[i];
                    uint8_t be = curB->ep[e];
                    if (be >= 8) smask |= (uint16_t)(1u << i);
                    fl = (fl << 1) | (curB->eo[e] ^ V->eo[i]);
                }
                if (curB->ep[V->ep[11]] >= 8) smask |= (uint16_t)(1u << 11);
                int sl = maskToSlice[smask];

                uint32_t cs = fsToSym[(uint32_t)sl * N_FLIP + (uint32_t)fl];
                uint32_t c = cs >> 4;
                if (fsMinDist[c] > hi) continue;

                int tw = 0;
                for (int i = 0; i < 7; i++) {
                    uint8_t vc = V->cp[i];
                    tw = tw * 3 + MOD3[curB->co[vc] + V->co[i]];
                }
                int pv = getP1(c * N_TWIST + twistConj[(uint32_t)tw * 16u + (cs & 15u)]);
                int h = (pv == 15) ? 10 : pv;
                if (h > hi) continue;

                // Hit! Compute full B * V and run swPhase1Dfs
                loadCubeToGlobals(ci);
                cubieMulFast(curB, V, &swBaseY);
                int lo = h > shMinK1 ? h : shMinK1;
                int cp = getCP(&swBaseY);
                int ss = getSS(&swBaseY);
                swView = v;
                workCounter = 0;
                swWorkCap = (globalWork < globalWorkCap) ? (globalWorkCap - globalWork) : 0;
                if (swWorkCap > 5000000) swWorkCap = 5000000;
                swAborted = 0;
                swStopLen = 14;
                for (int k1 = lo; k1 <= hi && !swAborted && bestLen > swStopLen; k1++) {
                    if (k1 + swK2 >= bestLen) break;
                    swK1 = k1;
                    swPhase1Dfs(fl, sl, tw, cp, ss, k1, 6, 0);
                }
                globalWork += workCounter;
                saveGlobalsToCube(ci);
            }
        }
        return;
    }

    uint32_t mask = nextMoveMask[lastFace];
    if (remB == 1) mask &= 0x2D168u;
    while (mask) {
        int m = __builtin_ctz(mask);
        mask &= mask - 1u;
        swB[remB - 1] = (uint8_t)m;
        Cubie nextB;
        cubieMulFast(&allMove[m], curB, &nextB);
        shPremoveWalk(&nextB, remB - 1, m / 3);
        if (globalWork > globalWorkCap) return;
    }
}

static void runSharedSweep(int k2, int minK1, int maxK1, int vLimit, int minBestLen) {
    int any = 0;
    for (int ci = 0; ci < batchN; ci++) {
        shMinLen[ci] = minBestLen;
        if (batch[ci].bestLen >= minBestLen && k2 + minK1 < batch[ci].bestLen) any = 1;
    }
    if (!any || globalWork > globalWorkCap) return;
    swK2 = k2;
    shMinK1 = minK1;
    shMaxK1 = maxK1;
    shVLimit = vLimit;
    Cubie id = cubieId();
    shPremoveWalk(&id, k2, 6);
}

EXPORT uint8_t* getIoBuf(void) { return ioBuf; }

EXPORT int solveBatch(int nCubes, uint32_t budget) {
    initTables();
    if (nCubes > MAX_BATCH) nCubes = MAX_BATCH;
    batchN = nCubes;
    globalWork = 0;
    globalWorkCap = budget;

    for (int ci = 0; ci < batchN; ci++) {
        const uint8_t *in = ioBuf + ci * 40;
        for (int i = 0; i < 8; i++) { batch[ci].orig.cp[i] = in[i]; batch[ci].orig.co[i] = in[8 + i]; }
        for (int i = 0; i < 12; i++) { batch[ci].orig.ep[i] = in[16 + i]; batch[ci].orig.eo[i] = in[28 + i]; }
        batch[ci].bestLen = cubieIsSolved(&batch[ci].orig) ? 0 : 64;
        batch[ci].doneMask = 0;
        Cubie invX = cubieInv(&batch[ci].orig);
        for (int a = 0; a < 3; a++) {
            Cubie t1 = cubieMul(&axisRot[a], &batch[ci].orig);
            batch[ci].views[a] = cubieMul(&t1, &axisRotInv[a]);
            Cubie t2 = cubieMul(&axisRot[a], &invX);
            batch[ci].views[3 + a] = cubieMul(&t2, &axisRotInv[a]);
        }
    }

    // Stage 0: Fast initial solution (k2=0, k1<=11)
    for (int ci = 0; ci < batchN; ci++) {
        if (batch[ci].bestLen == 0) continue;
        loadCubeToGlobals(ci);
        workCounter = 0; swWorkCap = 1500000; swAborted = 0; swStopLen = 15;
        for (int k1 = 0; k1 <= 12 && !swAborted; k1++) {
            for (int v = 0; v < 6 && !swAborted; v++) {
                int f = getFlip(&batch[ci].views[v]), s = getSlice(&batch[ci].views[v]), t = getTwist(&batch[ci].views[v]);
                if (p1DistRaw(f, s, t) > k1) continue;
                swView = v; swK1 = k1; swK2 = 0; swBaseY = batch[ci].views[v];
                swPhase1Dfs(f, s, t, getCP(&swBaseY), getSS(&swBaseY), k1, 6, 0);
            }
            if (bestLen <= 20 && k1 >= 8) break;
        }
        globalWork += workCounter;
        saveGlobalsToCube(ci);
    }

    // Stage 1: Cheap individual sweeps covering ALL k1+k2 <= 12 for k2 <= 4
    static const uint8_t CHEAP[][3] = {
        {0, 9, 12},
        {1, 1, 11},
        {2, 2, 10},
        {3, 3, 9},
        {4, 4, 8},
    };
    for (int ci = 0; ci < batchN; ci++) {
        for (int s = 0; s < 5 && batch[ci].bestLen > 14; s++) {
            runSingleSweep(ci, CHEAP[s][0], CHEAP[s][1], CHEAP[s][2], 6, 2000000);
        }
    }

    // Stage 2: Batch-shared k2=5 (k1=5..7) and k2=6 (k1=6) for cubes >= 16
    runSharedSweep(5, 5, 7, 6, 16);
    runSharedSweep(6, 6, 6, 3, 16);
    runSharedSweep(5, 8, 8, 6, 18);

    // Stage 3: Priority Round-Robin (19+ -> 18 -> 17) with doneMask deduplication!
    static const uint8_t DEEP13[][2] = {{4,9},{3,10},{2,11},{1,12},{0,13}};
    static const uint8_t DEEP14[][2] = {{0,14},{1,13},{2,12},{3,11},{4,10}};

    // Round A: cubes still >= 19 get DEEP13 (bits 0..4) then (0,14) (bit 5)
    for (int s = 0; s < 5 && globalWork < globalWorkCap; s++) {
        for (int ci = 0; ci < batchN && globalWork < globalWorkCap; ci++) {
            if (batch[ci].bestLen >= 19) runSingleSweepBit(ci, DEEP13[s][0], DEEP13[s][1], DEEP13[s][1], 6, 8000000, s);
        }
    }
    for (int ci = 0; ci < batchN && globalWork < globalWorkCap; ci++) {
        if (batch[ci].bestLen >= 19) runSingleSweepBit(ci, 0, 14, 14, 6, 10000000, 5);
    }

    // Round B: cubes still >= 18 get DEEP13 (skipping already-done!) then (0,14)
    for (int s = 0; s < 5 && globalWork < globalWorkCap; s++) {
        for (int ci = 0; ci < batchN && globalWork < globalWorkCap; ci++) {
            if (batch[ci].bestLen >= 18) runSingleSweepBit(ci, DEEP13[s][0], DEEP13[s][1], DEEP13[s][1], 6, 8000000, s);
        }
    }
    for (int ci = 0; ci < batchN && globalWork < globalWorkCap; ci++) {
        if (batch[ci].bestLen >= 18) runSingleSweepBit(ci, 0, 14, 14, 6, 10000000, 5);
    }

    // Round C: shared (5,8) on >=17, DEEP13 on >=17, then remaining DEEP14 on >=18, then shared (6,7) on >=17
    if (globalWork < globalWorkCap) runSharedSweep(5, 8, 8, 6, 17);
    for (int s = 0; s < 5 && globalWork < globalWorkCap; s++) {
        for (int ci = 0; ci < batchN && globalWork < globalWorkCap; ci++) {
            if (batch[ci].bestLen >= 17) runSingleSweepBit(ci, DEEP13[s][0], DEEP13[s][1], DEEP13[s][1], 6, 8000000, s);
        }
    }
    for (int s = 1; s < 5 && globalWork < globalWorkCap; s++) {
        for (int ci = 0; ci < batchN && globalWork < globalWorkCap; ci++) {
            if (batch[ci].bestLen >= 18) runSingleSweepBit(ci, DEEP14[s][0], DEEP14[s][1], DEEP14[s][1], 6, 10000000, 5 + s);
        }
    }
    if (globalWork < globalWorkCap) runSharedSweep(5, 9, 9, 6, 18);
    if (globalWork < globalWorkCap) runSharedSweep(6, 7, 7, 6, 17);

    // Write output moves into ioBuf (each cube gets 64 bytes: len at [ci*64], moves at [ci*64+1..])
    for (int ci = 0; ci < batchN; ci++) {
        uint8_t *out = ioBuf + ci * 64;
        out[0] = (uint8_t)batch[ci].bestLen;
        for (int i = 0; i < batch[ci].bestLen; i++) out[1 + i] = batch[ci].bestMoves[i];
    }
    return (int)globalWork;
}
