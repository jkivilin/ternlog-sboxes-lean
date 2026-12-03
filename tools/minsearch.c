/* Prototype of the search to be proven complete in Lean.
 *
 * search(W, G): W = list of 16-bit tables (starts with x0..x3), G = gate budget.
 *   if all targets in W: found
 *   if G < #missing targets: fail
 *   if some missing target is a function of a triple of W: add the first one (cost 1)
 *   else if G == #missing: fail
 *   else for each distinct h not in W that is a function of a triple of W:
 *          search(W + h, G - 1)
 *
 * Usage: minsearch G  (reads S-box rows "name hex16" from stdin)
 */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <time.h>

static uint16_t Y[4];
static long nodes, leaves;

static int funof3(uint16_t t, uint16_t a, uint16_t b, uint16_t c) {
    for (int p = 0; p < 8; p++) {
        uint16_t m = ((p & 4) ? a : ~a) & ((p & 2) ? b : ~b) & ((p & 1) ? c : ~c);
        uint16_t s = t & m;
        if (s != 0 && s != m) return 0;
    }
    return 1;
}

static int inW(const uint16_t *W, int n, uint16_t v) {
    for (int i = 0; i < n; i++) if (W[i] == v) return 1;
    return 0;
}

static int addable(const uint16_t *W, int n, uint16_t t) {
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) for (int k = j + 1; k < n; k++)
        if (funof3(t, W[i], W[j], W[k])) return 1;
    return 0;
}

static uint16_t tern(int imm, uint16_t a, uint16_t b, uint16_t c) {
    uint16_t r = 0;
    for (int p = 0; p < 8; p++)
        if (imm >> p & 1)
            r |= ((p & 4) ? a : ~a) & ((p & 2) ? b : ~b) & ((p & 1) ? c : ~c);
    return r;
}

static int search(uint16_t *W, int n, int G) {
    nodes++;
    int missing = 0;
    for (int j = 0; j < 4; j++) if (!inW(W, n, Y[j])) missing++;
    if (missing == 0) return 1;
    if (G < missing) { leaves++; return 0; }
    for (int j = 0; j < 4; j++)
        if (!inW(W, n, Y[j]) && addable(W, n, Y[j])) {
            W[n] = Y[j];
            return search(W, n + 1, G - 1);
        }
    if (G == missing) { leaves++; return 0; }
    static uint8_t seen[12][65536 / 8];
    uint8_t *sn = seen[n];
    memset(sn, 0, 65536 / 8);
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) for (int k = j + 1; k < n; k++)
        for (int imm = 0; imm < 256; imm++) {
            uint16_t h = tern(imm, W[i], W[j], W[k]);
            if (sn[h >> 3] >> (h & 7) & 1) continue;
            sn[h >> 3] |= 1 << (h & 7);
            if (inW(W, n, h)) continue;
            W[n] = h;
            if (search(W, n + 1, G - 1)) return 1;
        }
    return 0;
}

int main(int argc, char **argv) {
    int G = atoi(argv[1]);
    char name[32], hex[32];
    while (scanf("%31s %31s", name, hex) == 2) {
        int S[16];
        for (int i = 0; i < 16; i++) sscanf(hex + i, "%1x", &S[i]);
        for (int j = 0; j < 4; j++) {
            Y[j] = 0;
            for (int x = 0; x < 16; x++) if (S[x] >> j & 1) Y[j] |= 1 << x;
        }
        uint16_t W[16] = {0xaaaa, 0xcccc, 0xf0f0, 0xff00};
        nodes = leaves = 0;
        clock_t t0 = clock();
        int r = search(W, 4, G);
        printf("%-4s G=%d found=%d nodes=%ld leaves=%ld %.2fs\n", name, G, r, nodes, leaves,
               (double)(clock() - t0) / CLOCKS_PER_SEC);
        fflush(stdout);
    }
    return 0;
}
