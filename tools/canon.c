/* Canonical form (paper D.8) of 4-bit permutations read from stdin, one
 * 16-hex-digit table per line; prints the canonical form per line. */
#include <stdio.h>
#include <string.h>

static int lin(const int *c, int x) {
    int r = 0;
    for (int i = 0; i < 4; i++)
        if (x >> i & 1) r ^= c[i];
    return r;
}

int main(void) {
    static int As[20160][4];
    int na = 0;
    for (int a = 1; a < 16; a++) for (int b = 1; b < 16; b++)
    for (int c = 1; c < 16; c++) for (int e = 1; e < 16; e++) {
        int cols[4] = {a, b, c, e}, seen[16] = {0};
        int ok = 1;
        for (int x = 0; x < 16; x++) {
            int v = lin(cols, x);
            if (seen[v]) { ok = 0; break; }
            seen[v] = 1;
        }
        if (ok) memcpy(As[na++], cols, sizeof cols);
    }
    if (na != 20160) { fprintf(stderr, "na=%d\n", na); return 1; }
    char line[64];
    while (fgets(line, sizeof line, stdin)) {
        int S[16];
        for (int i = 0; i < 16; i++) sscanf(line + i, "%1x", &S[i]);
        int best[16], bk = -1, ba = -1, bmap[16], bs0 = 0;
        best[0] = 99;
        for (int k = 0; k < na; k++)
            for (int a = 0; a < 16; a++) {
                int map[16], out[16], nxt = 1, s0 = S[lin(As[k], 0) ^ a];
                for (int i = 0; i < 16; i++) map[i] = -1;
                map[0] = 0;
                int better = 0, decided = 0;
                for (int x = 0; x < 16; x++) {
                    int y = S[lin(As[k], x) ^ a] ^ s0;
                    if (map[y] < 0) {
                        int m2[16];
                        memcpy(m2, map, sizeof m2);
                        for (int s = 0; s < 16; s++)
                            if (map[s] >= 0) m2[s ^ y] = map[s] ^ nxt;
                        memcpy(map, m2, sizeof m2);
                        nxt <<= 1;
                    }
                    out[x] = map[y];
                    if (!decided) {
                        if (out[x] < best[x]) { better = 1; decided = 1; }
                        else if (out[x] > best[x]) { decided = 1; break; }
                    }
                }
                if (better) { memcpy(best, out, sizeof best); bk = k; ba = a; memcpy(bmap, map, sizeof bmap); bs0 = s0; }
            }
        for (int i = 0; i < 16; i++) printf("%x", best[i]);
        /* witness: canon(x) = B(S(A x ^ a)) ^ b, B given by images of 1,2,4,8 */
        printf(" %d %d %d %d %d %d %d %d %d %d\n", As[bk][0], As[bk][1], As[bk][2], As[bk][3], ba,
               bmap[1], bmap[2], bmap[4], bmap[8], bmap[bs0]);
    }
    return 0;
}
