#!/usr/bin/env python3
"""Cross-check, in Python, claims that will also be proven in Lean:
canonical forms (D.8) of Appendix C members, and round-depth objectives (D.1)
of the Appendix A programs against the section 3.3 table."""
import itertools
import json
import sys

d = json.load(open(sys.argv[1]))

# ---- canonical form (D.8) ----

def lin(cols, x):
    r = 0
    for i in range(4):
        if (x >> i) & 1:
            r ^= cols[i]
    return r

def invertible(cols):
    span = {0}
    for c in cols:
        if c in span:
            return False
        span |= {s ^ c for s in span}
    return True

ALLA = [cols for cols in itertools.product(range(1, 16), repeat=4) if invertible(cols)]
assert len(ALLA) == 20160

def canon(S):
    best = None
    for cols in ALLA:
        for a in range(16):
            v = [S[lin(cols, x) ^ a] for x in range(16)]
            s0 = v[0]
            v = [y ^ s0 for y in v]
            # greedy output map
            basis = []   # (source value, image)
            m = {0: 0}
            out = []
            nxt = 1
            for y in v:
                if y not in m:
                    newm = dict(m)
                    for src, img in m.items():
                        newm[src ^ y] = img ^ nxt
                    m = newm
                    nxt <<= 1
                out.append(m[y])
            t = tuple(out)
            if best is None or t < best:
                best = t
    return "".join("%x" % x for x in best)

if "--canon" in sys.argv:
    bad = 0
    for r in d["appendixC"]:
        c = canon(r["member"])
        if c != r["canon"]:
            print("canon mismatch", r["label"], c, r["canon"]); bad += 1
    print("canonical forms checked:", len(d["appendixC"]), "bad:", bad,
          "distinct:", len({r["canon"] for r in d["appendixC"]}))

# ---- depth objective (D.1) ----

def deps(g):
    if g["imm"] in ("xor", "andn"):
        return [0, 1]
    imm = g["imm"]
    res = []
    for slot, bit in ((0, 4), (1, 2), (2, 1)):
        if any(((imm >> p) & 1) != ((imm >> (p ^ bit)) & 1) for p in range(8)):
            res.append(slot)
    return res

def native(g):
    if g["imm"] in ("xor", "andn"):
        return True
    ds = deps(g)
    if len(ds) != 2:
        return False
    return (g["imm"] & 1) == 0  # all-zero operand index gives 0, the third slot is irrelevant

def objective(prog, A, T, fold):
    depth = {"x%d" % i: A[i] for i in range(4)}
    gates = {}
    for i, g in enumerate(prog["gates"]):
        n = "t%d" % (i + 1)
        gates[n] = g
        depth[n] = 1 + max(depth[g["ops"][s]] for s in deps(g))
    obj = 0
    for j, o in enumerate(prog["outs"]):
        p = 1 if (fold and o in gates and not native(gates[o])) else 0
        obj = max(obj, depth[o] + T[j] + p)
    return obj

ENC = ((3, 0, 3, 1), (2, 1, 2, 0), False)
DEC = ((0, 0, 0, 1), (1, 0, 0, 0), True)
# section 3.3 table: name -> (first solution [A.3], lowest at min gates [A.1], chosen [A.2])
TABLE = {
 "S0": (9, 8, 7), "S1": (9, 7, 7), "S2": (9, 7, 7), "S3": (8, 7, 7), "S4": (11, 8, 7),
 "S5": (10, 8, 7), "S6": (10, 8, 7), "S7": (9, 8, 7),
 "S0i": (6, 5, 4), "S1i": (6, 6, 4), "S2i": (8, 5, 4), "S3i": (8, 4, 4), "S4i": (7, 7, 4),
 "S5i": (8, 6, 4), "S6i": (8, 5, 4), "S7i": (6, 5, 4),
}
bad = 0
for name, (fs, low, ch) in TABLE.items():
    A, T, f = DEC if name.endswith("i") else ENC
    got = tuple(objective(d["appendixA"][s][name], A, T, f) for s in ("A.3", "A.1", "A.2"))
    if got != (fs, low, ch):
        print("objective mismatch", name, got, (fs, low, ch)); bad += 1
print("objectives checked: 48, bad:", bad)
