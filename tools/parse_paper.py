#!/usr/bin/env python3
"""Parse Appendix A (Serpent programs) and Appendix C (class programs) from
pdftotext -layout output, simulate every program, and emit JSON.

Usage: parse_paper.py paper.txt out.json
"""
import json
import re
import sys

FOOTER = re.compile(r"^\s*\d+ / 51\s*$")

# Serpent S-boxes from the Serpent specification (bitslice convention:
# input x = x0 + 2x1 + 4x2 + 8x3, output bit j = word j).
SERPENT = [
    [3, 8, 15, 1, 10, 6, 5, 11, 14, 13, 4, 2, 7, 0, 9, 12],
    [15, 12, 2, 7, 9, 0, 5, 10, 1, 11, 14, 8, 6, 13, 3, 4],
    [8, 6, 7, 9, 3, 12, 10, 15, 13, 1, 14, 4, 0, 11, 5, 2],
    [0, 15, 11, 8, 12, 9, 6, 3, 13, 1, 2, 4, 10, 7, 5, 14],
    [1, 15, 8, 3, 12, 0, 11, 6, 2, 5, 4, 10, 9, 14, 7, 13],
    [15, 5, 2, 11, 4, 10, 9, 12, 0, 3, 14, 8, 13, 6, 7, 1],
    [7, 2, 12, 5, 8, 4, 6, 11, 14, 9, 1, 15, 13, 3, 10, 0],
    [1, 13, 15, 0, 14, 8, 2, 11, 7, 4, 12, 10, 9, 3, 5, 6],
]


def inverse(s):
    r = [0] * 16
    for i, v in enumerate(s):
        r[v] = i
    return r


def parse_expr(e):
    """Return (operands, imm) with operands as node names."""
    e = e.replace(" ", "")
    m = re.fullmatch(r"T\(([tx]\d+),([tx]\d+),([tx]\d+);([0-9a-f]{2})\)", e)
    if m:
        return [m.group(1), m.group(2), m.group(3)], int(m.group(4), 16)
    m = re.fullmatch(r"([tx]\d+)\^([tx]\d+)", e)
    if m:  # a ^ b as T(a, b, b; 0x3c)?  keep as 2-operand xor
        return [m.group(1), m.group(2)], "xor"
    m = re.fullmatch(r"~([tx]\d+)&([tx]\d+)", e)
    if m:
        return [m.group(1), m.group(2)], "andn"
    raise ValueError("bad expr " + e)


def parse_program(text):
    text = re.sub(r"\s+", " ", text)
    gates = []
    for m in re.finditer(r"t(\d+) ?= ?((?:T\([^)]*\))|(?:~?[tx]\d+ ?[\^&] ?[tx]\d+))", text):
        idx = int(m.group(1))
        assert idx == len(gates) + 1, (idx, text)
        ops, imm = parse_expr(m.group(2))
        gates.append({"ops": ops, "imm": imm})
    ym = re.findall(r"y ?= ?\(([^)]*)\)", text)
    assert len(ym) == 1, text
    outs = [s.strip() for s in ym[0].split(",")]
    assert len(outs) == 4, outs
    return {"gates": gates, "outs": outs}


def simulate(prog):
    val = {"x0": 0xAAAA, "x1": 0xCCCC, "x2": 0xF0F0, "x3": 0xFF00}
    for i, g in enumerate(prog["gates"]):
        o = [val[n] for n in g["ops"]]
        if g["imm"] == "xor":
            v = o[0] ^ o[1]
        elif g["imm"] == "andn":
            v = ~o[0] & o[1] & 0xFFFF
        else:
            a, b, c = o
            v = 0
            for t in range(16):
                idx = 4 * ((a >> t) & 1) + 2 * ((b >> t) & 1) + ((c >> t) & 1)
                v |= ((g["imm"] >> idx) & 1) << t
        val["t%d" % (i + 1)] = v
    ys = [val[n] for n in prog["outs"]]
    return [sum(((ys[j] >> x) & 1) << j for j in range(4)) for x in range(16)]


def parse_appendix_a(lines):
    """lines: Appendix A text lines. Returns {section: {name: program}}."""
    sections = {}
    sec = None
    cols = []  # list of [name, startcol, textlines]
    hdr = re.compile(r"(S\d(?:-1)?), (\d+) gates")
    for line in lines:
        if FOOTER.match(line):
            continue
        ms = re.match(r"^(A\.\d) ", line)
        if ms:
            sec = ms.group(1)
            sections[sec] = {}
            continue
        hs = list(hdr.finditer(line))
        if hs:
            cols = []
            for h in hs:
                name = h.group(1).replace("-1", "i")
                prog = {"ngates": int(h.group(2)), "lines": []}
                sections[sec][name] = prog
                cols.append((h.start(), prog))
            continue
        if not cols or not line.strip():
            continue
        for m in re.finditer(r"\S(?:.*?)(?=\s{3,}|$)", line):
            start = m.start()
            # choose column whose start is nearest at or before
            best = None
            for c0, prog in cols:
                if c0 - 4 <= start:
                    best = prog
            best["lines"].append(m.group(0))
    out = {}
    for sec, progs in sections.items():
        out[sec] = {}
        for name, p in progs.items():
            prog = parse_program(" ".join(p["lines"]))
            assert len(prog["gates"]) == p["ngates"], (sec, name)
            out[sec][name] = prog
    return out


def parse_appendix_c(lines):
    rows = []
    cur = None
    rowre = re.compile(r"^\s*(\S*)\s+([0-9a-f]{16})\s+(\d+\+?)\s+(\d+)\s+([0-9a-f]{16})\s*(.*)$")
    for line in lines:
        if FOOTER.match(line) or not line.strip():
            continue
        m = rowre.match(line)
        if m:
            cur = {"label": m.group(1), "canon": m.group(2), "cost2": m.group(3),
                   "ngates": int(m.group(4)), "member": m.group(5), "text": [m.group(6)]}
            rows.append(cur)
            continue
        if cur is None:
            continue
        s = line.strip()
        lab = re.match(r"^(\d+_\d+)\s*(.*)$", s)
        if lab and cur["label"].endswith("-"):
            cur["label"] += lab.group(1)
            s = lab.group(2)
        cur["text"].append(s)
    out = []
    for r in rows:
        prog = parse_program(" ".join(r["text"]))
        assert len(prog["gates"]) == r["ngates"], r
        out.append({"label": r["label"], "canon": r["canon"], "cost2": r["cost2"],
                    "member": [int(c, 16) for c in r["member"]], "prog": prog})
    return out


def main():
    lines = open(sys.argv[1]).read().replace("\f", "").split("\n")
    ia = next(i for i, l in enumerate(lines) if l.startswith("Appendix A:"))
    ib = next(i for i, l in enumerate(lines) if l.startswith("Appendix B:"))
    ic = next(i for i, l in enumerate(lines) if l.startswith("Appendix C:"))
    idd = next(i for i, l in enumerate(lines) if l.startswith("Appendix D:"))
    a = parse_appendix_a(lines[ia:ib])
    c = parse_appendix_c(lines[ic:idd])

    tables = {}
    for i, s in enumerate(SERPENT):
        tables["S%d" % i] = s
        tables["S%di" % i] = inverse(s)

    bad = 0
    for sec, progs in a.items():
        assert len(progs) == 16, (sec, len(progs))
        for name, p in progs.items():
            if simulate(p) != tables[name]:
                print("MISMATCH", sec, name)
                bad += 1
    labels = [r["label"] for r in c]
    assert len(c) == 302 and len(set(labels)) == 302, (len(c), len(set(labels)))
    for r in c:
        if simulate(r["prog"]) != r["member"]:
            print("MISMATCH class", r["label"])
            bad += 1
    print("appendix A:", {k: len(v) for k, v in a.items()}, "appendix C:", len(c), "mismatches:", bad)
    json.dump({"serpent_tables": tables, "appendixA": a, "appendixC": c}, open(sys.argv[2], "w"), indent=1)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
