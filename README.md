# Lean proofs for "Bitsliced 4-bit S-boxes with AVX-512 ternary logic"

Machine-checked claims from Kivilinna, *Bitsliced 4-bit S-boxes with AVX-512
ternary logic*, version 2026-12-03 (appendix E describes these proofs). A copy
of the paper is in [`paper/`](paper/); it is also at
<https://jukivili.kapsi.fi/web/4bit_sbox_ternlog/>.

Lean 4.36.0. The library `TernlogSboxes` uses core only; `TernlogCoverage`
(coverage of all permutations) uses Mathlib. There is no `sorry`. Every proof is
checked by the kernel, using only `propext`, `Classical.choice` and
`Quot.sound`, except the results of the exhaustive searches and finite checks
(`search`, `psearch`, `dsearch … = false`, `certAll`, `canonCheck`, and the
facts of `Orbits.lean`): these are evaluated by `native_decide`, which adds
trust in the compiler (`Lean.ofReduceBool`). That the searches are complete is
kernel-checked.

```
lake build          # about 40 CPU-hours from scratch
```

The time is the gate-count searches. Modules build in parallel, but each Lean
process needs up to about 1 GB, so watch memory on many-core machines.

* Serpent: the 6-gate refutations (`MinSerpentA/B`) take about 6 minutes each,
  the four 7-gate refutations (`Min8/*`) about 48 minutes each.
* Class minimums (`ClassMin/*`): the 300 classes in `G00`–`G14` take about
  1.3 hours in total, and classes 1-8_5 and 1-8_6 about 8–10 hours each, split
  into 24 chunks (`H1_8_5_*`, `H1_8_6_*`) of 17–30 minutes.
* Lowest objective at 7 gates (`DepthMin/*`): about 1.5 hours per S-box, split
  into 8 chunks of 9–32 minutes each.

Everything else builds in about 3 minutes:

```
lake build TernlogSboxes.SerpentDepth TernlogSboxes.ClassSummary
```

## Status of the paper's claims

| Claim | Where | Status |
|---|---|---|
| All 48 Serpent programs (A.1, A.2, A.3) compute S0–S7 / S0⁻¹–S7⁻¹ | `Serpent.lean` | **proved** |
| Gate counts of the listed programs (section 3.1, "chosen gates" of section 3.3) | `SerpentDepth.lean` | **proved** |
| All 302 appendix C programs compute their stated member | `Classes.lean` | **proved** |
| Each member is affine equivalent to the stated canonical form (explicit A, a, B, b) | `Classes.lean` | **proved** |
| 302 rows, distinct labels, distinct canonical forms | `ClassSummary.lean` | **proved** |
| Listed programs: all ≤ 7 gates, only 1-8_5 and 1-8_6 use 7 | `ClassSummary.lean` | **proved** (upper bound) |
| Section 4 table (two-input cost vs ternlog cost) matches appendix C | `ClassSummary.lean` | **proved** |
| Bitslicing: on registers of any width, each lane computes the S-box; with D.1 inputs the outputs are the truth tables | `Bitslice.lean` | **proved** |
| Round-depth objective of each A.1/A.2/A.3 program equals the section 3.3 table (48 values) | `SerpentDepth.lean` | **proved** |
| Every output bit of every Serpent S-box depends on all four inputs | `SerpentDepth.lean` | **proved** |
| Encryption objective ≥ 6 for **any** program | `LowerBounds.lean`, `SerpentDepth.lean` | **proved** |
| Decryption objective ≥ 4 for **any** program (the y0 = x3 ⊕ f argument) | `LowerBounds.lean`, `SerpentDepth.lean` | **proved** |
| Decryption optimum is exactly 4 for every inverse S-box (A.2 attains it); SI3 attains it at 8 gates | `SerpentDepth.lean` | **proved** |
| Gate-count minimality: S0–S2, S4–S6 and their inverses need exactly 7 gates | `MinGates.lean`, `MinSerpentA/B.lean`, `MinSerpent.lean` | **proved** (`native_decide`) |
| Gate-count minimality: S3, S7, S3⁻¹, S7⁻¹ need exactly 8 gates | `MinSearch.lean`, `Min8/*.lean` | **proved** (`native_decide`) |
| Class minimums: for each of the 302 classes, the listed program's gate count is the minimum over all members | `ClassSearch.lean`, `ClassReduce.lean`, `ClassMin/*.lean` | **proved** (`native_decide`) |
| Canonical forms are lexicographically smallest in their class (D.8) | `CanonMin.lean`, `CanonAll.lean` | **proved** (`native_decide`) |
| The 302 classes cover all 4-bit permutations | `Orbits.lean`, `TernlogCoverage.lean` (Mathlib) | **proved** (`native_decide`) |
| Lowest objective at the minimum gate count ("lowest at min gates" of section 3.3) for the twelve S-boxes with 7 gates | `DepthSearch.lean`, `DepthMin/*.lean` | **proved** (`native_decide`) |
| Lowest objective at 8 gates for S3, S7, S7⁻¹; encryption objective 6 impossible with up to two extra gates | — | open (SAT; 4–6 hidden gates are out of reach of the exhaustive search) |
| Symmetry-breaking soundness (D.3, D.5) | — | not needed for the proved claims: every search here is proved complete directly |

## Model

`Basic.lean` follows D.1: `gate imm a b c` is bit `4a + 2b + c` of `imm`; node
`0..3` are `x0..x3` and node `3 + i` is `t_i`; `x = x0 + 2x1 + 4x2 + 8x3`, output
`j` is bit `j` of `S(x)`. `Computes p S` compares every output bit on all 16
inputs. `a ^ b` and `~a & b` are written as the gates `T(a, b, b; 3c)` and
`T(a, b, b; 0c)`.

`Depth.lean` follows D.1 for depth: dependence on an operand is read off `imm`,
a gate is one deeper than the deepest operand it depends on, and the objective
is `max_j (depth(y_j) + T[j] + P[j])`. The key lemma `depth_of_sensitive`: if a
node's value changes when input `j` is flipped, its depth is at least `A[j]`,
plus one if it is a gate. It holds for every program, so the lower bounds in
`LowerBounds.lean` quantify over all programs of any size.

The decryption bound needs one fact per inverse S-box, `NoTwoInputForm`: output
0 is not `F(u, v)` with each of `u, v` either `x3` or a function of `x0, x1, x2`.
This is slightly stronger than the paper's "no y0 = x3 ⊕ f(x0, x1, x2)", and
it removes the need for the balance/XOR step.

## Provenance of the data

The programs were extracted from the PDF text of version 2026-11-15
(`data/paper-2026-11-15.txt`; appendices A and C are unchanged in 2026-12-03)
by `tools/parse_paper.py`, which
also simulates them. The Serpent tables come from the Serpent specification
(not from the paper); that all 48 programs compute them cross-checks both the
tables and the extraction. `tools/canon.c` reimplements D.8 independently, and
it reproduces all 302 canonical forms; it also supplies the affine witnesses.
`tools/gen_lean.py` generates `Serpent.lean` and `Classes.lean`.

## Toward the open claims

* **Gate-count minimality** (done for Serpent). `search` (`MinGates.lean`) and
  `psearch` (`MinSearch.lean`) are proved complete for every program as
  defined in `Basic.lean`, so no symmetry-breaking argument has to be trusted.
  `psearch` prunes complements (only values with the top bit clear, never the
  complement of a present value), orders hidden gates that were computable
  earlier (the proof picks the largest computable value of the program at each
  branch), and deduplicates candidates. A kernel-only proof would need a much
  smaller search or checked LRAT certificates.
* **Class minimums** (done). A member of the class of `C` is `g ∘ C ∘ f` with
  affine permutations `f`, `g` (maps preserving `x ⊕ y ⊕ z`, given with their
  inverses). Renaming rows by `f⁻¹` turns any program for a member into a
  sequence from four distinct nonzero linear tables (up to complement) that
  reaches component tables `u·C` (up to complement) telling all 16 rows apart
  (`class_min`). `csearch` is complete for that goal; its budget bound counts
  blocks of rows not yet told apart (one table at most doubles them), so no
  linear algebra is needed. The certificates cover all 1365 sets of four
  linear tables and are generated by `tools/gen_classmin.py`.
* **Canonical forms** (done). The lemma `fuse_sound`: for fixed
  `A, a`, the greedy `B, b` of D.8 give a table at most every other choice
  (only linearity and injectivity of `B` are used). `canonCheck` compares `K`
  with the greedy table for all 20160 invertible `A` and 16 constants `a`,
  stopping at the first difference. The statement covers the class of `K`
  itself (`AffineEquiv Tb K …`).
* **Lowest objective at the minimum gate count** (done for 7 gates). `dsearch`
  is `psearch` whose leaves check the objective bound on the final set of
  values, so its prunings stay valid; once the targets are present it may still
  add values, since they can only lower depths. `node_reach`: a program node of
  depth `d` lies in the level set `reach A F d` (values computable from the
  previous level, using only the operands `imm` depends on). For outputs under
  folding, a native gate is credited with its operands up to complement, which
  only lowers the bound (`depthOK_sound`). `LowestAt m S 7 L` combines the A.1
  program (objective `L`) with the refutation of `L − 1`.
* **Coverage of all permutations** (done). The pairs of affine permutations
  act on permutations by `(f, g) • S = g ∘ S ∘ f⁻¹`. `Orbits.lean` (core)
  computes the 322560 affine maps, checks that their tables are distinct, and
  counts the stabiliser of each canonical form; `TernlogCoverage.lean` (Mathlib)
  turns these into cardinalities by explicit bijections, applies
  orbit–stabilizer, shows the 302 orbits are disjoint (two canonical forms in
  one orbit would each be at most the other), and since their sizes sum to 16!
  they cover every permutation (`coverage`). Build it with
  `lake exe cache get && lake build TernlogCoverage`.
