/-!
# Ternary-logic straight-line programs

The model of section 2 and appendix D.1 of
*Bitsliced 4-bit S-boxes with AVX-512 ternary logic* (Kivilinna, 2026-11-15).

A gate is one `vpternlogd`: an arbitrary Boolean function of three operands,
given by the 8-bit truth table `imm`, where bit `4a + 2b + c` of `imm` is the
result for operand bits `a, b, c`.

Nodes are numbered as in the paper's SAT encoding (D.2): nodes `0..3` are the
inputs `x0..x3`, and node `3 + i` is gate `t_i`. An S-box input is
`x = x0 + 2 x1 + 4 x2 + 8 x3`, and output `j` is bit `j` of `S(x)`.

Evaluation is generic in the value type, so the same definition gives the
per-lane (Boolean) semantics, the bitsliced semantics on registers, and the
depth computation of section 3.3.
-/

namespace Ternlog

/-- One lane of `vpternlogd`: bit `4a + 2b + c` of `imm`. -/
def gate (imm : Fin 256) (a b c : Bool) : Bool :=
  imm.val.testBit ((if a then 4 else 0) + (if b then 2 else 0) + (if c then 1 else 0))

/-- A gate `T(a, b, c; imm)` with operand node indices `a, b, c`. -/
structure Gate where
  a : Nat
  b : Nat
  c : Nat
  imm : Fin 256
  deriving Repr, DecidableEq, Inhabited

/-- `T(a, b, c; imm)` as written in the paper. -/
def T (a b c : Nat) (imm : Fin 256) : Gate := ⟨a, b, c, imm⟩

/-- `a ^ b`, written as the ternary gate `T(a, b, b; 3c)`. -/
def xor2 (a b : Nat) : Gate := ⟨a, b, b, 0x3c⟩

/-- `~a & b`, written as the ternary gate `T(a, b, b; 0c)`. -/
def andn (a b : Nat) : Gate := ⟨a, b, b, 0x0c⟩

/-- A straight-line program: gates in order, and the nodes of the outputs
`y0, y1, y2, y3`. -/
structure Prog where
  gates : List Gate
  outs : List Nat
  deriving Repr, DecidableEq

/-- Evaluate gates in order, appending each result to the node list.
An operand index outside the list reads the default value. -/
def evalNodes {α : Type} (op : Fin 256 → α → α → α → α) (dflt : α) :
    List Gate → List α → List α
  | [], acc => acc
  | g :: gs, acc =>
      evalNodes op dflt gs (acc ++ [op g.imm (acc.getD g.a dflt) (acc.getD g.b dflt) (acc.getD g.c dflt)])

/-- The four input bits of `x`. -/
def inputs (x : Nat) : List Bool := [x.testBit 0, x.testBit 1, x.testBit 2, x.testBit 3]

/-- Values of all nodes for input `x`. -/
def nodes (p : Prog) (x : Nat) : List Bool := evalNodes gate false p.gates (inputs x)

/-- Output `j` of program `p` on input `x`. -/
def out (p : Prog) (x j : Nat) : Bool := (nodes p x).getD (p.outs.getD j 0) false

/-- Output value of `p` on `x` as a 4-bit number. -/
def run (p : Prog) (x : Nat) : Nat :=
  (if out p x 0 then 1 else 0) + (if out p x 1 then 2 else 0) +
  (if out p x 2 then 4 else 0) + (if out p x 3 then 8 else 0)

/-- An S-box given as the list `S(0) .. S(15)`. -/
abbrev Sbox := List Nat

/-- `p` computes the S-box `S`: every output bit agrees on every input. -/
def Computes (p : Prog) (S : Sbox) : Prop :=
  ∀ x : Fin 16, ∀ j : Fin 4, out p x j = (S.getD x 0).testBit j

instance (p : Prog) (S : Sbox) : Decidable (Computes p S) := by
  unfold Computes; infer_instance

private theorem nat4_bits : ∀ s : Fin 16, (s : Nat) =
    (if (s : Nat).testBit 0 then 1 else 0) + (if (s : Nat).testBit 1 then 2 else 0) +
    (if (s : Nat).testBit 2 then 4 else 0) + (if (s : Nat).testBit 3 then 8 else 0) := by
  decide

private theorem bits_nat4 : ∀ (b0 b1 b2 b3 : Bool) (j : Fin 4),
    ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) : Nat).testBit j = [b0, b1, b2, b3].getD j false := by
  decide

/-- `Computes` agrees with comparing whole output values. -/
theorem computes_iff_run (p : Prog) (S : Sbox) (hS : ∀ x : Fin 16, S.getD x 0 < 16) :
    Computes p S ↔ ∀ x : Fin 16, run p x = S.getD x 0 := by
  constructor
  · intro h x
    have e := nat4_bits ⟨S.getD x 0, hS x⟩
    simp only at e
    have h0 : out p x 0 = (S.getD x 0).testBit 0 := h x 0
    have h1 : out p x 1 = (S.getD x 0).testBit 1 := h x 1
    have h2 : out p x 2 = (S.getD x 0).testBit 2 := h x 2
    have h3 : out p x 3 = (S.getD x 0).testBit 3 := h x 3
    rw [run, h0, h1, h2, h3]
    exact e.symm
  · intro h x j
    rw [← h x, run, bits_nat4]
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl

end Ternlog
