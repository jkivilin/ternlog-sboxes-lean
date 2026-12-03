import TernlogSboxes.Basic

/-!
# Bitsliced semantics

`vpternlogd` on a `w`-bit register, written as an OR of the minterms selected
by `imm` (the "atoms" of D.1). Every lane computes `gate imm` on that lane's
bits, so a program run on registers computes the S-box in every lane
independently. With the inputs `0xaaaa, 0xcccc, 0xf0f0, 0xff00` the outputs are
the 16-bit truth tables of the S-box output bits, which is how the paper's
search represents values.
-/

namespace Ternlog

/-- The atom `m_p` of (a, b, c): `a` or `~a` by bit 2 of `p`, likewise `b`, `c`. -/
def atom {w : Nat} (p : Nat) (a b c : BitVec w) : BitVec w :=
  (if p.testBit 2 then a else ~~~a) &&& (if p.testBit 1 then b else ~~~b) &&&
  (if p.testBit 0 then c else ~~~c)

/-- `vpternlogd` on `w`-bit registers: the union of the atoms selected by `imm`. -/
def ternBV {w : Nat} (imm : Fin 256) (a b c : BitVec w) : BitVec w :=
  (List.range 8).foldr (fun p acc => (if imm.val.testBit p then atom p a b c else 0) ||| acc) 0

private theorem gate_expand : ∀ (imm : Fin 256) (a b c : Bool),
    gate imm a b c =
      ((List.range 8).foldr (fun p acc =>
        ((imm.val.testBit p) && (if p.testBit 2 then a else !a) && (if p.testBit 1 then b else !b) &&
          (if p.testBit 0 then c else !c)) || acc) false) := by
  decide +kernel

/-- Lane `i` of `ternBV` is `gate` on lane `i` of the operands. -/
theorem getLsbD_ternBV {w : Nat} (imm : Fin 256) (a b c : BitVec w) (i : Nat) (hi : i < w) :
    (ternBV imm a b c).getLsbD i = gate imm (a.getLsbD i) (b.getLsbD i) (c.getLsbD i) := by
  rw [gate_expand, ternBV]
  induction (List.range 8) with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldr_cons, BitVec.getLsbD_or, ih]
    congr 1
    by_cases hp : imm.val.testBit p <;>
      simp [hp, atom, hi] <;>
      split <;> split <;> split <;> simp

private theorem getD_map_lane {w : Nat} (acc : List (BitVec w)) (n i : Nat) :
    (acc.map (·.getLsbD i)).getD n false = (acc.getD n 0).getLsbD i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases acc[n]? <;> simp

/-- Running the gates on registers and then reading lane `i` is the same as
running them on the bits of lane `i`. -/
theorem evalNodes_lane {w : Nat} (gs : List Gate) (acc : List (BitVec w)) (i : Nat) (hi : i < w) :
    (evalNodes ternBV 0 gs acc).map (·.getLsbD i) = evalNodes gate false gs (acc.map (·.getLsbD i)) := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalNodes]
    rw [ih, List.map_append, List.map_cons, List.map_nil, getLsbD_ternBV _ _ _ _ _ hi,
      getD_map_lane, getD_map_lane, getD_map_lane]

/-- The register value of every node of `p`, for input registers `x0..x3`. -/
def nodesBV {w : Nat} (p : Prog) (x0 x1 x2 x3 : BitVec w) : List (BitVec w) :=
  evalNodes ternBV 0 p.gates [x0, x1, x2, x3]

/-- Output `j` of `p` on registers. -/
def outBV {w : Nat} (p : Prog) (x0 x1 x2 x3 : BitVec w) (j : Nat) : BitVec w :=
  (nodesBV p x0 x1 x2 x3).getD (p.outs.getD j 0) 0

/-- **Bitslicing.** If `p` computes `S`, then for registers of any width, lane `i`
of output `j` is bit `j` of `S` applied to the 4-bit value in lane `i` of the
inputs. -/
theorem outBV_lane {w : Nat} (p : Prog) (S : Sbox) (h : Computes p S)
    (x0 x1 x2 x3 : BitVec w) (i : Nat) (hi : i < w) (j : Fin 4) :
    (outBV p x0 x1 x2 x3 j).getLsbD i =
      (S.getD ((if x0.getLsbD i then 1 else 0) + (if x1.getLsbD i then 2 else 0) +
        (if x2.getLsbD i then 4 else 0) + (if x3.getLsbD i then 8 else 0)) 0).testBit j := by
  generalize hx : (if x0.getLsbD i then 1 else 0) + (if x1.getLsbD i then 2 else 0) +
    (if x2.getLsbD i then 4 else 0) + (if x3.getLsbD i then 8 else 0) = x
  have hx16 : x < 16 := by
    subst hx; split <;> split <;> split <;> split <;> decide
  have hin : [x0, x1, x2, x3].map (·.getLsbD i) = inputs x := by
    subst hx
    simp only [List.map_cons, List.map_nil]
    generalize x0.getLsbD i = b0, x1.getLsbD i = b1, x2.getLsbD i = b2, x3.getLsbD i = b3
    revert b0 b1 b2 b3; decide
  rw [← h ⟨x, hx16⟩ j, outBV, nodesBV, ← getD_map_lane, evalNodes_lane _ _ _ hi, hin]
  rfl

private theorem lane_value : ∀ t : Fin 16,
    (if (0xaaaa : BitVec 16).getLsbD t then 1 else 0) + (if (0xcccc : BitVec 16).getLsbD t then 2 else 0) +
      (if (0xf0f0 : BitVec 16).getLsbD t then 4 else 0) + (if (0xff00 : BitVec 16).getLsbD t then 8 else 0) =
      (t : Nat) := by
  decide

/-- **Truth tables (D.1).** With the inputs `x0 = 0xaaaa, x1 = 0xcccc, x2 = 0xf0f0,
x3 = 0xff00`, lane `t` holds input value `t`, so bit `t` of the 16-bit value of output
`j` is bit `j` of `S(t)`: the program computes the truth tables the search works on. -/
theorem truthTable (p : Prog) (S : Sbox) (h : Computes p S) (j : Fin 4) (t : Fin 16) :
    (outBV p (0xaaaa : BitVec 16) 0xcccc 0xf0f0 0xff00 j).getLsbD t = (S.getD t 0).testBit j := by
  rw [outBV_lane p S h _ _ _ _ t t.isLt j, lane_value]

end Ternlog
