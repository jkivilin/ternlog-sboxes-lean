import TernlogSboxes.Lemmas

/-!
# Round depth (section 3.3, appendix D.1)

Input `i` has depth `A[i]`, and a gate is one deeper than the deepest operand
it depends on, where dependence is read off `imm` (D.1). The objective is
`max_j (depth(y_j) + T[j] + P[j])`, with `P[j] = 1` when folding is on and
`y_j` is a gate that is not native.

The main lemma, `depth_of_sensitive`, says: if the value of a node changes
when input `j` is flipped, the node's depth is at least `A[j]`, and at least
`A[j] + 1` if the node is a gate. This holds for any program, of any size.
-/

namespace Ternlog

/-- `imm` depends on the operand whose index bit is `bit` (4 for `a`, 2 for `b`,
1 for `c`): flipping that bit changes `imm` for some index. -/
def dependsOn (imm : Fin 256) (bit : Nat) : Bool :=
  (List.range 8).any fun p => imm.val.testBit p != imm.val.testBit (p ^^^ bit)

/-- One more than the deepest operand the gate depends on. -/
def depthOp (imm : Fin 256) (da db dc : Nat) : Nat :=
  1 + max (if dependsOn imm 4 then da else 0)
    (max (if dependsOn imm 2 then db else 0) (if dependsOn imm 1 then dc else 0))

/-- Depth of every node, given input depths `A`. -/
def depths (A : List Nat) (p : Prog) : List Nat := evalNodes depthOp 0 p.gates A

/-- A native gate (D.1): depends on exactly two operands and gives 0 when both are 0
(and, or, xor, andnot). -/
def native (g : Gate) : Bool :=
  ([dependsOn g.imm 4, dependsOn g.imm 2, dependsOn g.imm 1].count true == 2) &&
    !g.imm.val.testBit 0

/-- Round context of section 3.3: input arrival times `A`, remaining path `T`
after each output, and whether a following XOR can be folded. -/
structure RoundModel where
  A : List Nat
  T : List Nat
  fold : Bool

/-- Encryption: `A = (3,0,3,1)`, `T = (2,1,2,0)`, no folding. -/
def enc : RoundModel := ⟨[3, 0, 3, 1], [2, 1, 2, 0], false⟩

/-- Decryption: `A = (0,0,0,1)`, `T = (1,0,0,0)`, folding. -/
def dec : RoundModel := ⟨[0, 0, 0, 1], [1, 0, 0, 0], true⟩

/-- `P[j]`: one if folding is on and output `j` is a gate that is not native. -/
def penalty (m : RoundModel) (p : Prog) (j : Nat) : Nat :=
  let n := p.outs.getD j 0
  if m.fold && 4 ≤ n && !native (p.gates.getD (n - 4) default) then 1 else 0

/-- `depth(y_j) + T[j] + P[j]`. -/
def outCost (m : RoundModel) (p : Prog) (j : Nat) : Nat :=
  (depths m.A p).getD (p.outs.getD j 0) 0 + m.T.getD j 0 + penalty m p j

/-- The objective of section 3.3. -/
def objective (m : RoundModel) (p : Prog) : Nat :=
  max (max (outCost m p 0) (outCost m p 1)) (max (outCost m p 2) (outCost m p 3))

theorem outCost_le_objective (m : RoundModel) (p : Prog) (j : Nat) (hj : j < 4) :
    outCost m p j ≤ objective m p := by
  unfold objective
  match j, hj with
  | 0, _ => omega
  | 1, _ => omega
  | 2, _ => omega
  | 3, _ => omega

/-! ## Sensitivity implies depth -/

/-- If a gate's output changes, one of the operands it depends on changed. -/
theorem gate_sensitive : ∀ (imm : Fin 256) (a b c a' b' c' : Bool),
    gate imm a b c ≠ gate imm a' b' c' →
      (dependsOn imm 4 = true ∧ a ≠ a') ∨ (dependsOn imm 2 = true ∧ b ≠ b') ∨
        (dependsOn imm 1 = true ∧ c ≠ c') := by
  decide +kernel

/-- The induction behind `depth_of_sensitive`, for any starting node lists. -/
theorem sensitive_depth_step (a : Nat) (gs : List Gate) (v v' : List Bool) (d : List Nat)
    (hl : v.length = d.length) (hl' : v'.length = d.length) (h4 : 4 ≤ d.length)
    (hinv : ∀ n, v.getD n false ≠ v'.getD n false → a + (if 4 ≤ n then 1 else 0) ≤ d.getD n 0) :
    ∀ n, (evalNodes gate false gs v).getD n false ≠ (evalNodes gate false gs v').getD n false →
      a + (if 4 ≤ n then 1 else 0) ≤ (evalNodes depthOp 0 gs d).getD n 0 := by
  induction gs generalizing v v' d with
  | nil => exact hinv
  | cons g gs ih =>
    simp only [evalNodes]
    apply ih
    · simp [hl]
    · simp [hl']
    · simp; omega
    · intro n hn
      rw [getD_snoc, getD_snoc] at hn
      rw [getD_snoc]
      rw [hl, hl'] at hn
      by_cases hlt : n < d.length
      · rw [ite_eq_left hlt] at hn ⊢; rw [ite_eq_left hlt] at hn; exact hinv n hn
      · rw [ite_eq_right hlt] at hn ⊢; rw [ite_eq_right hlt] at hn
        by_cases heq : n = d.length
        · rw [ite_eq_left heq] at hn ⊢; rw [ite_eq_left heq] at hn
          have h4n : 4 ≤ n := by omega
          simp only [h4n, ite_true]
          have weak : ∀ m, v.getD m false ≠ v'.getD m false → a ≤ d.getD m 0 := by
            intro m hm; have := hinv m hm; split at this <;> omega
          unfold depthOp
          rcases gate_sensitive _ _ _ _ _ _ _ hn with ⟨hd, hne⟩ | ⟨hd, hne⟩ | ⟨hd, hne⟩
          · have := weak _ hne; simp only [hd, ite_true]; omega
          · have := weak _ hne; simp only [hd, ite_true]; omega
          · have := weak _ hne; simp only [hd, ite_true]; omega
        · simp [heq] at hn

/-- Inputs `x` and `x ⊕ 2^j` differ only at node `j`. -/
theorem inputs_flip : ∀ (x : Fin 16) (j : Fin 4) (n : Fin 4),
    (inputs x).getD n false ≠ (inputs (x ^^^ (1 <<< (j : Nat)))).getD n false → n = j := by
  decide

/-- **Sensitivity implies depth.** If node `n` of `p` has different values on
inputs `x` and `x ⊕ 2^j`, its depth is at least `A[j]`, plus one if it is a gate. -/
theorem depth_of_sensitive (A : List Nat) (hA : A.length = 4) (p : Prog) (x : Fin 16) (j : Fin 4)
    (n : Nat) (h : (nodes p x).getD n false ≠ (nodes p (x ^^^ (1 <<< (j : Nat)))).getD n false) :
    A.getD j 0 + (if 4 ≤ n then 1 else 0) ≤ (depths A p).getD n 0 := by
  apply sensitive_depth_step (A.getD j 0) p.gates (inputs x) (inputs (x ^^^ (1 <<< (j : Nat)))) A
    (by simp [inputs, hA]) (by simp [inputs, hA]) (by omega) _ n h
  intro m hm
  by_cases hm4 : m < 4
  · have := inputs_flip x j ⟨m, hm4⟩ hm
    subst this
    have : ¬ 4 ≤ m := by omega
    simp [this]
  · exfalso; apply hm
    rw [getD_of_length_le _ _ _ (by simp [inputs]; omega),
      getD_of_length_le _ _ _ (by simp [inputs]; omega)]

end Ternlog
