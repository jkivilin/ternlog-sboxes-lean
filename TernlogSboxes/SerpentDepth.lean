import TernlogSboxes.Serpent
import TernlogSboxes.LowerBounds

/-!
# Round depth of the Serpent programs (section 3.3)

* The objective of every program in appendix A, against the table of section 3.3
  ("first solution" = A.3, "lowest at min gates" = A.1, "chosen objective" = A.2).
* Every output bit of every Serpent S-box depends on all four inputs.
* For **any** program: objective ≥ 6 for an encryption S-box and ≥ 4 for an
  inverse S-box. With A.2 this makes 4 the exact optimum for decryption, and
  A.1 reaches it for SI3 at the minimum gate count.
-/

namespace Ternlog.Serpent

/-- Every output bit of `S` depends on every input bit. -/
def AllDepend (S : Sbox) : Prop :=
  ∀ b : Fin 4, ∀ j : Fin 4, ∃ x x' : Fin 16, (x' : Nat) = x ^^^ (1 <<< (j : Nat)) ∧ sbit S b x ≠ sbit S b x'

instance (S : Sbox) : Decidable (AllDepend S) := by unfold AllDepend; infer_instance

theorem S0_allDepend : AllDepend S0 := by decide
theorem S1_allDepend : AllDepend S1 := by decide
theorem S2_allDepend : AllDepend S2 := by decide
theorem S3_allDepend : AllDepend S3 := by decide
theorem S4_allDepend : AllDepend S4 := by decide
theorem S5_allDepend : AllDepend S5 := by decide
theorem S6_allDepend : AllDepend S6 := by decide
theorem S7_allDepend : AllDepend S7 := by decide
theorem S0i_allDepend : AllDepend S0i := by decide
theorem S1i_allDepend : AllDepend S1i := by decide
theorem S2i_allDepend : AllDepend S2i := by decide
theorem S3i_allDepend : AllDepend S3i := by decide
theorem S4i_allDepend : AllDepend S4i := by decide
theorem S5i_allDepend : AllDepend S5i := by decide
theorem S6i_allDepend : AllDepend S6i := by decide
theorem S7i_allDepend : AllDepend S7i := by decide

/-! ## Objectives of the appendix A programs -/

theorem S0_objectives : objective enc A3.S0 = 9 ∧ objective enc A1.S0 = 8 ∧ objective enc A2.S0 = 7 := by decide
theorem S1_objectives : objective enc A3.S1 = 9 ∧ objective enc A1.S1 = 7 ∧ objective enc A2.S1 = 7 := by decide
theorem S2_objectives : objective enc A3.S2 = 9 ∧ objective enc A1.S2 = 7 ∧ objective enc A2.S2 = 7 := by decide
theorem S3_objectives : objective enc A3.S3 = 8 ∧ objective enc A1.S3 = 7 ∧ objective enc A2.S3 = 7 := by decide
theorem S4_objectives : objective enc A3.S4 = 11 ∧ objective enc A1.S4 = 8 ∧ objective enc A2.S4 = 7 := by decide
theorem S5_objectives : objective enc A3.S5 = 10 ∧ objective enc A1.S5 = 8 ∧ objective enc A2.S5 = 7 := by decide
theorem S6_objectives : objective enc A3.S6 = 10 ∧ objective enc A1.S6 = 8 ∧ objective enc A2.S6 = 7 := by decide
theorem S7_objectives : objective enc A3.S7 = 9 ∧ objective enc A1.S7 = 8 ∧ objective enc A2.S7 = 7 := by decide
theorem S0i_objectives : objective dec A3.S0i = 6 ∧ objective dec A1.S0i = 5 ∧ objective dec A2.S0i = 4 := by decide
theorem S1i_objectives : objective dec A3.S1i = 6 ∧ objective dec A1.S1i = 6 ∧ objective dec A2.S1i = 4 := by decide
theorem S2i_objectives : objective dec A3.S2i = 8 ∧ objective dec A1.S2i = 5 ∧ objective dec A2.S2i = 4 := by decide
theorem S3i_objectives : objective dec A3.S3i = 8 ∧ objective dec A1.S3i = 4 ∧ objective dec A2.S3i = 4 := by decide
theorem S4i_objectives : objective dec A3.S4i = 7 ∧ objective dec A1.S4i = 7 ∧ objective dec A2.S4i = 4 := by decide
theorem S5i_objectives : objective dec A3.S5i = 8 ∧ objective dec A1.S5i = 6 ∧ objective dec A2.S5i = 4 := by decide
theorem S6i_objectives : objective dec A3.S6i = 8 ∧ objective dec A1.S6i = 5 ∧ objective dec A2.S6i = 4 := by decide
theorem S7i_objectives : objective dec A3.S7i = 6 ∧ objective dec A1.S7i = 5 ∧ objective dec A2.S7i = 4 := by decide

/-! ## Lower bounds for every program -/

/-- Every program computing S0 has encryption objective at least 6. -/
theorem S0_enc_ge_six (p : Prog) (h : Computes p S0) : 6 ≤ objective enc p :=
  enc_objective_ge_six p S0 h (by decide) (by decide)

/-- Every program computing S1 has encryption objective at least 6. -/
theorem S1_enc_ge_six (p : Prog) (h : Computes p S1) : 6 ≤ objective enc p :=
  enc_objective_ge_six p S1 h (by decide) (by decide)

/-- Every program computing S2 has encryption objective at least 6. -/
theorem S2_enc_ge_six (p : Prog) (h : Computes p S2) : 6 ≤ objective enc p :=
  enc_objective_ge_six p S2 h (by decide) (by decide)

/-- Every program computing S3 has encryption objective at least 6. -/
theorem S3_enc_ge_six (p : Prog) (h : Computes p S3) : 6 ≤ objective enc p :=
  enc_objective_ge_six p S3 h (by decide) (by decide)

/-- Every program computing S4 has encryption objective at least 6. -/
theorem S4_enc_ge_six (p : Prog) (h : Computes p S4) : 6 ≤ objective enc p :=
  enc_objective_ge_six p S4 h (by decide) (by decide)

/-- Every program computing S5 has encryption objective at least 6. -/
theorem S5_enc_ge_six (p : Prog) (h : Computes p S5) : 6 ≤ objective enc p :=
  enc_objective_ge_six p S5 h (by decide) (by decide)

/-- Every program computing S6 has encryption objective at least 6. -/
theorem S6_enc_ge_six (p : Prog) (h : Computes p S6) : 6 ≤ objective enc p :=
  enc_objective_ge_six p S6 h (by decide) (by decide)

/-- Every program computing S7 has encryption objective at least 6. -/
theorem S7_enc_ge_six (p : Prog) (h : Computes p S7) : 6 ≤ objective enc p :=
  enc_objective_ge_six p S7 h (by decide) (by decide)

/-- Every program computing S0i has decryption objective at least 4. -/
theorem S0i_dec_ge_four (p : Prog) (h : Computes p S0i) : 4 ≤ objective dec p :=
  dec_objective_ge_four p S0i h (by decide) (by decide) (by decide)

/-- Every program computing S1i has decryption objective at least 4. -/
theorem S1i_dec_ge_four (p : Prog) (h : Computes p S1i) : 4 ≤ objective dec p :=
  dec_objective_ge_four p S1i h (by decide) (by decide) (by decide)

/-- Every program computing S2i has decryption objective at least 4. -/
theorem S2i_dec_ge_four (p : Prog) (h : Computes p S2i) : 4 ≤ objective dec p :=
  dec_objective_ge_four p S2i h (by decide) (by decide) (by decide)

/-- Every program computing S3i has decryption objective at least 4. -/
theorem S3i_dec_ge_four (p : Prog) (h : Computes p S3i) : 4 ≤ objective dec p :=
  dec_objective_ge_four p S3i h (by decide) (by decide) (by decide)

/-- Every program computing S4i has decryption objective at least 4. -/
theorem S4i_dec_ge_four (p : Prog) (h : Computes p S4i) : 4 ≤ objective dec p :=
  dec_objective_ge_four p S4i h (by decide) (by decide) (by decide)

/-- Every program computing S5i has decryption objective at least 4. -/
theorem S5i_dec_ge_four (p : Prog) (h : Computes p S5i) : 4 ≤ objective dec p :=
  dec_objective_ge_four p S5i h (by decide) (by decide) (by decide)

/-- Every program computing S6i has decryption objective at least 4. -/
theorem S6i_dec_ge_four (p : Prog) (h : Computes p S6i) : 4 ≤ objective dec p :=
  dec_objective_ge_four p S6i h (by decide) (by decide) (by decide)

/-- Every program computing S7i has decryption objective at least 4. -/
theorem S7i_dec_ge_four (p : Prog) (h : Computes p S7i) : 4 ≤ objective dec p :=
  dec_objective_ge_four p S7i h (by decide) (by decide) (by decide)

/-! ## Decryption depth 4 is optimal -/

/-- The minimum decryption objective over all programs is exactly 4 for every
inverse S-box, attained by the appendix A.2 program. -/
theorem dec_optimum :
    (objective dec A2.S0i = 4 ∧ ∀ p, Computes p S0i → 4 ≤ objective dec p) ∧
    (objective dec A2.S1i = 4 ∧ ∀ p, Computes p S1i → 4 ≤ objective dec p) ∧
    (objective dec A2.S2i = 4 ∧ ∀ p, Computes p S2i → 4 ≤ objective dec p) ∧
    (objective dec A2.S3i = 4 ∧ ∀ p, Computes p S3i → 4 ≤ objective dec p) ∧
    (objective dec A2.S4i = 4 ∧ ∀ p, Computes p S4i → 4 ≤ objective dec p) ∧
    (objective dec A2.S5i = 4 ∧ ∀ p, Computes p S5i → 4 ≤ objective dec p) ∧
    (objective dec A2.S6i = 4 ∧ ∀ p, Computes p S6i → 4 ≤ objective dec p) ∧
    (objective dec A2.S7i = 4 ∧ ∀ p, Computes p S7i → 4 ≤ objective dec p) :=
  ⟨⟨by decide, S0i_dec_ge_four⟩,
   ⟨by decide, S1i_dec_ge_four⟩,
   ⟨by decide, S2i_dec_ge_four⟩,
   ⟨by decide, S3i_dec_ge_four⟩,
   ⟨by decide, S4i_dec_ge_four⟩,
   ⟨by decide, S5i_dec_ge_four⟩,
   ⟨by decide, S6i_dec_ge_four⟩,
   ⟨by decide, S7i_dec_ge_four⟩⟩

/-- SI3 reaches the decryption optimum 4 with its minimum gate count (A.1, 8 gates). -/
theorem S3i_optimal_at_min_gates : A1.S3i.gates.length = 8 ∧ objective dec A1.S3i = 4 := by decide

/-! ## Gate counts (section 3.1 and the "chosen gates" column of section 3.3) -/

/-- A.1 and A.3 programs use the minimum counts of section 3.1: 8 for S3, S7, SI3, SI7, else 7. -/
theorem min_gate_counts :
    [A1.S0, A1.S1, A1.S2, A1.S3, A1.S4, A1.S5, A1.S6, A1.S7, A1.S0i, A1.S1i, A1.S2i, A1.S3i, A1.S4i, A1.S5i, A1.S6i, A1.S7i].map (·.gates.length) = [7, 7, 7, 8, 7, 7, 7, 8, 7, 7, 7, 8, 7, 7, 7, 8] ∧
    [A3.S0, A3.S1, A3.S2, A3.S3, A3.S4, A3.S5, A3.S6, A3.S7, A3.S0i, A3.S1i, A3.S2i, A3.S3i, A3.S4i, A3.S5i, A3.S6i, A3.S7i].map (·.gates.length) = [7, 7, 7, 8, 7, 7, 7, 8, 7, 7, 7, 8, 7, 7, 7, 8] := by decide

/-- A.2 programs use the "chosen gates" of the section 3.3 table. -/
theorem chosen_gate_counts :
    [A2.S0, A2.S1, A2.S2, A2.S3, A2.S4, A2.S5, A2.S6, A2.S7, A2.S0i, A2.S1i, A2.S2i, A2.S3i, A2.S4i, A2.S5i, A2.S6i, A2.S7i].map (·.gates.length) = [8, 7, 7, 8, 8, 8, 8, 9, 8, 8, 8, 8, 8, 8, 9, 9] := by decide

end Ternlog.Serpent
