import TernlogSboxes.MinSerpentA
import TernlogSboxes.MinSerpentB

/-!
# Exact gate minimum 7 for twelve Serpent S-boxes

The A.1 program has 7 gates, and `*_ge_seven` rules out 6 or fewer.
-/

namespace Ternlog.Serpent

/-- `S` needs exactly `n` gates: some program has `n`, none has fewer. -/
def MinGates (S : Sbox) (n : Nat) : Prop :=
  (∃ p : Prog, Computes p S ∧ p.gates.length = n) ∧ ∀ p : Prog, Computes p S → n ≤ p.gates.length

theorem S0_min_seven : MinGates S0 7 :=
  ⟨⟨A1.S0, A1.S0_correct, by decide⟩, S0_ge_seven⟩

theorem S1_min_seven : MinGates S1 7 :=
  ⟨⟨A1.S1, A1.S1_correct, by decide⟩, S1_ge_seven⟩

theorem S2_min_seven : MinGates S2 7 :=
  ⟨⟨A1.S2, A1.S2_correct, by decide⟩, S2_ge_seven⟩

theorem S4_min_seven : MinGates S4 7 :=
  ⟨⟨A1.S4, A1.S4_correct, by decide⟩, S4_ge_seven⟩

theorem S5_min_seven : MinGates S5 7 :=
  ⟨⟨A1.S5, A1.S5_correct, by decide⟩, S5_ge_seven⟩

theorem S6_min_seven : MinGates S6 7 :=
  ⟨⟨A1.S6, A1.S6_correct, by decide⟩, S6_ge_seven⟩

theorem S0i_min_seven : MinGates S0i 7 :=
  ⟨⟨A1.S0i, A1.S0i_correct, by decide⟩, S0i_ge_seven⟩

theorem S1i_min_seven : MinGates S1i 7 :=
  ⟨⟨A1.S1i, A1.S1i_correct, by decide⟩, S1i_ge_seven⟩

theorem S2i_min_seven : MinGates S2i 7 :=
  ⟨⟨A1.S2i, A1.S2i_correct, by decide⟩, S2i_ge_seven⟩

theorem S4i_min_seven : MinGates S4i 7 :=
  ⟨⟨A1.S4i, A1.S4i_correct, by decide⟩, S4i_ge_seven⟩

theorem S5i_min_seven : MinGates S5i 7 :=
  ⟨⟨A1.S5i, A1.S5i_correct, by decide⟩, S5i_ge_seven⟩

theorem S6i_min_seven : MinGates S6i 7 :=
  ⟨⟨A1.S6i, A1.S6i_correct, by decide⟩, S6i_ge_seven⟩

end Ternlog.Serpent
