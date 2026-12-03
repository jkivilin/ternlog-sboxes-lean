import TernlogSboxes.ClassReduce
import TernlogSboxes.Classes

/-!
# Class minimums: definitions shared by the per-class certificates

`certAll C G qs` says that `csearch` fails from every start set in `qs`. It is
evaluated by `native_decide` in the generated modules; everything else is
checked by the kernel.
-/

namespace Ternlog.Min

def certAll (C : Sbox) (G : Nat) (qs : List (Nat × Nat × Nat × Nat)) : Bool :=
  qs.all fun q => !csearch (compsOf C) G (startW q) []

/-- The cheapest member of the class of `C` needs exactly `m` gates, and `C`
itself attains it. -/
def ClassMinimum (C : Sbox) (m : Nat) : Prop :=
  (∃ p : Prog, Computes p C ∧ p.gates.length = m) ∧
    ∀ S', InClass C S' → ∀ p : Prog, Computes p S' → m ≤ p.gates.length

theorem class_minimum (C : Sbox) (hC : IsPerm C) (p : Prog) (hp : Computes p C) (G : Nat)
    (hlen : p.gates.length = G + 1) (hcert : certAll C G quads = true) : ClassMinimum C (G + 1) :=
  ⟨⟨p, hp, hlen⟩, fun S' hS' q hq => class_min C hC G (by
    intro x hx
    have := List.all_eq_true.mp hcert x hx
    simpa using this) S' hS' q hq⟩

theorem class_minimum_zero (C : Sbox) (p : Prog) (hp : Computes p C) (hlen : p.gates.length = 0) :
    ClassMinimum C 0 :=
  ⟨⟨p, hp, hlen⟩, fun _ _ _ _ => Nat.zero_le _⟩

/-- A list passes if all its chunks of `k` do. -/
theorem all_of_chunks {α : Type} (P : α → Bool) (k : Nat) :
    ∀ (n : Nat) (l : List α), (∀ i, i < n → ((l.drop (i * k)).take k).all P = true) →
      (l.drop (n * k)).all P = true → l.all P = true
  | 0, l, _, hrest => by simpa using hrest
  | n + 1, l, hch, hrest => by
    rw [← List.take_append_drop k l, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa using hch 0 (by omega), ?_⟩
    apply all_of_chunks P k n (l.drop k)
    · intro i hi
      have := hch (i + 1) (by omega)
      rwa [List.drop_drop, show k + i * k = (i + 1) * k by rw [Nat.succ_mul]; omega]
    · rwa [List.drop_drop, show k + n * k = (n + 1) * k by rw [Nat.succ_mul]; omega]

end Ternlog.Min
