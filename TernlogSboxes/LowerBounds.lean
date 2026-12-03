import TernlogSboxes.Depth

/-!
# Lower bounds on the round-depth objective (section 3.3)

Both bounds hold for **every** program, with any number of gates.

* Encryption: if output 0 depends on `x0` (arrival 3) and is not an input,
  its depth is at least 4, and `T[0] = 2`, so the objective is at least 6.
* Decryption: output 0 depends on `x3` (arrival 1), so it is a gate of depth at
  least 2, and `T[0] = 1`. Objective 3 would force depth exactly 2 and a native
  gate. Its two operands then have depth at most 1, so each is either `x3`
  itself or independent of `x3`; hence `y0 = F(u, v)` with each of `u, v`
  either `x3` or a function of `x0, x1, x2`. `NoTwoInputForm` rules this out,
  and it is checked per S-box.
-/

namespace Ternlog

/-- Bit `b` of `S(x)`. -/
def sbit (S : Sbox) (b x : Nat) : Bool := (S.getD x 0).testBit b

private theorem out_eq (p : Prog) (S : Sbox) (h : Computes p S) (x : Fin 16) :
    (nodes p x).getD (p.outs.getD 0 0) false = sbit S 0 x := h x 0

private theorem out_not_input (p : Prog) (S : Sbox) (h : Computes p S)
    (hnotin : ∀ m : Fin 4, ∃ x : Fin 16, sbit S 0 x ≠ (inputs x).getD m false) :
    4 ≤ p.outs.getD 0 0 := by
  apply Nat.le_of_not_lt
  intro hlt
  obtain ⟨y, hy⟩ := hnotin ⟨_, hlt⟩
  apply hy
  rw [← out_eq p S h y, nodes_input p y _ hlt]

/-! ## Encryption -/

/-- **Encryption bound.** Any program computing `S`, where output 0 depends on
`x0` and is not an input, has objective at least 6. -/
theorem enc_objective_ge_six (p : Prog) (S : Sbox) (h : Computes p S)
    (hsens : ∃ x x' : Fin 16, (x' : Nat) = x ^^^ (1 <<< 0) ∧ sbit S 0 x ≠ sbit S 0 x')
    (hnotin : ∀ m : Fin 4, ∃ x : Fin 16, sbit S 0 x ≠ (inputs x).getD m false) :
    6 ≤ objective enc p := by
  obtain ⟨x, x', hx', hne⟩ := hsens
  have hdiff : (nodes p x).getD (p.outs.getD 0 0) false ≠
      (nodes p (x ^^^ (1 <<< ((0 : Fin 4) : Nat)))).getD (p.outs.getD 0 0) false := by
    have e : (x : Nat) ^^^ (1 <<< ((0 : Fin 4) : Nat)) = (x' : Nat) := hx'.symm
    rw [e, out_eq p S h x, out_eq p S h x']; exact hne
  have hd := depth_of_sensitive enc.A rfl p x 0 _ hdiff
  have h4 := out_not_input p S h hnotin
  rw [ite_eq_left h4] at hd
  have hc := outCost_le_objective enc p 0 (by decide)
  simp only [outCost, penalty, enc] at hc hd ⊢
  simp at hd hc
  omega

/-! ## Decryption -/

/-- The two-input function with table `F`: bit `2u + v` of `F`. -/
def F2 (F : Fin 16) (u v : Bool) : Bool := F.val.testBit ((if u then 2 else 0) + (if v then 1 else 0))

/-- An operand is either `x3` (`r = true`) or a value `b` not depending on `x3`. -/
def role (r x3 b : Bool) : Bool := if r then x3 else b

/-- `Y` is not `F(u, v)` with each of `u, v` either `x3` or a function of
`x0, x1, x2`: for every `F` and choice of roles there is a row `r < 8` where no
values of the other operands fit both `Y(r)` and `Y(r + 8)`. -/
def NoTwoInputForm (Y : Nat → Bool) : Prop :=
  ∀ F : Fin 16, ∀ ru rv : Bool, ∃ r : Fin 8, ∀ bu bv : Bool,
    ¬ (Y r = F2 F (role ru false bu) (role rv false bv) ∧
       Y (r + 8) = F2 F (role ru true bu) (role rv true bv))

instance (Y : Nat → Bool) : Decidable (NoTwoInputForm Y) := by
  unfold NoTwoInputForm; infer_instance

private theorem bit3_low : ∀ r : Fin 8, (r : Nat).testBit 3 = false ∧ ((r : Nat) + 8).testBit 3 = true := by
  decide

private theorem role_of (u : Nat → Bool)
    (hu : (∀ x, x < 16 → u x = x.testBit 3) ∨ (∀ r, r < 8 → u r = u (r + 8))) :
    ∃ ru : Bool, ∀ r : Fin 8, u r = role ru false (u r) ∧ u (r + 8) = role ru true (u r) := by
  rcases hu with hu | hu
  · refine ⟨true, fun r => ?_⟩
    have := bit3_low r
    simp only [role, ite_true]
    rw [hu r (by omega), hu (r + 8) (by omega)]
    exact ⟨this.1, this.2⟩
  · exact ⟨false, fun r => ⟨rfl, (hu r r.isLt).symm⟩⟩

private theorem F2_congr {F : Fin 16} {a a' b b' : Bool} (ha : a = a') (hb : b = b') :
    F2 F a b = F2 F a' b' := by subst ha; subst hb; rfl

theorem no_two_input (Y : Nat → Bool) (hY : NoTwoInputForm Y) (F : Fin 16) (u v : Nat → Bool)
    (hu : (∀ x, x < 16 → u x = x.testBit 3) ∨ (∀ r, r < 8 → u r = u (r + 8)))
    (hv : (∀ x, x < 16 → v x = x.testBit 3) ∨ (∀ r, r < 8 → v r = v (r + 8)))
    (h : ∀ x, x < 16 → Y x = F2 F (u x) (v x)) : False := by
  obtain ⟨ru, hru⟩ := role_of u hu
  obtain ⟨rv, hrv⟩ := role_of v hv
  obtain ⟨r, hr⟩ := hY F ru rv
  apply hr (u r) (v r)
  constructor
  · rw [h r (by omega)]; exact F2_congr (hru r).1 (hrv r).1
  · rw [h (r + 8) (by omega)]; exact F2_congr (hru r).2 (hrv r).2

/-- The gate with the operand in slot `z` replaced by `false`, as a function of
the other two operands in order. -/
def placed (imm : Fin 256) (z : Fin 3) (u v : Bool) : Bool :=
  match z with
  | 0 => gate imm false u v
  | 1 => gate imm u false v
  | 2 => gate imm u v false

/-- Truth table of `placed imm z`. -/
def mkF (imm : Fin 256) (z : Fin 3) : Fin 16 :=
  ⟨((if placed imm z false false then 1 else 0) + (if placed imm z false true then 2 else 0) +
    (if placed imm z true false then 4 else 0) + (if placed imm z true true then 8 else 0)) % 16,
   Nat.mod_lt _ (by decide)⟩

theorem F2_mkF : ∀ (imm : Fin 256) (z : Fin 3) (u v : Bool), F2 (mkF imm z) u v = placed imm z u v := by
  decide +kernel

theorem gate_indep_a : ∀ (imm : Fin 256) (a b c : Bool),
    dependsOn imm 4 = false → gate imm a b c = placed imm 0 b c := by decide +kernel
theorem gate_indep_b : ∀ (imm : Fin 256) (a b c : Bool),
    dependsOn imm 2 = false → gate imm a b c = placed imm 1 a c := by decide +kernel
theorem gate_indep_c : ∀ (imm : Fin 256) (a b c : Bool),
    dependsOn imm 1 = false → gate imm a b c = placed imm 2 a b := by decide +kernel

private theorem flip3 : ∀ r : Fin 8, (r : Nat) ^^^ (1 <<< ((3 : Fin 4) : Nat)) = r + 8 := by decide

private theorem depth_eq_two (imm : Fin 256) (da db dc : Nat) (h : depthOp imm da db dc ≤ 2) :
    (dependsOn imm 4 = true → da ≤ 1) ∧ (dependsOn imm 2 = true → db ≤ 1) ∧
      (dependsOn imm 1 = true → dc ≤ 1) := by
  unfold depthOp at h
  refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_⟩ <;> simp only [hd, ite_true] at h <;> omega

/-- **Decryption bound.** Any program computing `S`, where output 0 depends on
`x3`, is not an input, and has no two-input form over `x3` and `x0, x1, x2`,
has objective at least 4. -/
theorem dec_objective_ge_four (p : Prog) (S : Sbox) (h : Computes p S)
    (hsens : ∃ x x' : Fin 16, (x' : Nat) = x ^^^ (1 <<< 3) ∧ sbit S 0 x ≠ sbit S 0 x')
    (hnotin : ∀ m : Fin 4, ∃ x : Fin 16, sbit S 0 x ≠ (inputs x).getD m false)
    (hform : NoTwoInputForm (sbit S 0)) :
    4 ≤ objective dec p := by
  apply Nat.le_of_not_lt
  intro hlt
  have hc := outCost_le_objective dec p 0 (by decide)
  unfold outCost penalty at hc
  rw [show dec.T.getD 0 0 = 1 from rfl, show dec.fold = true from rfl] at hc
  have hdepths : depths dec.A p = evalNodes depthOp 0 p.gates dec.A := rfl
  rw [hdepths] at hc
  generalize hn0 : p.outs.getD 0 0 = n0 at *
  have h4 : 4 ≤ n0 := hn0 ▸ out_not_input p S h hnotin
  -- output 0 depends on x3, so it is in range and has depth at least 2
  obtain ⟨x, x', hx', hne⟩ := hsens
  have hdiff : (nodes p x).getD n0 false ≠
      (nodes p (x ^^^ (1 <<< ((3 : Fin 4) : Nat)))).getD n0 false := by
    have e : (x : Nat) ^^^ (1 <<< ((3 : Fin 4) : Nat)) = (x' : Nat) := hx'.symm
    rw [e, ← hn0, out_eq p S h x, out_eq p S h x']; exact hne
  have hd := depth_of_sensitive dec.A rfl p x 3 _ hdiff
  rw [ite_eq_left h4, hdepths, show dec.A.getD ((3 : Fin 4) : Nat) 0 = 1 from rfl] at hd
  have hrange : n0 < 4 + p.gates.length := by
    apply Nat.lt_of_not_le; intro hge
    apply hdiff
    rw [getD_of_length_le _ _ _ (by rw [length_nodes]; exact hge),
      getD_of_length_le _ _ _ (by rw [length_nodes]; exact hge)]
  obtain ⟨i, rfl⟩ : ∃ i, n0 = 4 + i := ⟨n0 - 4, by omega⟩
  have hi : i < p.gates.length := by omega
  -- objective 3 forces depth 2 and a native gate
  simp only at hc
  rw [show 4 + i - 4 = i by omega, List.getD_eq_getElem?_getD (l := p.gates),
    List.getElem?_eq_getElem hi, Option.getD_some] at hc
  have hnat : native p.gates[i] = true := by
    cases hn : native p.gates[i]
    · rw [hn] at hc
      have one : (if (true && decide (4 ≤ 4 + i) && !false) = true then 1 else 0) = 1 := by simp
      rw [one] at hc; omega
    · rfl
  have hdep2 : (evalNodes depthOp 0 p.gates dec.A).getD (4 + i) 0 ≤ 2 := by omega
  -- the depth of the gate, from its operands
  have hgd := getD_evalNodes_gate depthOp 0 p.gates dec.A i hi
  rw [show dec.A.length = 4 from rfl] at hgd
  rw [hgd] at hdep2
  have hops := depth_eq_two _ _ _ _ hdep2
  -- each operand the gate depends on is x3 or independent of x3
  have operand : ∀ m : Nat,
      ((evalNodes depthOp 0 p.gates dec.A).take (4 + i)).getD m 0 ≤ 1 →
      let u := fun y : Nat => ((nodes p y).take (4 + i)).getD m false
      (∀ y, y < 16 → u y = y.testBit 3) ∨ (∀ r, r < 8 → u r = u (r + 8)) := by
    intro m hm u
    by_cases hins : ∀ r, r < 8 → u r = u (r + 8)
    · exact Or.inr hins
    · left
      have ⟨r, hr8, hr⟩ : ∃ r, r < 8 ∧ u r ≠ u (r + 8) := by
        apply Classical.byContradiction; intro hc'
        apply hins; intro r hr
        exact Classical.byContradiction fun hne => hc' ⟨r, hr, hne⟩
      simp only [u, getD_take] at hr
      have hmlt : m < 4 + i := by
        apply Nat.lt_of_not_le; intro hge; apply hr
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [ite_eq_left hmlt, ite_eq_left hmlt] at hr
      rw [getD_take, ite_eq_left hmlt] at hm
      have hsd := depth_of_sensitive dec.A rfl p ⟨r, by omega⟩ 3 m (by
        rw [show (r : Nat) ^^^ (1 <<< ((3 : Fin 4) : Nat)) = r + 8 from flip3 ⟨r, hr8⟩]; exact hr)
      rw [hdepths, show dec.A.getD ((3 : Fin 4) : Nat) 0 = 1 from rfl] at hsd
      have hm4 : m < 4 := by
        apply Nat.lt_of_not_le; intro hge
        rw [ite_eq_left hge] at hsd; omega
      have hdiff' := hr
      rw [nodes_input p _ _ hm4, nodes_input p _ _ hm4] at hdiff'
      have hm3 := inputs_flip ⟨r, by omega⟩ 3 ⟨m, hm4⟩ (by
        rw [show (r : Nat) ^^^ (1 <<< ((3 : Fin 4) : Nat)) = r + 8 from flip3 ⟨r, hr8⟩]; exact hdiff')
      have : m = 3 := congrArg Fin.val hm3
      subst this
      intro y hy
      simp only [u, getD_take, ite_eq_left hmlt, nodes_input p y 3 (by decide), inputs]
      rfl
  -- the value of output 0
  have hval : ∀ y, y < 16 → sbit S 0 y =
      let pre := (nodes p y).take (4 + i)
      gate p.gates[i].imm (pre.getD p.gates[i].a false) (pre.getD p.gates[i].b false)
        (pre.getD p.gates[i].c false) := by
    intro y hy
    rw [← nodes_gate p y i hi, ← hn0]
    exact (out_eq p S h ⟨y, hy⟩).symm
  -- native: exactly two operands matter
  simp only [native, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hnat
  obtain ⟨hcount, -⟩ := hnat
  generalize hA : dependsOn p.gates[i].imm 4 = da at hcount hops
  generalize hB : dependsOn p.gates[i].imm 2 = db at hcount hops
  generalize hC : dependsOn p.gates[i].imm 1 = dc at hcount hops
  cases da <;> cases db <;> cases dc <;> simp at hcount
  · -- a is irrelevant
    exact no_two_input _ hform (mkF p.gates[i].imm 0) _ _ (operand _ (hops.2.1 rfl))
      (operand _ (hops.2.2 rfl)) fun y hy => by
        rw [hval y hy, gate_indep_a _ _ _ _ hA, F2_mkF]
  · -- b is irrelevant
    exact no_two_input _ hform (mkF p.gates[i].imm 1) _ _ (operand _ (hops.1 rfl))
      (operand _ (hops.2.2 rfl)) fun y hy => by
        rw [hval y hy, gate_indep_b _ _ _ _ hB, F2_mkF]
  · -- c is irrelevant
    exact no_two_input _ hform (mkF p.gates[i].imm 2) _ _ (operand _ (hops.1 rfl))
      (operand _ (hops.2.1 rfl)) fun y hy => by
        rw [hval y hy, gate_indep_c _ _ _ _ hC, F2_mkF]

end Ternlog
