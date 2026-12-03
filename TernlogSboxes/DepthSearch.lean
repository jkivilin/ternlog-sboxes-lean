import TernlogSboxes.ClassSearch
import TernlogSboxes.Depth

/-!
# Lowest objective at a given gate count

`dsearch` is `psearch` with a depth check: once the targets are present it may
still add values (they can only lower depths), and a leaf succeeds when the
objective bound holds for the final set of values. The check uses only the set,
so the prunings of `psearch` stay valid.

Depth lower bounds over a set `F` of values: `reach A F d` holds the inputs that
arrive by `d` and the values of `F` that are a function of three values of
`reach A F (d - 1)`. A program node of depth `d` whose value (or complement) is
in `F` lies in `reach A F d` up to complement (`node_reach`), because a gate's
value is a function of the operands its `imm` depends on. For outputs under
folding, a native gate is credited even when its operands are present only as
complements, which can only lower the bound.
-/

namespace Ternlog.Min
open Ternlog

/-! ## Level sets -/

/-- Input tables that have arrived by `d`. -/
def inputsAt (A : List Nat) (d : Nat) : List Tbl :=
  ((List.range 4).filter fun i => decide (A.getD i 0 ≤ d)).map fun i => W0.getD i 0

def reach (A : List Nat) (F : List Tbl) : Nat → List Tbl
  | 0 => inputsAt A 0
  | d + 1 =>
    let R := reach A F d
    R ++ inputsAt A (d + 1) ++ F.filter fun v => addableF v (R ++ [0, 0, 0])

/-- `v` or its complement is in `R`. -/
def pmem (R : List Tbl) (v : Tbl) : Bool := R.contains v || R.contains (~~~v)

def nativeOps (a b : Tbl) : List Tbl := [a &&& b, a ||| b, a ^^^ b, a &&& ~~~b, ~~~a &&& b]

/-- `y` is a native operation of two values of `R` (up to complement) or 0. -/
def nativeOK (R : List Tbl) (y : Tbl) : Bool :=
  let R' := R ++ R.map (~~~·) ++ [0]
  R'.any fun a => R'.any fun b => (nativeOps a b).contains y

/-- Output `j` (table `y`) can meet the objective bound `B` with the values `F`. -/
def outOK (m : RoundModel) (B : Nat) (F : List Tbl) (j : Nat) (y : Tbl) : Bool :=
  let t := m.T.getD j 0
  if B < t then false else
  let d := B - t
  if m.fold then
    (inputsAt m.A d).contains y ||
      (decide (1 ≤ d) && (pmem (reach m.A F (d - 1)) y || nativeOK (reach m.A F (d - 1)) y))
  else pmem (reach m.A F d) y

def depthOK (m : RoundModel) (B : Nat) (Y F : List Tbl) : Bool :=
  (List.range 4).all fun j => outOK m B F j (Y.getD j 0)

/-! ## Facts about level sets -/

theorem reach_mono (A : List Nat) (F : List Tbl) (d : Nat) : ∀ e, ∀ v ∈ reach A F d, v ∈ reach A F (d + e)
  | 0, v, hv => hv
  | e + 1, v, hv => by
    have := reach_mono A F d e v hv
    show v ∈ reach A F (d + e + 1)
    simp only [reach, List.mem_append]
    exact Or.inl (Or.inl this)

theorem reach_mono' (A : List Nat) (F : List Tbl) {d d' : Nat} (h : d ≤ d') (v : Tbl)
    (hv : v ∈ reach A F d) : v ∈ reach A F d' := by
  have := reach_mono A F d (d' - d) v hv
  rwa [show d + (d' - d) = d' by omega] at this

theorem pmem_iff (R : List Tbl) (v : Tbl) : pmem R v = true ↔ v ∈ R ∨ ~~~v ∈ R := by
  simp [pmem]

theorem pmem_mono {R R' : List Tbl} (hs : ∀ v ∈ R, v ∈ R') {v : Tbl} (h : pmem R v = true) :
    pmem R' v = true := by
  rw [pmem_iff] at h ⊢
  exact h.imp (hs v) (hs _)

theorem inputs_reach (A : List Nat) (F : List Tbl) (d : Nat) : ∀ v ∈ inputsAt A d, v ∈ reach A F d := by
  intro v hv
  cases d with
  | zero => exact hv
  | succ d => simp only [reach, List.mem_append]; exact Or.inl (Or.inr hv)

/-- A value of `F` (up to complement) computable from level `d` is at level `d + 1`. -/
theorem reach_step (A : List Nat) (F : List Tbl) (d : Nat) (v : Tbl) (hF : pmem F v = true)
    (ha : Avail (reach A F d) v) : pmem (reach A F (d + 1)) v = true := by
  have hW : 3 ≤ (reach A F d ++ [0, 0, 0]).length := by simp
  have hmono : ∀ u ∈ reach A F d, u ∈ reach A F d ++ [0, 0, 0] := fun u hu => by simp [hu]
  rw [pmem_iff] at hF ⊢
  rcases hF with hF | hF
  · left
    simp only [reach, List.mem_append, List.mem_filter]
    exact Or.inr ⟨hF, addableF_complete _ v hW (ha.mono hmono)⟩
  · right
    simp only [reach, List.mem_append, List.mem_filter]
    exact Or.inr ⟨hF, addableF_complete _ _ hW ((ha.compl).mono hmono)⟩

/-! ## Gates depend only on the operands `imm` depends on -/

private theorem gate_dep : ∀ (imm : Fin 256) (a b c : Bool),
    gate imm a b c = gate imm (dependsOn imm 4 && a) (dependsOn imm 2 && b) (dependsOn imm 1 && c) := by
  decide +kernel

/-- The value of a gate is a function of the operands it depends on (others read as 0). -/
theorem tern_funOf (imm : Fin 256) (a b c : Tbl) :
    FunOfL (ternBV imm a b c) [if dependsOn imm 4 then a else 0, if dependsOn imm 2 then b else 0,
      if dependsOn imm 1 then c else 0] := by
  intro x y hxy
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hxy
  rw [getLsbD_ternBV _ _ _ _ _ x.isLt, getLsbD_ternBV _ _ _ _ _ y.isLt, gate_dep,
    gate_dep imm (a.getLsbD y)]
  obtain ⟨h1, h2, h3⟩ := hxy
  congr 1
  · cases hd : dependsOn imm 4 <;> simp_all
  · cases hd : dependsOn imm 2 <;> simp_all
  · cases hd : dependsOn imm 1 <;> simp_all

/-! ## Program nodes are in the level sets -/

section
variable (A : List Nat) (gs : List Gate)

def valN (n : Nat) : Tbl := (evalNodes ternBV (0 : Tbl) gs W0).getD n 0
def depN (n : Nat) : Nat := (evalNodes depthOp 0 gs A).getD n 0

theorem valN_gate (i : Nat) (hi : i < gs.length) :
    valN gs (4 + i) = ternBV gs[i].imm (if gs[i].a < 4 + i then valN gs gs[i].a else 0)
      (if gs[i].b < 4 + i then valN gs gs[i].b else 0) (if gs[i].c < 4 + i then valN gs gs[i].c else 0) := by
  unfold valN
  have := getD_evalNodes_gate ternBV (0 : Tbl) gs W0 i hi
  simp only [show W0.length = 4 from rfl] at this
  rw [this]
  simp only [getD_take]

theorem depN_gate (hA : A.length = 4) (i : Nat) (hi : i < gs.length) :
    depN A gs (4 + i) = depthOp gs[i].imm (if gs[i].a < 4 + i then depN A gs gs[i].a else 0)
      (if gs[i].b < 4 + i then depN A gs gs[i].b else 0) (if gs[i].c < 4 + i then depN A gs gs[i].c else 0) := by
  unfold depN
  have := getD_evalNodes_gate depthOp 0 gs A i hi
  rw [hA] at this
  rw [this]
  simp only [getD_take]

theorem valN_input (n : Nat) (hn : n < 4) : valN gs n = W0.getD n 0 :=
  getD_evalNodes_lt ternBV 0 gs W0 n hn

theorem depN_input (hA : A.length = 4) (n : Nat) (hn : n < 4) : depN A gs n = A.getD n 0 :=
  getD_evalNodes_lt depthOp 0 gs A n (by omega)

theorem valN_out (n : Nat) (hn : 4 + gs.length ≤ n) : valN gs n = 0 := by
  unfold valN
  exact getD_of_length_le _ _ _ (by simp [length_evalNodes, W0]; omega)

end

/-- An operand read for a gate: in the level set below (up to complement), or 0. -/
private theorem operand_ok (A : List Nat) (F : List Tbl) (d : Nat) (v : Tbl)
    (h : pmem (reach A F d) v = true ∨ v = 0) :
    ∃ v', (v' ∈ reach A F d ∨ v' = 0) ∧ Agree v v' := by
  rcases h with h | h
  · rw [pmem_iff] at h
    rcases h with h | h
    · exact ⟨v, Or.inl h, Or.inl rfl⟩
    · exact ⟨~~~v, Or.inl h, Or.inr rfl⟩
  · exact ⟨v, Or.inr h, Or.inl rfl⟩

/-- **Every program node is at its depth.** If `F` contains every node value up to
complement, node `n` lies in `reach A F (depth n)` up to complement. -/
theorem node_reach (A : List Nat) (hA : A.length = 4) (gs : List Gate) (F : List Tbl)
    (hF : ∀ n, n < 4 + gs.length → pmem F (valN gs n) = true) :
    ∀ n, n < 4 + gs.length → pmem (reach A F (depN A gs n)) (valN gs n) = true := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hn4 : n < 4
    · rw [valN_input gs n hn4, depN_input A gs hA n hn4]
      have : W0.getD n 0 ∈ inputsAt A (A.getD n 0) := by
        simp only [inputsAt, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨n, ⟨hn4, Nat.le_refl _⟩, rfl⟩
      rw [pmem_iff]; exact Or.inl (inputs_reach A F _ _ this)
    · obtain ⟨i, rfl⟩ : ∃ i, n = 4 + i := ⟨n - 4, by omega⟩
      have hi : i < gs.length := by omega
      rw [depN_gate A gs hA i hi]
      generalize hg : gs[i] = g at *
      -- operands: each is at the level below or reads 0
      let opv := fun (k : Nat) => if k < 4 + i then valN gs k else 0
      let opd := fun (k : Nat) => if k < 4 + i then depN A gs k else 0
      have hopd : ∀ k, (k < 4 + i → pmem (reach A F (opd k)) (opv k) = true) ∧ (¬ k < 4 + i → opv k = 0) := by
        intro k
        refine ⟨fun hk => ?_, fun hk => by simp [opv, hk]⟩
        simp only [opd, opv, hk, ite_true]
        exact ih k hk (by omega)
      let D := depthOp g.imm (opd g.a) (opd g.b) (opd g.c)
      have hD : 1 ≤ D := by simp [D, depthOp]
      have lvl : ∀ (k : Nat) (bit : Nat), (dependsOn g.imm bit = true → opd k ≤ D - 1) →
          ∃ v', (v' ∈ reach A F (D - 1) ∨ v' = 0) ∧
            Agree (if dependsOn g.imm bit then opv k else 0) v' := by
        intro k bit hle
        apply operand_ok
        cases hdep : dependsOn g.imm bit
        · right; rfl
        · simp only [ite_true]
          by_cases hk : k < 4 + i
          · left
            have := (hopd k).1 hk
            rw [pmem_iff] at this ⊢
            exact this.imp (reach_mono' A F (hle hdep) _) (reach_mono' A F (hle hdep) _)
          · right; exact (hopd k).2 hk
      have hda : dependsOn g.imm 4 = true → opd g.a ≤ D - 1 := by
        intro h; simp only [D, depthOp, h, ite_true]; omega
      have hdb : dependsOn g.imm 2 = true → opd g.b ≤ D - 1 := by
        intro h; simp only [D, depthOp, h, ite_true]; omega
      have hdc : dependsOn g.imm 1 = true → opd g.c ≤ D - 1 := by
        intro h; simp only [D, depthOp, h, ite_true]; omega
      obtain ⟨a', ha', haa⟩ := lvl g.a 4 hda
      obtain ⟨b', hb', hbb⟩ := lvl g.b 2 hdb
      obtain ⟨c', hc', hcc⟩ := lvl g.c 1 hdc
      have hval : valN gs (4 + i) = ternBV g.imm (opv g.a) (opv g.b) (opv g.c) := by
        rw [valN_gate gs i hi, hg]
      have havail : Avail (reach A F (D - 1)) (valN gs (4 + i)) := by
        rw [hval]
        exact ⟨a', b', c', ha', hb', hc', (tern_funOf g.imm _ _ _).agree haa hbb hcc⟩
      have := reach_step A F (D - 1) _ (hF _ hn) havail
      rwa [show D - 1 + 1 = D by omega] at this

/-! ## The check is sound -/

/-- Native gates compute one of the native operations of the two operands they depend on. -/
private def nativeImmOK (imm : Fin 256) : Bool :=
  !([dependsOn imm 4, dependsOn imm 2, dependsOn imm 1].count true == 2 && !imm.val.testBit 0) ||
  -- for each pair of depended positions, the gate is one of the five operations
  (List.range 5).any fun k =>
    ((List.range 8).all fun r =>
      let a := r.testBit 2; let b := r.testBit 1; let c := r.testBit 0
      let x := if dependsOn imm 4 then a else b
      let y := if dependsOn imm 1 then c else b
      gate imm a b c == [x && y, x || y, x ^^ y, x && !y, !x && y].getD k false)

private theorem nativeImm_all : ∀ imm : Fin 256, nativeImmOK imm = true := by decide +kernel

theorem native_value (g : Gate) (hn : native g = true) (a b c : Tbl) :
    ternBV g.imm a b c ∈ nativeOps (if dependsOn g.imm 4 then a else b) (if dependsOn g.imm 1 then c else b) := by
  have h := nativeImm_all g.imm
  unfold nativeImmOK at h
  simp only [native] at hn
  rw [hn] at h
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, List.all_eq_true,
    beq_iff_eq] at h
  obtain ⟨k, hk, hall⟩ := h
  -- the gate equals operation k bitwise
  have key : ∀ (x : Fin 16), (ternBV g.imm a b c).getLsbD x =
      [ (if dependsOn g.imm 4 then a else b).getLsbD x && (if dependsOn g.imm 1 then c else b).getLsbD x,
        (if dependsOn g.imm 4 then a else b).getLsbD x || (if dependsOn g.imm 1 then c else b).getLsbD x,
        (if dependsOn g.imm 4 then a else b).getLsbD x ^^ (if dependsOn g.imm 1 then c else b).getLsbD x,
        (if dependsOn g.imm 4 then a else b).getLsbD x && !(if dependsOn g.imm 1 then c else b).getLsbD x,
        !(if dependsOn g.imm 4 then a else b).getLsbD x && (if dependsOn g.imm 1 then c else b).getLsbD x
      ].getD k false := by
    intro x
    rw [getLsbD_ternBV _ _ _ _ _ x.isLt]
    have hr := idx_bits (a.getLsbD x) (b.getLsbD x) (c.getLsbD x)
    have := hall (idx (a.getLsbD x) (b.getLsbD x) (c.getLsbD x)) (by omega)
    rw [hr.2.1, hr.2.2.1, hr.2.2.2] at this
    rw [this]
    cases dependsOn g.imm 4 <;> cases dependsOn g.imm 1 <;> rfl
  simp only [nativeOps, List.mem_cons, List.not_mem_nil, or_false]
  match k, hk with
  | 0, _ => left; apply BitVec.eq_of_getLsbD_eq; intro x hx
            rw [key ⟨x, hx⟩]; simp [BitVec.getLsbD_and]
  | 1, _ => right; left; apply BitVec.eq_of_getLsbD_eq; intro x hx
            rw [key ⟨x, hx⟩]; simp [BitVec.getLsbD_or]
  | 2, _ => right; right; left; apply BitVec.eq_of_getLsbD_eq; intro x hx
            rw [key ⟨x, hx⟩]; simp [BitVec.getLsbD_xor]
  | 3, _ => right; right; right; left; apply BitVec.eq_of_getLsbD_eq; intro x hx
            rw [key ⟨x, hx⟩]; simp [BitVec.getLsbD_and, getLsbD_not16 _ _ hx]
  | 4, _ => right; right; right; right; apply BitVec.eq_of_getLsbD_eq; intro x hx
            rw [key ⟨x, hx⟩]; simp [BitVec.getLsbD_and, getLsbD_not16 _ _ hx]

/-- Native gates depend on exactly two operands; with the positions chosen as in
`native_value`, both are depended on. -/
private theorem native_deps : ∀ imm : Fin 256,
    ([dependsOn imm 4, dependsOn imm 2, dependsOn imm 1].count true == 2 && !imm.val.testBit 0) = true →
      (if dependsOn imm 4 then dependsOn imm 4 else dependsOn imm 2) = true ∧
      (if dependsOn imm 1 then dependsOn imm 1 else dependsOn imm 2) = true := by
  decide +kernel

theorem depthOp_ge (imm : Fin 256) (da db dc : Nat) :
    (dependsOn imm 4 = true → da + 1 ≤ depthOp imm da db dc) ∧
    (dependsOn imm 2 = true → db + 1 ≤ depthOp imm da db dc) ∧
    (dependsOn imm 1 = true → dc + 1 ≤ depthOp imm da db dc) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp only [depthOp, h, ite_true] <;> omega

/-- The output table `j` is the value of output node `j`. -/
theorem out_value (S : Sbox) (hS : TargetsOK S) (p : Prog) (h : Computes p S) (j : Nat) (hj : j < 4) :
    (colTables S).getD j 0 = valN p.gates (p.outs.getD j 0) := by
  obtain ⟨hlen4, _, _, hbits⟩ := hS
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  have hb := hbits ⟨j, hj⟩ ⟨t, ht⟩
  have ho := truthTable p S h ⟨j, hj⟩ ⟨t, ht⟩
  exact hb.trans ho.symm

/-- **The check is sound.** If a program meets the bound, `depthOK` holds for any
set containing all its node values up to complement. -/
theorem depthOK_sound (m : RoundModel) (hA : m.A.length = 4) (B : Nat) (S : Sbox) (hS : TargetsOK S)
    (p : Prog) (hp : Computes p S) (hobj : objective m p ≤ B) (F : List Tbl)
    (hF : ∀ n, n < 4 + p.gates.length → pmem F (valN p.gates n) = true) :
    depthOK m B (colTables S) F = true := by
  unfold depthOK
  rw [List.all_eq_true]
  intro j hj
  have hj4 : j < 4 := List.mem_range.mp hj
  rw [out_value S hS p hp j hj4]
  generalize hn : p.outs.getD j 0 = n
  have hn' : p.outs[j]?.getD 0 = n := by simpa [List.getD_eq_getElem?_getD] using hn
  have hcost := outCost_le_objective m p j hj4
  have hcost' : depN m.A p.gates n + m.T.getD j 0 + penalty m p j ≤ B := by
    have : outCost m p j = depN m.A p.gates n + m.T.getD j 0 + penalty m p j := by
      simp [outCost, depN, depths, hn, hn', List.getD_eq_getElem?_getD]
    omega
  -- the output node is in range: its table is nonzero
  have hrange : n < 4 + p.gates.length := by
    apply Nat.lt_of_not_le
    intro hle
    have h0 := valN_out p.gates n hle
    have hne := hS.2.2.1 ⟨j, hj4⟩
    rw [out_value S hS p hp j hj4, hn, h0] at hne
    exact hne rfl
  have hnode := node_reach m.A hA p.gates F hF n hrange
  unfold outOK
  simp only
  rw [if_neg (by omega)]
  cases hfold : m.fold
  · -- no folding: the depth bound alone
    simp only [Bool.false_eq_true, ite_false]
    rw [pmem_iff] at hnode ⊢
    exact hnode.imp (reach_mono' m.A F (by omega) _) (reach_mono' m.A F (by omega) _)
  · simp only [ite_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hn4 : n < 4
    · -- an input
      left
      rw [valN_input p.gates n hn4]
      have hd := depN_input m.A p.gates hA n hn4
      have : penalty m p j = 0 := by
        unfold penalty
        simp only [hn]
        rw [show decide (4 ≤ n) = false by simp; omega]
        simp
      simp only [List.contains_iff_mem, inputsAt, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
      exact ⟨n, ⟨hn4, by omega⟩, rfl⟩
    · obtain ⟨i, rfl⟩ : ∃ i, n = 4 + i := ⟨n - 4, by omega⟩
      have hi : i < p.gates.length := by omega
      have hgi : p.gates.getD (4 + i - 4) default = p.gates[i] := by
        simp [List.getD_eq_getElem?_getD, hi]
      have hD1 : 1 ≤ depN m.A p.gates (4 + i) := by
        rw [depN_gate m.A p.gates hA i hi]; simp [depthOp]
      right
      refine ⟨by omega, ?_⟩
      cases hnat : native p.gates[i]
      · -- not native: one more for the output
        left
        have : penalty m p j = 1 := by simp [penalty, hn', hfold, hi, hnat]
        rw [pmem_iff] at hnode ⊢
        exact hnode.imp (reach_mono' m.A F (by omega) _) (reach_mono' m.A F (by omega) _)
      · -- native: the two operands are one level below
        right
        generalize hg : p.gates[i] = g at *
        let opv := fun (k : Nat) => if k < 4 + i then valN p.gates k else 0
        let opd := fun (k : Nat) => if k < 4 + i then depN m.A p.gates k else 0
        have hval : valN p.gates (4 + i) = ternBV g.imm (opv g.a) (opv g.b) (opv g.c) := by
          rw [valN_gate p.gates i hi, hg]
        have hdep : depN m.A p.gates (4 + i) = depthOp g.imm (opd g.a) (opd g.b) (opd g.c) := by
          rw [depN_gate m.A p.gates hA i hi, hg]
        have hpen : penalty m p j = 0 := by simp [penalty, hn', hfold, hi, hg, hnat]
        let R := reach m.A F (B - m.T.getD j 0 - 1)
        -- an operand the gate depends on is in R up to complement, or reads 0
        have hbound : depthOp g.imm (opd g.a) (opd g.b) (opd g.c) + m.T.getD j 0 ≤ B := by
          rw [← hdep]; omega
        have inR : ∀ (k : Nat), opd k + 1 ≤ depthOp g.imm (opd g.a) (opd g.b) (opd g.c) →
            opv k ∈ R ++ R.map (~~~·) ++ [0] := by
          intro k hle
          by_cases hk : k < 4 + i
          · have h1 := node_reach m.A hA p.gates F hF k (by omega)
            simp only [opv, hk, ite_true]
            have hok : opd k = depN m.A p.gates k := by simp [opd, hk]
            have hk' : depN m.A p.gates k ≤ B - m.T.getD j 0 - 1 := by omega
            rw [pmem_iff] at h1
            simp only [List.mem_append, List.mem_map, List.mem_singleton]
            rcases h1 with h1 | h1
            · exact Or.inl (Or.inl (reach_mono' m.A F hk' _ h1))
            · exact Or.inl (Or.inr ⟨_, reach_mono' m.A F hk' _ h1, not_not16 _⟩)
          · simp [opv, hk]
        have hnd := native_deps g.imm (by simpa [native] using hnat)
        have hge := depthOp_ge g.imm (opd g.a) (opd g.b) (opd g.c)
        have hx : (if dependsOn g.imm 4 then opv g.a else opv g.b) ∈ R ++ R.map (~~~·) ++ [0] := by
          cases h4 : dependsOn g.imm 4
          · simp only [h4, Bool.false_eq_true, ite_false] at hnd ⊢
            exact inR g.b (hge.2.1 hnd.1)
          · simp only [ite_true]
            exact inR g.a (hge.1 h4)
        have hy : (if dependsOn g.imm 1 then opv g.c else opv g.b) ∈ R ++ R.map (~~~·) ++ [0] := by
          cases h1 : dependsOn g.imm 1
          · simp only [h1, Bool.false_eq_true, ite_false] at hnd ⊢
            exact inR g.b (hge.2.1 hnd.2)
          · simp only [ite_true]
            exact inR g.c (hge.2.2 h1)
        have hnv := native_value g hnat (opv g.a) (opv g.b) (opv g.c)
        rw [← hval] at hnv
        simp only [nativeOK, List.any_eq_true, List.contains_iff_mem]
        exact ⟨_, hx, _, hy, hnv⟩

/-! ## The search -/

/-- `psearch` with a final check `ok` on the set of values; once the targets are
present, more values may still be added. -/
def dsearch (ok : List Tbl → Bool) (Y : List Tbl) : Nat → List Tbl → List (Nat × Tbl) → Bool
  | G, W, L =>
    let M := missing Y W
    if M.isEmpty && ok W then true else
    match G with
    | 0 => false
    | G + 1 =>
      if G + 1 < M.length then false else
      match M.find? (fun y => addableF y W) with
      | some y => dsearch ok Y G (y :: W) L
      | none =>
        if !M.isEmpty && G + 1 == M.length then false
        else (dedup (candsF L W)).any fun h =>
          !W.contains h && !W.contains (~~~h) && dsearch ok Y G (h :: W) ((W.length, h) :: L)

/-- **Completeness.** `P` lists the program's values; if `ok` holds for every set
containing them (up to complement) and the targets, the search finds one. -/
theorem dsearch_complete (ok : List Tbl → Bool) (Y : List Tbl) (hY : Y.Nodup) (P : List Tbl)
    (hok : ∀ W', (∀ v ∈ P, v ∈ W' ∨ ~~~v ∈ W') → (∀ y ∈ Y, y ∈ W') → ok W' = true) :
    ∀ (G : Nat) (W : List Tbl) (L : List (Nat × Tbl)) (vs : List Tbl), 3 ≤ W.length → vs.length ≤ G →
      Valid W vs → (∀ y ∈ Y, y ∈ W ∨ y ∈ vs) → OrderInv L W vs →
      (∀ v ∈ P, v ∈ W ∨ ~~~v ∈ W ∨ v ∈ vs) → dsearch ok Y G W L = true := by
  intro G
  induction G with
  | zero =>
    intro W L vs _ hlen _ hcov _ hP
    have : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    have hM : (missing Y W).isEmpty = true := by
      simp only [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, mem_missing]
      intro y ⟨hy, hn⟩; simpa [hn] using hcov y hy
    have hokW : ok W = true := hok W (fun v hv => by simpa using hP v hv)
      (fun y hy => by simpa using hcov y hy)
    unfold dsearch
    simp [hM, hokW]
  | succ G ih =>
    intro W L vs hW hlen hv hcov hI hP
    unfold dsearch
    simp only
    split
    · rfl
    rename_i hnotdone
    have hMnodup : (missing Y W).Nodup := List.Pairwise.filter _ hY
    have hMsub : ∀ y ∈ missing Y W, y ∈ vs := by
      intro y hy
      rw [mem_missing] at hy
      exact (hcov y hy.1).resolve_left hy.2
    have hMlen : (missing Y W).length ≤ vs.length := List.Nodup.length_le_of_subset hMnodup hMsub
    rw [ite_eq_right (by omega)]
    split
    · -- a missing target is computable now: take it out of vs
      rename_i y hfind
      have hyM := List.mem_of_find?_eq_some hfind
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (hMsub y hyM)
      subst hsplit
      apply ih (y :: W) L (pre ++ post) (by simp; omega) (by simp at hlen ⊢; omega)
        (Valid.mono _ _ _ (fun u hu => by simp at hu ⊢; rcases hu with h | h <;> simp [h])
          (Valid.remove pre W y post hv))
      · intro y' hy'
        rcases hcov y' hy' with h | h
        · left; simp [h]
        · simp only [List.mem_append, List.mem_cons] at h
          rcases h with h | rfl | h
          · right; simp [h]
          · left; simp
          · right; simp [h]
      · exact hI.cons y (fun u hu => by simp at hu ⊢; rcases hu with h | h <;> simp [h])
      · intro v hvP
        rcases hP v hvP with h | h | h
        · left; simp [h]
        · right; left; simp [h]
        · simp only [List.mem_append, List.mem_cons] at h
          rcases h with h | rfl | h
          · right; right; simp [h]
          · left; simp
          · right; right; simp [h]
    · rename_i hfind
      rw [List.find?_eq_none] at hfind
      have hnadd : ∀ y ∈ missing Y W, ¬ Avail W y := fun y hy ha =>
        hfind y hy (addableF_complete W y hW ha)
      obtain ⟨vs', hvs'⟩ : ∃ l, l = vs.filter fun v => !(W.contains v || W.contains (~~~v)) := ⟨_, rfl⟩
      have hvs'sub : ∀ v ∈ vs', v ∈ vs := fun v hv => (List.mem_filter.mp (hvs' ▸ hv)).1
      have hvs'new : ∀ v ∈ vs', v ∉ W ∧ ~~~v ∉ W := by
        intro v hv
        have := (List.mem_filter.mp (hvs' ▸ hv)).2
        simpa using this
      have hv' : Valid W vs' := hvs' ▸ Valid.filter_new W vs W (fun k hk => hk) hv
      have hinvs' : ∀ v ∈ vs, v ∉ W → ~~~v ∉ W → v ∈ vs' := by
        intro v hv hn1 hn2
        rw [hvs']
        exact List.mem_filter.mpr ⟨hv, by simp [hn1, hn2]⟩
      have hM' : ∀ y ∈ missing Y W, y ∈ vs' := by
        intro y hy
        have hyW := (mem_missing.mp hy).2
        exact hinvs' y (hMsub y hy) hyW (fun hm => hnadd y hy (Avail.of_compl_mem hm))
      -- something of vs' is still needed
      have hne : vs' ≠ [] := by
        intro h0
        apply hnotdone
        have hM : (missing Y W).isEmpty = true := by
          rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
          intro y hy; have := hM' y hy; rw [h0] at this; simp at this
        rw [hM, Bool.true_and]
        apply hok W
        · intro v hvP
          rcases hP v hvP with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · apply Classical.byContradiction; intro hc
            simp only [not_or] at hc
            have := hinvs' v h hc.1 hc.2; rw [h0] at this; simp at this
        · intro y hy
          apply Classical.byContradiction; intro hn
          have : y ∈ missing Y W := mem_missing.mpr ⟨hy, hn⟩
          simp [List.isEmpty_iff] at hM; rw [hM] at this; simp at this
      obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hne
      have hex : ∃ x ∈ vs', Avail W x := ⟨x, by simp [hxs], by rw [hxs] at hv'; exact hv'.1⟩
      obtain ⟨v, hvmem, hvA, hvmax⟩ := exists_max (fun x => (canon x).toNat) (Avail W) vs' hex
      have hvM : v ∉ missing Y W := fun hm => hnadd v hm hvA
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hvmem
      have hrest : ∀ u ∈ pre ++ post, u ∈ vs' := by
        intro u hu; rw [hsplit]; simp only [List.mem_append, List.mem_cons] at hu ⊢
        rcases hu with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      have hMrest : ∀ y ∈ missing Y W, y ∈ pre ++ post := by
        intro y hy
        have := hM' y hy
        rw [hsplit] at this
        simp only [List.mem_append, List.mem_cons] at this ⊢
        rcases this with h | rfl | h
        · exact Or.inl h
        · exact absurd hy hvM
        · exact Or.inr h
      have hlen' : (pre ++ post).length + 1 ≤ vs.length := by
        have h1 : vs'.length ≤ vs.length := hvs' ▸ List.length_filter_le _ _
        have h2 : vs'.length = (pre ++ post).length + 1 := by rw [hsplit]; simp; omega
        omega
      have hMlen' : (missing Y W).length ≤ (pre ++ post).length :=
        List.Nodup.length_le_of_subset hMnodup hMrest
      rw [ite_eq_right (by
        intro h
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
        omega)]
      have hcv := canon_agree v
      have hnew := hvs'new v hvmem
      have hcW : canon v ∉ W := by
        rcases hcv with h | h
        · rw [h]; exact hnew.1
        · rw [h]; exact hnew.2
      have hccW : ~~~canon v ∉ W := by
        rcases hcv with h | h
        · rw [h]; exact hnew.2
        · rw [h, not_not16]; exact hnew.1
      have hvalid : Valid (canon v :: W) (pre ++ post) := by
        rw [hsplit] at hv'
        apply Valid.cmono _ (W ++ [v])
        · intro u hu
          rw [List.mem_append, List.mem_singleton] at hu
          rcases hu with hu | rfl
          · exact Or.inl (List.mem_cons_of_mem _ hu)
          · rcases hcv with h | h
            · left; rw [h]; simp
            · right; rw [h]; simp
        · exact Valid.remove pre W v post hv'
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨canon v, canon_mem_cands L W vs hW hI v (hvs'sub v hvmem) hvA hcW, ⟨?_, ?_⟩, ?_⟩
      · simpa using hcW
      · simpa using hccW
      · apply ih (canon v :: W) ((W.length, canon v) :: L) (pre ++ post) (by simp; omega) (by omega) hvalid
        · intro y hy
          rcases hcov y hy with h | h
          · left; simp [h]
          · by_cases hyW : y ∈ W
            · left; simp [hyW]
            · right; exact hMrest y (mem_missing.mpr ⟨hy, hyW⟩)
        · intro e he
          simp only [List.mem_cons] at he
          rcases he with rfl | he
          · refine ⟨by simp, by simp, ?_⟩
            intro u hu hA
            have : (canon v :: W).drop ((canon v :: W).length - W.length) = W := by simp
            rw [this] at hA
            exact hvmax u (hrest u hu) hA
          · exact hI.cons (canon v) (fun u hu => hvs'sub u (hrest u hu)) e he
        · intro u huP
          rcases hP u huP with h | h | h
          · left; simp [h]
          · right; left; simp [h]
          · by_cases h1 : u ∈ W
            · left; simp [h1]
            · by_cases h2 : ~~~u ∈ W
              · right; left; simp [h2]
              · have hu' := hinvs' u h h1 h2
                rw [hsplit] at hu'
                simp only [List.mem_append, List.mem_cons] at hu'
                rcases hu' with h3 | rfl | h3
                · right; right; simp [h3]
                · rcases hcv with e | e
                  · left; rw [e]; simp
                  · right; left; rw [e]; simp
                · right; right; simp [h3]

/-- The program's node values. -/
def progVals (p : Prog) : List Tbl := evalNodes ternBV (0 : Tbl) p.gates W0

theorem mem_progVals (p : Prog) (n : Nat) (hn : n < 4 + p.gates.length) : valN p.gates n ∈ progVals p := by
  have hl : n < (progVals p).length := by simp [progVals, length_evalNodes, W0]; omega
  unfold valN
  have : (evalNodes ternBV (0 : Tbl) p.gates W0).getD n 0 = (progVals p)[n] := by
    show (progVals p).getD n 0 = (progVals p)[n]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; rfl
  rw [this]
  exact List.getElem_mem hl

/-- **Lowest objective.** If the search fails, every program computing `S` with
`G` gates or fewer has objective above `B`. -/
theorem min_objective (m : RoundModel) (hA : m.A.length = 4) (B : Nat) (S : Sbox) (hS : TargetsOK S)
    (G : Nat) (hs : dsearch (depthOK m B (colTables S)) (colTables S) G W0r [] = false)
    (p : Prog) (hp : Computes p S) (hle : p.gates.length ≤ G) : B < objective m p := by
  apply Nat.lt_of_not_le
  intro hobj
  have hperm : ∀ v ∈ W0, v ∈ W0r := by
    intro v hv
    simp only [W0, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [W0r]
  let vs := (progVals p).drop W0.length
  have hsplit : W0 ++ vs = progVals p := by
    have := List.take_append_drop W0.length (progVals p)
    rwa [progVals, take_evalNodes] at this
  have hlen : vs.length = p.gates.length := by simp [vs, progVals, length_evalNodes, W0]
  have hv : Valid W0 vs := valid_evalNodes p.gates W0
  have hmem : ∀ v ∈ progVals p, v ∈ W0 ∨ v ∈ vs := by
    intro v hv; rw [← hsplit] at hv; exact List.mem_append.mp hv
  have hcov : ∀ y ∈ colTables S, y ∈ W0 ∨ y ∈ vs := by
    intro y hy
    obtain ⟨j, hj, hyj⟩ : ∃ j, ∃ hj : j < (colTables S).length, (colTables S)[j] = y :=
      List.mem_iff_getElem.mp hy
    have hj4 : j < 4 := by rw [hS.1] at hj; exact hj
    have hy' : y = (colTables S).getD j 0 := by
      rw [← hyj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    rw [hy', out_value S hS p hp j hj4]
    apply hmem
    apply mem_progVals
    apply Nat.lt_of_not_le
    intro hge
    have hne := hS.2.2.1 ⟨j, hj4⟩
    rw [out_value S hS p hp j hj4, valN_out _ _ hge] at hne
    exact hne rfl
  have := dsearch_complete (depthOK m B (colTables S)) (colTables S) hS.2.1 (progVals p)
    (fun W' hW' _ => depthOK_sound m hA B S hS p hp hobj W' (by
      intro n hn
      rw [pmem_iff]
      exact hW' _ (mem_progVals p n hn)))
    G W0r [] vs (by simp [W0r]) (by omega) (Valid.mono _ _ _ hperm hv)
    (fun y hy => (hcov y hy).imp_left (hperm y)) (by simp [OrderInv])
    (fun v hvP => by
      rcases hmem v hvP with h | h
      · exact Or.inl (hperm v h)
      · exact Or.inr (Or.inr h))
  rw [hs] at this
  exact Bool.false_ne_true this

/-! ## Splitting a search at the root -/

/-- At a node where targets are missing and none is computable, the search tries
every candidate. -/
theorem dsearch_branch (ok : List Tbl → Bool) (Y : List Tbl) (G : Nat) (W : List Tbl) (L : List (Nat × Tbl))
    (hne : (missing Y W).isEmpty = false) (hfind : (missing Y W).find? (fun y => addableF y W) = none)
    (hG : (missing Y W).length < G + 1) :
    dsearch ok Y (G + 1) W L = (dedup (candsF L W)).any fun h =>
      !W.contains h && !W.contains (~~~h) && dsearch ok Y G (h :: W) ((W.length, h) :: L) := by
  conv => lhs; unfold dsearch
  simp only [hne, Bool.false_and, Bool.false_eq_true, ite_false, hfind, Bool.not_false, Bool.true_and]
  rw [ite_eq_right (by omega), ite_eq_right (by simp; omega)]

/-- A list has no element satisfying `f` if none of its chunks of `k` has. -/
theorem any_of_chunks {α : Type} (f : α → Bool) (k : Nat) :
    ∀ (n : Nat) (l : List α), (∀ i, i < n → ((l.drop (i * k)).take k).any f = false) →
      (l.drop (n * k)).any f = false → l.any f = false
  | 0, l, _, hrest => by simpa using hrest
  | n + 1, l, hch, hrest => by
    rw [← List.take_append_drop k l, List.any_append, Bool.or_eq_false_iff]
    refine ⟨by simpa using hch 0 (by omega), ?_⟩
    apply any_of_chunks f k n (l.drop k)
    · intro i hi
      have := hch (i + 1) (by omega)
      rwa [List.drop_drop, show k + i * k = (i + 1) * k by rw [Nat.succ_mul]; omega]
    · rwa [List.drop_drop, show k + n * k = (n + 1) * k by rw [Nat.succ_mul]; omega]

/-- The lowest objective at `n` gates is `L`: a program with `n` gates attains it,
and no program with `n` gates or fewer does better. -/
def LowestAt (m : RoundModel) (S : Sbox) (n L : Nat) : Prop :=
  (∃ p : Prog, Computes p S ∧ p.gates.length = n ∧ objective m p = L) ∧
    ∀ p : Prog, Computes p S → p.gates.length ≤ n → L ≤ objective m p

end Ternlog.Min
