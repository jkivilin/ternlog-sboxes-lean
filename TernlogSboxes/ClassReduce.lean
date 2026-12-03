import TernlogSboxes.ClassSearch

/-!
# From a class member to the class search

A member of the class of `C` is `g ∘ C ∘ f` with affine permutations `f`, `g`
of the 4-bit values (affine: `f (x ⊕ y ⊕ z) = f x ⊕ f y ⊕ f z`). A program
for it, with its rows renamed by `f⁻¹`:

* starts from the tables of `t ↦ bit i of f⁻¹ t`, which are linear tables up to
  complement, four distinct nonzero ones;
* reaches the output tables `t ↦ bit j of g (C t)`, which are component tables
  `u·C` up to complement and tell all rows apart.

So if `csearch` fails from every set of four linear tables, no member has a
program with `G` gates or fewer (`class_min`).
-/

namespace Ternlog.Min

/-! ## Tables from Boolean functions -/

def tbl (h : Nat → Bool) : Tbl := (BitVec.ofBoolListLE ((List.range 16).map h)).setWidth 16

theorem getLsbD_tbl (h : Nat → Bool) (t : Nat) (ht : t < 16) : (tbl h).getLsbD t = h t := by
  unfold tbl
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
  simp [ht, List.getD_eq_getElem?_getD]

theorem tbl_ext (T : Tbl) (h : Nat → Bool) (hh : ∀ t, t < 16 → T.getLsbD t = h t) : T = tbl h := by
  apply BitVec.eq_of_getLsbD_eq; intro t ht; rw [getLsbD_tbl _ _ ht, hh t ht]

/-- Rows renamed: row `t` of the result is row `π t` of `T`. -/
def rowMap (π : Nat → Nat) (T : Tbl) : Tbl := tbl fun t => T.getLsbD (π t)

theorem rowMap_zero (π : Nat → Nat) : rowMap π 0 = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro t ht; simp [rowMap, getLsbD_tbl _ _ ht]

theorem Avail.row_map {π : Nat → Nat} (hπ : ∀ t, t < 16 → π t < 16) {W : List Tbl} {h : Tbl}
    (ha : Avail W h) : Avail (W.map (rowMap π)) (rowMap π h) := by
  obtain ⟨a, b, c, ha, hb, hc, hf⟩ := ha
  have mem : ∀ z : Tbl, (z ∈ W ∨ z = 0) → (rowMap π z ∈ W.map (rowMap π) ∨ rowMap π z = 0) := by
    intro z hz
    rcases hz with hz | rfl
    · exact Or.inl (List.mem_map_of_mem hz)
    · exact Or.inr (rowMap_zero π)
  refine ⟨_, _, _, mem a ha, mem b hb, mem c hc, ?_⟩
  intro x y hxy
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hxy
  simp only [rowMap, getLsbD_tbl _ _ x.isLt, getLsbD_tbl _ _ y.isLt] at hxy ⊢
  apply hf ⟨π x, hπ x x.isLt⟩ ⟨π y, hπ y y.isLt⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact hxy

theorem Valid.row_map {π : Nat → Nat} (hπ : ∀ t, t < 16 → π t < 16) :
    ∀ (vs W : List Tbl), Valid W vs → Valid (W.map (rowMap π)) (vs.map (rowMap π))
  | [], _, _ => trivial
  | v :: vs, W, ⟨ha, hv⟩ => by
    refine ⟨ha.row_map hπ, ?_⟩
    have := Valid.row_map hπ vs (W ++ [v]) hv
    simpa using this

/-- Replacing every value by its canonical form keeps a sequence valid. -/
theorem Valid.map_canon : ∀ (vs W : List Tbl), Valid W vs → Valid W (vs.map canon)
  | [], _, _ => trivial
  | v :: vs, W, ⟨ha, hv⟩ => by
    refine ⟨?_, ?_⟩
    · rcases canon_agree v with h | h
      · rw [h]; exact ha
      · rw [h]; exact ha.compl
    · apply Valid.cmono _ (W ++ [v])
      · intro u hu
        rw [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · left; simp [hu]
        · rcases canon_agree u with h | h
          · left; rw [h]; simp
          · right; rw [h]; simp
      · exact Valid.map_canon vs (W ++ [v]) hv

/-! ## Affine Boolean functions are linear tables up to complement -/

/-- Parity of `l & t`. -/
def linB (l t : Nat) : Bool :=
  let x := l &&& t
  (x.testBit 0 ^^ x.testBit 1) ^^ (x.testBit 2 ^^ x.testBit 3)

def AffB (h : Nat → Bool) : Prop :=
  ∀ x y z, x < 16 → y < 16 → z < 16 → h (x ^^^ y ^^^ z) = (h x ^^ h y ^^ h z)

def lOfB (a b c d e : Bool) : Nat :=
  (if b != a then 1 else 0) + (if c != a then 2 else 0) + (if d != a then 4 else 0) +
    (if e != a then 8 else 0)

/-- The linear part of `h`. -/
def lOf (h : Nat → Bool) : Nat := lOfB (h 0) (h 1) (h 2) (h 4) (h 8)

private theorem split_bits : ∀ t : Fin 16,
    t.val = (t.val &&& 1) ^^^ (t.val &&& 2) ^^^ (t.val &&& 12) ∧
    t.val &&& 12 = (t.val &&& 4) ^^^ (t.val &&& 8) ^^^ 0 ∧
    (t.val &&& 1 = if t.val.testBit 0 then 1 else 0) ∧ (t.val &&& 2 = if t.val.testBit 1 then 2 else 0) ∧
    (t.val &&& 4 = if t.val.testBit 2 then 4 else 0) ∧ (t.val &&& 8 = if t.val.testBit 3 then 8 else 0) ∧
    t.val &&& 1 < 16 ∧ t.val &&& 2 < 16 ∧ t.val &&& 4 < 16 ∧ t.val &&& 8 < 16 ∧ t.val &&& 12 < 16 := by
  decide

private theorem lin_formula : ∀ (a b c d e : Bool) (t : Fin 16),
    ((((if t.val.testBit 0 then b else a) ^^ (if t.val.testBit 1 then c else a)) ^^
      (((if t.val.testBit 2 then d else a) ^^ (if t.val.testBit 3 then e else a)) ^^ a)) =
      (a ^^ linB (lOfB a b c d e) t.val)) := by
  decide

theorem AffB.formula {h : Nat → Bool} (hh : AffB h) (t : Nat) (ht : t < 16) :
    h t = (h 0 ^^ linB (lOf h) t) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, b1, b2, b4, b8, b12⟩ := split_bits ⟨t, ht⟩
  simp only at e1 e2 e3 e4 e5 e6 b1 b2 b4 b8 b12
  have k1 : h t = (h (t &&& 1) ^^ h (t &&& 2) ^^ h (t &&& 12)) := by
    conv => lhs; rw [e1]
    exact hh _ _ _ b1 b2 b12
  have k2 : h (t &&& 12) = (h (t &&& 4) ^^ h (t &&& 8) ^^ h 0) := by
    rw [e2]; exact hh _ _ _ b4 b8 (by decide)
  have := lin_formula (h 0) (h 1) (h 2) (h 4) (h 8) ⟨t, ht⟩
  simp only at this
  rw [k1, k2, e3, e4, e5, e6]
  rw [lOf, ← this]
  cases t.testBit 0 <;> cases t.testBit 1 <;> cases t.testBit 2 <;> cases t.testBit 3 <;>
    simp <;> cases h 0 <;> cases h 1 <;> cases h 2 <;> cases h 4 <;> cases h 8 <;> decide

/-- The canonical linear table of `l`. -/
def linT (l : Nat) : Tbl := canon (tbl (linB l))

theorem canon_tbl_aff {h : Nat → Bool} (hh : AffB h) : canon (tbl h) = linT (lOf h) := by
  unfold linT
  cases h0 : h 0
  · congr 1
    apply tbl_ext; intro t ht; rw [getLsbD_tbl _ _ ht, hh.formula t ht, h0]; simp
  · rw [← canon_compl]
    congr 1
    apply tbl_ext; intro t ht
    rw [getLsbD_not16 _ _ ht, getLsbD_tbl _ _ ht, hh.formula t ht, h0]; simp

/-! ## Affine permutations and class members -/

structure AffPerm where
  f : Nat → Nat
  inv : Nat → Nat
  f_lt : ∀ x, x < 16 → f x < 16
  inv_lt : ∀ x, x < 16 → inv x < 16
  left : ∀ x, x < 16 → inv (f x) = x
  right : ∀ x, x < 16 → f (inv x) = x
  aff : ∀ x y z, x < 16 → y < 16 → z < 16 → f (x ^^^ y ^^^ z) = f x ^^^ f y ^^^ f z

theorem xor_lt16 {x y : Nat} (hx : x < 16) (hy : y < 16) : x ^^^ y < 16 :=
  Nat.xor_lt_two_pow (n := 4) hx hy

theorem AffPerm.inv_aff (P : AffPerm) (x y z : Nat) (hx : x < 16) (hy : y < 16) (hz : z < 16) :
    P.inv (x ^^^ y ^^^ z) = P.inv x ^^^ P.inv y ^^^ P.inv z := by
  have h1 := P.inv_lt x hx; have h2 := P.inv_lt y hy; have h3 := P.inv_lt z hz
  have hs : P.inv x ^^^ P.inv y ^^^ P.inv z < 16 := xor_lt16 (xor_lt16 h1 h2) h3
  have : P.f (P.inv x ^^^ P.inv y ^^^ P.inv z) = x ^^^ y ^^^ z := by
    rw [P.aff _ _ _ h1 h2 h3, P.right x hx, P.right y hy, P.right z hz]
  rw [← this, P.left _ hs]

theorem AffPerm.bit_aff (P : AffPerm) (i : Nat) : AffB fun x => (P.f x).testBit i := by
  intro x y z hx hy hz
  simp only [P.aff x y z hx hy hz, Nat.testBit_xor]

theorem AffPerm.invbit_aff (P : AffPerm) (i : Nat) : AffB fun x => (P.inv x).testBit i := by
  intro x y z hx hy hz
  simp only [P.inv_aff x y z hx hy hz, Nat.testBit_xor]

/-- `S'` is in the affine class of `C`. -/
def InClass (C S' : Sbox) : Prop :=
  ∃ f g : AffPerm, ∀ x, x < 16 → S'.getD x 0 = g.f (C.getD (f.f x) 0)

/-- `C` permutes `0..15`. -/
def IsPerm (C : Sbox) : Prop :=
  (∀ x, x < 16 → C.getD x 0 < 16) ∧ ∀ x, x < 16 → ∀ y, y < 16 → C.getD x 0 = C.getD y 0 → x = y

instance (C : Sbox) : Decidable (IsPerm C) := by unfold IsPerm; infer_instance

/-! ## Search data for a class -/

/-- Canonical component tables `u·C` (u = 0 gives the zero table). -/
def compsOf (C : Sbox) : List Tbl :=
  (List.range 16).map fun u => canon (tbl fun t => linB u (C.getD t 0))

/-- Sets of four nonzero linear functionals, increasing. -/
def quads : List (Nat × Nat × Nat × Nat) :=
  (List.range 16).flatMap fun a => (List.range 16).flatMap fun b => (List.range 16).flatMap fun c =>
    (List.range 16).filterMap fun d =>
      if 0 < a ∧ a < b ∧ b < c ∧ c < d then some (a, b, c, d) else none

def startW (q : Nat × Nat × Nat × Nat) : List Tbl := [linT q.1, linT q.2.1, linT q.2.2.1, linT q.2.2.2]

theorem mem_quads (a b c d : Nat) (h : 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < 16) :
    (a, b, c, d) ∈ quads := by
  simp only [quads, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  exact ⟨a, by omega, b, by omega, c, by omega, d, by omega, by simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1]⟩

/-- Four distinct nonzero values lie in some quad. -/
theorem exists_quad (l0 l1 l2 l3 : Nat) (hb : l0 < 16 ∧ l1 < 16 ∧ l2 < 16 ∧ l3 < 16)
    (hz : 0 < l0 ∧ 0 < l1 ∧ 0 < l2 ∧ 0 < l3)
    (hd : l0 ≠ l1 ∧ l0 ≠ l2 ∧ l0 ≠ l3 ∧ l1 ≠ l2 ∧ l1 ≠ l3 ∧ l2 ≠ l3) :
    ∃ q ∈ quads, ∀ l, (l = l0 ∨ l = l1 ∨ l = l2 ∨ l = l3) →
      (l = q.1 ∨ l = q.2.1 ∨ l = q.2.2.1 ∨ l = q.2.2.2) := by
  -- sort with a comparison network
  let s0 := min (min l0 l1) (min l2 l3)
  let s3 := max (max l0 l1) (max l2 l3)
  let m1 := max (min l0 l1) (min l2 l3)
  let m2 := min (max l0 l1) (max l2 l3)
  let s1 := min m1 m2
  let s2 := max m1 m2
  refine ⟨(s0, s1, s2, s3), mem_quads _ _ _ _ (by omega), ?_⟩
  intro l hl
  simp only
  omega

/-! ## The reduction -/

theorem bits_eq_of_lt16 : ∀ a b : Fin 16, (∀ j, j < 4 → a.val.testBit j = b.val.testBit j) → a = b := by
  decide

theorem input_bits : ∀ r : Fin 16,
    (0xaaaa : Tbl).getLsbD r = r.val.testBit 0 ∧ (0xcccc : Tbl).getLsbD r = r.val.testBit 1 ∧
    (0xf0f0 : Tbl).getLsbD r = r.val.testBit 2 ∧ (0xff00 : Tbl).getLsbD r = r.val.testBit 3 := by
  decide

/-- Bit `i` of `f⁻¹` has a nonzero linear part, distinct for distinct `i`. -/
theorem lOf_invbit (P : AffPerm) (i j : Nat) (hi : i < 4) (_hj : j < 4) :
    0 < lOf (fun x => (P.inv x).testBit i) ∧
      (i ≠ j → lOf (fun x => (P.inv x).testBit i) ≠ lOf (fun x => (P.inv x).testBit j)) := by
  have h16 : ∀ k, k < 4 → 2 ^ k < 16 := by
    intro k hk
    match k, hk with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
  have f0 := P.f_lt 0 (by decide)
  have fi := P.f_lt (2 ^ i) (h16 i hi)
  have l0 := P.left 0 (by decide)
  have li := P.left (2 ^ i) (h16 i hi)
  have e0i := (P.invbit_aff i).formula _ f0
  have eii := (P.invbit_aff i).formula _ fi
  have e0j := (P.invbit_aff j).formula _ f0
  have eij := (P.invbit_aff j).formula _ fi
  simp only [l0, li] at e0i eii e0j eij
  rw [Nat.zero_testBit] at e0i e0j
  rw [Nat.testBit_two_pow_self] at eii
  have lin0 : ∀ t, linB 0 t = false := by intro t; simp [linB]
  constructor
  · apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, lin0] at e0i eii
    revert e0i eii
    cases (P.inv 0).testBit i <;> simp
  · intro hne heq
    have hji : (2 ^ i).testBit j = false := by rw [Nat.testBit_two_pow]; simp [hne]
    rw [hji] at eij
    rw [heq] at e0i eii
    revert e0i eii e0j eij
    cases (P.inv 0).testBit i <;> cases (P.inv 0).testBit j <;>
      cases linB (lOf fun x => (P.inv x).testBit j) (P.f (2 ^ i)) <;>
      cases linB (lOf fun x => (P.inv x).testBit j) (P.f 0) <;> simp

/-- **Class minimum.** If the class search fails from every start set, no member
of the class of `C` has a program with `G` gates or fewer. -/
theorem class_min (C : Sbox) (hC : IsPerm C) (G : Nat)
    (hs : ∀ q ∈ quads, csearch (compsOf C) G (startW q) [] = false)
    (S' : Sbox) (hS' : InClass C S') (p : Prog) (hp : Computes p S') : G < p.gates.length := by
  obtain ⟨f, g, hfg⟩ := hS'
  apply Nat.lt_of_not_le
  intro hle
  let π := f.inv
  have hπ : ∀ t, t < 16 → π t < 16 := f.inv_lt
  let φ := rowMap π
  -- the program's values, renamed
  have hv0 := valid_evalNodes p.gates W0
  have hsplit := List.take_append_drop W0.length (evalNodes ternBV (0 : Tbl) p.gates W0)
  rw [take_evalNodes] at hsplit
  let vs0 := (evalNodes ternBV (0 : Tbl) p.gates W0).drop W0.length
  have hlen0 : vs0.length = p.gates.length := by simp [vs0, length_evalNodes, W0]
  have hv1 := Valid.map_canon _ _ (Valid.row_map hπ vs0 W0 hv0)
  -- the renamed inputs are linear tables
  let li := fun i => lOf fun x => (f.inv x).testBit i
  have hin : ∀ i, i < 4 → canon (φ (W0.getD i 0)) = linT (li i) := by
    intro i hi
    rw [← canon_tbl_aff (f.invbit_aff i)]
    congr 1
    apply tbl_ext; intro t ht
    have hb := input_bits ⟨π t, hπ t ht⟩
    simp only [φ, rowMap, getLsbD_tbl _ _ ht]
    match i, hi with
    | 0, _ => exact hb.1
    | 1, _ => exact hb.2.1
    | 2, _ => exact hb.2.2.1
    | 3, _ => exact hb.2.2.2
  have hl := fun i j hi hj => lOf_invbit f i j hi hj
  have hlt : ∀ i, li i < 16 := by
    intro i; simp only [li, lOf, lOfB]; split <;> split <;> split <;> split <;> omega
  obtain ⟨q, hq, hqcov⟩ := exists_quad (li 0) (li 1) (li 2) (li 3)
    ⟨hlt 0, hlt 1, hlt 2, hlt 3⟩
    ⟨(hl 0 0 (by decide) (by decide)).1, (hl 1 1 (by decide) (by decide)).1,
      (hl 2 2 (by decide) (by decide)).1, (hl 3 3 (by decide) (by decide)).1⟩
    ⟨(hl 0 1 (by decide) (by decide)).2 (by decide), (hl 0 2 (by decide) (by decide)).2 (by decide),
      (hl 0 3 (by decide) (by decide)).2 (by decide), (hl 1 2 (by decide) (by decide)).2 (by decide),
      (hl 1 3 (by decide) (by decide)).2 (by decide), (hl 2 3 (by decide) (by decide)).2 (by decide)⟩
  have hinW : ∀ i, i < 4 → canon (φ (W0.getD i 0)) ∈ startW q := by
    intro i hi
    rw [hin i hi]
    have := hqcov (li i) (by
      match i, hi with
      | 0, _ => exact Or.inl rfl
      | 1, _ => exact Or.inr (Or.inl rfl)
      | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
      | 3, _ => exact Or.inr (Or.inr (Or.inr rfl)))
    simp only [startW, List.mem_cons, List.not_mem_nil, or_false]
    rcases this with h | h | h | h <;> rw [h] <;> simp
  have hW0 : ∀ w ∈ W0, ∃ i, i < 4 ∧ W0.getD i 0 = w := by
    intro w hw
    simp only [W0, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
  have hcsub : CSub (W0.map φ) (startW q) := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨i, hi, rfl⟩ := hW0 w hw
    have := hinW i hi
    rcases canon_agree (φ (W0.getD i 0)) with h | h
    · left; rw [← h]; exact this
    · right; rw [← h]; exact this
  have hv2 := Valid.cmono _ _ _ hcsub hv1
  -- the renamed outputs are component tables that tell all rows apart
  let Y := fun j => outBV p (0xaaaa : BitVec 16) 0xcccc 0xf0f0 0xff00 j
  have hYbit : ∀ j, j < 4 → ∀ t, t < 16 → (φ (Y j)).getLsbD t = (g.f (C.getD t 0)).testBit j := by
    intro j hj t ht
    simp only [φ, rowMap, getLsbD_tbl _ _ ht]
    rw [truthTable p S' hp ⟨j, hj⟩ ⟨π t, hπ t ht⟩]
    simp only
    rw [hfg _ (hπ t ht), f.right t ht]
  have hYcomp : ∀ j, j < 4 → canon (φ (Y j)) ∈ compsOf C := by
    intro j hj
    have hga := g.bit_aff j
    have : φ (Y j) = tbl fun t => (g.f (C.getD t 0)).testBit j := tbl_ext _ _ (hYbit j hj)
    rw [this]
    have hC16 := hC.1
    have key : canon (tbl fun t => (g.f (C.getD t 0)).testBit j) =
        canon (tbl fun t => linB (lOf fun z => (g.f z).testBit j) (C.getD t 0)) := by
      cases h0 : (g.f 0).testBit j
      · congr 1
        apply tbl_ext; intro t ht
        rw [getLsbD_tbl _ _ ht, hga.formula _ (hC16 t ht), h0]; simp
      · rw [← canon_compl]
        congr 1
        apply tbl_ext; intro t ht
        rw [getLsbD_not16 _ _ ht, getLsbD_tbl _ _ ht, hga.formula _ (hC16 t ht), h0]; simp
    rw [key]
    simp only [compsOf, List.mem_map, List.mem_range]
    refine ⟨_, ?_, rfl⟩
    simp only [lOf, lOfB]; split <;> split <;> split <;> split <;> omega
  -- which outputs are not constant
  let F := ((List.range 4).filter fun j => Y j != 0).map fun j => canon (φ (Y j))
  have hsep : Sep F := by
    intro t t' ht ht' hne
    have hCne : C.getD t 0 ≠ C.getD t' 0 := fun h => hne (hC.2 t ht t' ht' h)
    have hgne : g.f (C.getD t 0) ≠ g.f (C.getD t' 0) := by
      intro h
      apply hCne
      have := congrArg g.inv h
      rwa [g.left _ (hC.1 t ht), g.left _ (hC.1 t' ht')] at this
    obtain ⟨j, hj, hbit⟩ : ∃ j, j < 4 ∧ (g.f (C.getD t 0)).testBit j ≠ (g.f (C.getD t' 0)).testBit j := by
      apply Classical.byContradiction; intro hn
      apply hgne
      have := bits_eq_of_lt16 ⟨_, g.f_lt _ (hC.1 t ht)⟩ ⟨_, g.f_lt _ (hC.1 t' ht')⟩ (by
        intro j hj; apply Classical.byContradiction; intro h; exact hn ⟨j, hj, h⟩)
      exact congrArg Fin.val this
    have hdiff : (φ (Y j)).getLsbD t ≠ (φ (Y j)).getLsbD t' := by
      rw [hYbit j hj t ht, hYbit j hj t' ht']; exact hbit
    have hY0 : Y j ≠ 0 := by
      intro h0
      apply hdiff
      have : φ (Y j) = 0 := by rw [h0]; exact rowMap_zero π
      rw [this]; simp
    refine ⟨canon (φ (Y j)), ?_, ?_⟩
    · simp only [F, List.mem_map, List.mem_filter, List.mem_range]
      exact ⟨j, ⟨hj, by simpa using hY0⟩, rfl⟩
    · intro h
      apply hdiff
      exact ((canon_agree (φ (Y j))).eq_iff ⟨t, ht⟩ ⟨t', ht'⟩).1 h
  have hFin : ∀ T ∈ F, T ∈ compsOf C ∧ (T ∈ startW q ∨ T ∈ (vs0.map φ).map canon) := by
    intro T hT
    simp only [F, List.mem_map, List.mem_filter, List.mem_range] at hT
    obtain ⟨j, ⟨hj, hY0⟩, rfl⟩ := hT
    refine ⟨hYcomp j hj, ?_⟩
    have hmem := getD_mem_or (evalNodes ternBV (0 : Tbl) p.gates W0) (p.outs.getD j 0) 0
    have hYdef : Y j = (evalNodes ternBV (0 : Tbl) p.gates W0).getD (p.outs.getD j 0) 0 := rfl
    rw [← hYdef] at hmem
    rcases hmem with hm | hm
    · rw [← hsplit] at hm
      rcases List.mem_append.mp hm with hm | hm
      · left
        obtain ⟨i, hi, hiw⟩ := hW0 _ hm
        rw [← hiw]; exact hinW i hi
      · right
        exact List.mem_map_of_mem (List.mem_map_of_mem hm)
    · exact absurd hm (by simpa using hY0)
  have := csearch_complete (compsOf C) (fun T hT => by
      simp only [compsOf, List.mem_map] at hT; obtain ⟨_, _, rfl⟩ := hT; exact canon_lt _)
    G (startW q) [] ((vs0.map φ).map canon) (by simp [startW])
    (by intro w hw; simp only [startW, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> exact canon_lt _)
    (by simp [hlen0]; omega) hv2 ⟨F, hsep, hFin⟩ (by simp [OrderInv])
  rw [hs q hq] at this
  exact Bool.false_ne_true this

end Ternlog.Min
