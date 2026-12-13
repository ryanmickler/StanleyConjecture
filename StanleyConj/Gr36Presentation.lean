import StanleyConj.Gr36Quadrics
import StanleyConj.Gr36Schreyer

/-!
# The polynomial-linear presentation of the affine Plücker cone

A bad pair can be straightened without changing the class modulo the image
of the first differential. The additive cost from `Gr36Quadrics` strictly
decreases on every replacement. Independence of standard products then gives
exactness at the rank-one free term in every degree.
-/

noncomputable section

open MvPolynomial UnionCorr.S6

namespace Gr36

/-- The first differential sends the 35 basis vectors to the monic quadrics. -/
def first : (Fin 35 → R) →ₗ[R] R := ∑ k, (LinearMap.proj k).smulRight (quad k)

/-- The first differential is the row of Plücker equations. -/
theorem first_apply (x : Fin 35 → R) : first x = ∑ k, x k * quad k := by
  simp [first, LinearMap.sum_apply]

/-- Each defining relation lies in the image of the first differential. -/
theorem quad_mem (k : Fin 35) : quad k ∈ LinearMap.range first := by
  refine ⟨Pi.single k 1, ?_⟩
  simp [first_apply, Pi.single_apply]

/-- A pair product has the expected exponent. -/
theorem product_eq (p : Pair) : product p = monomial (pairExp p) 1 := by
  simp only [product, pairExp, X, monomial_mul_monomial, one_mul]

/-- The two columns appearing in a pair exponent. -/
theorem mem_pairExp (p : Pair) (i : Col) :
    i ∈ (pairExp p).support ↔ i = col p.1 ∨ i = col p.2 := by
  simp only [pairExp, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> simp_all [eq_comm]

/-- Both variables in an ordered bad pair can be removed simultaneously. -/
private theorem pair_le {d : Exp} {i j : Fin 20} (hlt : i < j)
    (hi : col i ∈ d.support) (hj : col j ∈ d.support) : pairExp (i, j) ≤ d := by
  have hne := col_injective.ne hlt.ne
  have hi' : 1 ≤ d (col i) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hj' : 1 ≤ d (col j) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  intro k
  by_cases h : k = col i
  · subst k
    simpa [pairExp, hne, Ne.symm hne] using hi'
  by_cases h' : k = col j
  · subst k
    simpa [pairExp, hne, Ne.symm hne] using hj'
  simp [pairExp, Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h']

/-- Every nonstandard monomial is divisible by a leading pair. -/
theorem exists_bad_pair {d : Exp} (h : ¬ Standard d) :
    ∃ k, pairExp (lhs k) ≤ d := by
  unfold Standard at h
  push Not at h
  obtain ⟨a, ha, b, hb, h1, h2⟩ := h
  obtain ⟨i, rfl⟩ := col_surjective a
  obtain ⟨j, rfl⟩ := col_surjective b
  rcases lt_trichotomy i j with hlt | he | hgt
  · obtain ⟨k, hk⟩ := (lhs_complete i j hlt).resolve_left h1
    exact ⟨k, hk.symm ▸ pair_le hlt ha hb⟩
  · exact (h1 (he ▸ le_refl _)).elim
  · obtain ⟨k, hk⟩ := (lhs_complete j i hgt).resolve_left h2
    exact ⟨k, hk.symm ▸ pair_le hgt hb ha⟩

/-- A polynomial has a standard representative modulo the image of `first`. -/
def Straightens (p : R) : Prop :=
  ∃ r : R, (∀ d ∈ r.support, Standard d) ∧ p - r ∈ LinearMap.range first

/-- Standard representatives add. -/
theorem Straightens.add {p q : R} (hp : Straightens p) (hq : Straightens q) :
    Straightens (p + q) := by
  obtain ⟨r, hr, hpr⟩ := hp
  obtain ⟨s, hs, hqs⟩ := hq
  refine ⟨r + s, ?_, ?_⟩
  · intro d hd
    exact (Finset.mem_union.mp (support_add hd)).elim (hr d) (hs d)
  · rw [add_sub_add_comm]
    exact (LinearMap.range first).add_mem hpr hqs

/-- Straightening a signed list reduces to straightening its terms separately. -/
private theorem straightens_expansion (e : Exp) (c : ℂ) (l : List (Bool × Pair))
    (h : ∀ a ∈ l, ∀ b : ℂ, Straightens (monomial (e + pairExp a.2) b)) :
    Straightens (monomial e c * expansion l) := by
  induction l with
  | nil =>
    rw [expansion, mul_zero]
    exact ⟨0, by simp, by simp⟩
  | cons a t ih =>
    rcases a with ⟨s, p⟩
    rw [expansion, mul_add]
    refine Straightens.add ?_ (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))
    have hp := h (s, p) (List.mem_cons_self ..)
    cases s
    · simpa only [Bool.false_eq_true, ite_false, product_eq, mul_neg, monomial_mul_monomial, mul_one,
        map_neg] using hp (-c)
    · simpa only [ite_true, product_eq, monomial_mul_monomial, mul_one] using hp c

/-- Removing a leading pair and replacing it by its expansion strictly
decreases the cost of every resulting monomial, regardless of its degree. -/
theorem straighten_monomial (d : Exp) (c : ℂ) : Straightens (monomial d c) := by
  by_cases hd : Standard d
  · refine ⟨monomial d c, ?_, by simp⟩
    intro e he
    obtain rfl := Finset.mem_singleton.mp (support_monomial_subset he)
    exact hd
  obtain ⟨k, hk⟩ := exists_bad_pair hd
  let e := d - pairExp (lhs k)
  have he : e + pairExp (lhs k) = d := tsub_add_cancel_of_le hk
  have hr : Straightens (monomial e c * expansion (rhs k)) := by
    apply straightens_expansion
    intro a ha b
    exact straighten_monomial _ b
  obtain ⟨r, hs, hr⟩ := hr
  refine ⟨r, hs, ?_⟩
  have hmem := (LinearMap.range first).smul_mem (monomial e c) (quad_mem k)
  rw [smul_eq_mul, quad, mul_sub, product_eq, monomial_mul_monomial, he, mul_one] at hmem
  simpa only [sub_add_sub_cancel] using (LinearMap.range first).add_mem hmem hr
termination_by Finsupp.weight cost d
decreasing_by
  have hw (p : Pair) : Finsupp.weight cost (e + pairExp p) =
      Finsupp.weight cost e + pairCost p := by
    simp [pairExp, map_add, Finsupp.weight_single, pairCost]
  rw [hw, ← he, hw]
  exact Nat.add_lt_add_left (rhs_good k a ha).2 _

/-- Straightening terminates on every polynomial. -/
theorem straighten (p : R) : Straightens p := by
  induction p using MvPolynomial.induction_on' with
  | monomial => exact straighten_monomial _ _
  | add _ _ hp hq => exact hp.add hq

/-- The image of the first polynomial matrix is the kernel of the generic
minor map. This is an ideal equality over ℂ, before passing to any radical. -/
theorem range_first : LinearMap.range first = coneIdeal := by
  ext p
  have hin : LinearMap.range first ≤ coneIdeal := by
    rintro _ ⟨x, rfl⟩
    change pull (first x) = 0
    simp [first_apply, map_sum, pull_quad]
  refine ⟨fun h => hin h, fun hp => ?_⟩
  obtain ⟨r, hr, hpr⟩ := straighten p
  have hzero : r ∈ coneIdeal := by
    simpa using coneIdeal.sub_mem hp (hin hpr)
  rwa [standard_independent hr hzero, sub_zero] at hpr

/-- Different ordered pairs in the table have different exponents. -/
theorem lhs_exp_injective : Function.Injective (fun k => pairExp (lhs k)) := by
  intro i j h
  change pairExp (lhs i) = pairExp (lhs j) at h
  have hmem (a : Fin 20) : (a = (lhs i).1 ∨ a = (lhs i).2) ↔
      (a = (lhs j).1 ∨ a = (lhs j).2) := by
    simpa only [mem_pairExp, col_injective.eq_iff] using
      (show col a ∈ (pairExp (lhs i)).support ↔ col a ∈ (pairExp (lhs j)).support by rw [h])
  have h₁ := (hmem _).mp (Or.inl rfl)
  have h₂ := (hmem _).mp (Or.inr rfl)
  have hi := (lhs_bad i).1
  have hj := (lhs_bad j).1
  apply lhs_injective
  exact Prod.ext (by omega) (by omega)

/-- A leading pair cannot have the exponent of a standard product. -/
private theorem lhs_ne_standard (i : Fin 35) (p : Pair)
    (h : plT (col p.1) ≤ plT (col p.2)) : pairExp (lhs i) ≠ pairExp p := by
  intro heq
  have hmem (a : Col) (ha : a ∈ (pairExp (lhs i)).support) :=
    (mem_pairExp p a).mp (heq ▸ ha)
  have h₁ := hmem _ ((mem_pairExp (lhs i) _).mpr (Or.inl rfl))
  have h₂ := hmem _ ((mem_pairExp (lhs i) _).mpr (Or.inr rfl))
  have hbad : ¬ plT (col (lhs i).1) ≤ plT (col (lhs i).2) := (lhs_bad i).2.1
  have hbad' : ¬ plT (col (lhs i).2) ≤ plT (col (lhs i).1) := (lhs_bad i).2.2
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rw [h₁, h₂] at hbad hbad' <;>
    first | exact hbad le_rfl | exact hbad h | exact hbad' h

/-- In degree two, only the constant term of a multiplier can contribute. -/
private theorem coeff_product (p q : Pair) (x : R) :
    coeff (pairExp p) (x * product q) =
      if pairExp p = pairExp q then constantCoeff x else 0 := by
  rw [product_eq, coeff_mul_monomial']
  split
  next h =>
    have he : pairExp p = pairExp q := by
      have hd := congrArg Finsupp.degree (tsub_add_cancel_of_le h)
      rw [map_add] at hd
      have htwo (a : Pair) : Finsupp.degree (pairExp a) = 2 := by simp [pairExp]
      rw [htwo, htwo] at hd
      have hz := (Finsupp.degree_eq_zero_iff _).mp (Nat.add_right_cancel
        (hd.trans (zero_add _).symm))
      simpa [hz] using (tsub_add_cancel_of_le h).symm
    simp [he, constantCoeff_eq]
  next h =>
    rw [ite_eq_right (fun he => h (le_of_eq he.symm))]

/-- The coefficient of a bad pair in a multiple of a straightening rule
detects exactly the corresponding generator and its constant multiplier. -/
theorem coeff_quad (i j : Fin 35) (x : R) :
    coeff (pairExp (lhs i)) (x * quad j) = if i = j then constantCoeff x else 0 := by
  have hzero (l : List (Bool × Pair)) (hl : ∀ a ∈ l, plT (col a.2.1) ≤ plT (col a.2.2)) :
      coeff (pairExp (lhs i)) (x * expansion l) = 0 := by
    induction l with
    | nil => simp [expansion]
    | cons a t ih =>
      rcases a with ⟨s, p⟩
      have hp := lhs_ne_standard i p (hl (s, p) (List.mem_cons_self ..))
      rw [expansion, mul_add, coeff_add, ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))]
      cases s <;> simp [coeff_product, hp]
  rw [quad, mul_sub, coeff_sub, hzero _ (fun a ha => (rhs_good j a ha).1), sub_zero,
    coeff_product]
  simp only [lhs_exp_injective.eq_iff]

/-- Every polynomial relation on the 35 quadrics has all coefficients in
the homogeneous maximal ideal. In particular these generators are minimal. -/
theorem first_minimal {x : Fin 35 → R} (hx : first x = 0) (i : Fin 35) :
    constantCoeff (x i) = 0 := by
  have h := congrArg (coeff (pairExp (lhs i))) hx
  simpa [first_apply, coeff_sum, coeff_quad] using h

/-- The content of a two-column product in the six label weights. -/
def pairWt (p : Pair) : Fin 6 →₀ ℤ := plWt (col p.1) + plWt (col p.2)

/-- The contribution of a single label to a column weight. -/
private theorem plWt_apply (i : Col) (r : Fin 6) :
    plWt i r = if r ∈ plSet i then 1 else 0 := by
  simp [plWt, Finsupp.finsetSum_apply, Finsupp.single_apply]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
/-- Each replacement preserves all six label multiplicities. -/
theorem rhs_weight (k : Fin 35) (a : Bool × Pair) (ha : a ∈ rhs k) :
    pairWt a.2 = pairWt (lhs k) := by
  let counts (p : Pair) (r : Fin 6) : ℤ :=
    (if r ∈ plSet (col p.1) then 1 else 0) + (if r ∈ plSet (col p.2) then 1 else 0)
  have h : ∀ i, ∀ b ∈ rhs i, ∀ r, counts b.2 r = counts (lhs i) r := by
    unfold counts
    decide
  ext r
  simp only [pairWt, Finsupp.add_apply, plWt_apply]
  exact h k a ha r

/-- The first differential is homogeneous in the six Plücker label weights,
with a generator at the content of each leading pair. -/
theorem quad_weight (k : Fin 35) : IsWeightedHomogeneous plWt (quad k) (pairWt (lhs k)) := by
  have hp (p : Pair) : IsWeightedHomogeneous plWt (product p) (pairWt p) :=
    (isWeightedHomogeneous_X ℂ plWt _).mul (isWeightedHomogeneous_X ℂ plWt _)
  have ht (l : List (Bool × Pair)) (h : ∀ a ∈ l, pairWt a.2 = pairWt (lhs k)) :
      IsWeightedHomogeneous plWt (expansion l) (pairWt (lhs k)) := by
    induction l with
    | nil => exact isWeightedHomogeneous_zero ℂ _ _
    | cons a t ih =>
      rcases a with ⟨s, p⟩
      have hw : pairWt p = pairWt (lhs k) := h (s, p) (List.mem_cons_self ..)
      rw [expansion]
      refine IsWeightedHomogeneous.add ?_ (ih fun a ha => h _ (List.mem_cons_of_mem _ ha))
      rw [← hw]
      cases s
      · exact (hp p).neg
      · exact hp p
  exact (hp _).sub (ht _ (rhs_weight k))

/-- Every column has ordinary polynomial degree two. -/
theorem quad_homogeneous (k : Fin 35) : IsHomogeneous (quad k) 2 := by
  have hp (p : Pair) : IsHomogeneous (product p) 2 :=
    (isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)
  have ht (l : List (Bool × Pair)) : IsHomogeneous (expansion l) 2 := by
    induction l with
    | nil => exact isHomogeneous_zero ..
    | cons a t ih =>
      rcases a with ⟨s, p⟩
      rw [expansion]
      refine IsHomogeneous.add ?_ ih
      cases s
      · exact (hp p).neg
      · exact hp p
  exact (hp _).sub (ht _)

/-- All entries of the first matrix vanish at the origin. -/
theorem constantCoeff_quad (k : Fin 35) : constantCoeff (quad k) = 0 := by
  rw [constantCoeff_eq]
  by_contra h
  have he := quad_homogeneous k h
  simp at he

/-- The coordinate ring of the affine cone. -/
abbrev Cone := R ⧸ coneIdeal

/-- The row of quadrics followed by the canonical quotient map is exact. -/
theorem first_exact : LinearMap.range first = LinearMap.ker coneIdeal.mkQ := by
  rw [Submodule.ker_mkQ, range_first]

/-- A tower starts with the Plücker presentation if its rank-one term has
basis z and its first matrix is the row of quadrics up to indexing. -/
structure Starts (A : Schreyer.Tower Col ℂ) where
  z : Fin (A.rank 0)
  unique : ∀ j, j = z
  index : Fin 35 ≃ Fin (A.rank 1)
  row : ∀ i, A.col 0 (index i) z = quad i

namespace Starts

variable {A : Schreyer.Tower Col ℂ} (s : Starts A)

/-- The augmentation is the actual quotient in the unique coordinate. -/
def aug : (Fin (A.rank 0) → R) →ₗ[R] Cone :=
  coneIdeal.mkQ.comp (LinearMap.proj s.z)

/-- The augmentation reaches every class in the Plücker ring. -/
theorem onto : Function.Surjective s.aug := by
  intro x
  obtain ⟨p, hp⟩ := coneIdeal.mkQ_surjective x
  exact ⟨fun _ => p, hp⟩

/-- Reindexing the first row gives the map `first`. -/
theorem row_apply (v : Fin (A.rank 1) → R) :
    A.d 0 v s.z = first (v ∘ s.index) := by
  rw [Schreyer.Tower.d, Schreyer.matrix_apply, ← Equiv.sum_comp s.index, first_apply]
  simp only [s.row, Function.comp_apply]

/-- The straightening theorem supplies the initial exactness condition
independently of any later Schreyer certificates. -/
theorem exact_zero : LinearMap.range (A.d 0) = LinearMap.ker s.aug := by
  ext x
  rw [LinearMap.mem_ker, aug, LinearMap.comp_apply, LinearMap.proj_apply,
    ← LinearMap.mem_ker, ← first_exact]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, (s.row_apply v).symm⟩
  · rintro ⟨v, hv⟩
    refine ⟨v ∘ s.index.symm, ?_⟩
    funext j
    rw [s.unique j, s.row_apply]
    simpa [Function.comp_def] using hv

end Starts

end Gr36
