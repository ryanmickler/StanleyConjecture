import StanleyConj.S6Gr36Quadrics
import StanleyConj.Gr36Schreyer

/-!
# The presentation of the Plücker cone by 35 quadrics

This module proves that the 35 quadrics of `S6Gr36Quadrics` generate the ideal of the affine cone
over Gr(3,6), that they are a minimal set of generators, and that they are homogeneous for the
ordinary degree and for the six label counts. This is exactness of the resolution at its term of
rank one, the first step in `notes/inprogress/macdonald_flow_polytope/plucker_resolution.md`, §2.
R, S, the cone ideal and standard monomials are as in `S6Gr36Standard`; p_k, [abc] and the cost
are as in `S6Gr36Quadrics`.

**Notation.**
* The first differential d_1 : R³⁵ → R (`Gr36.first`) is the R-linear map sending the k-th basis
  vector to the quadric q_k.
* A polynomial *straightens* (`Gr36.Straightens`) when it is congruent, modulo the image of d_1,
  to a polynomial all of whose monomials are standard.
* R/I (`Gr36.Cone`) is the coordinate ring of the cone, where I is the cone ideal.
* The *content* of a monomial is the vector in ℤ⁶ whose a-th entry counts its factors p_J,
  with multiplicity, with a ∈ J. For p_J it is the indicator vector e_J of J
  (`UnionCorr.S6.plWt J`), and for p_i p_j it is given by `Gr36.pairWt`.

**Main results.**
* `Gr36.straighten`: every polynomial straightens. Replacing an incomparable pair by the right
  side of its rule strictly lowers the cost of every resulting monomial.
* `Gr36.range_first`: the image of d_1 is the cone ideal I, an equality of ideals of R.
* `Gr36.first_minimal`: in every relation Σ_k x_k · q_k = 0, each x_k has zero constant term.
  Hence the 35 quadrics are a minimal generating set.
* `Gr36.quad_weight` and `Gr36.quad_homogeneous`: q_k is homogeneous of degree two, and its
  content is that of the incomparable pair of rule k.
* `Gr36.first_exact`: R³⁵ → R → R/I → 0 is exact at R.
* `Gr36.Starts`: the condition that a tower of polynomial matrices (`Gr36.Schreyer.Tower`) begins
  with this row of quadrics up to reindexing. `Gr36.Starts.onto` and `Gr36.Starts.exact_zero`
  give exactness of such a tower at R/I and at R.

**Sources.** `plucker_resolution.md`, §2, first paragraph, and
`notes/inprogress/macdonald_flow_polytope/plucker_resolution_record.md`, §1 "Presentation and the
Schreyer criterion". The proofs use no external input.
-/

noncomputable section

open MvPolynomial UnionCorr.S6

namespace Gr36

/-- The first differential d_1 : R³⁵ → R, sending the k-th basis vector to the quadric q_k. -/
def first : (Fin 35 → R) →ₗ[R] R := ∑ k, (LinearMap.proj k).smulRight (quad k)

/-- The first differential sends x to Σ_k x_k · q_k. -/
theorem first_apply (x : Fin 35 → R) : first x = ∑ k, x k * quad k := by
  simp [first, LinearMap.sum_apply]

/-- Each quadric lies in the image of the first differential. -/
theorem quad_mem (k : Fin 35) : quad k ∈ LinearMap.range first := by
  refine ⟨Pi.single k 1, ?_⟩
  simp [first_apply, Pi.single_apply]

/-- The product p_i p_j is the monomial with coefficient 1 and exponent that of p_i p_j
(`Gr36.pairExp (i, j)`). -/
theorem product_eq (p : Pair) : product p = monomial (pairExp p) 1 := by
  simp only [product, pairExp, X, monomial_mul_monomial, one_mul]

/-- The variables occurring in p_i p_j are exactly p_i and p_j. -/
theorem mem_pairExp (p : Pair) (i : Col) :
    i ∈ (pairExp p).support ↔ i = lexCoord p.1 ∨ i = lexCoord p.2 := by
  simp only [pairExp, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> simp_all [eq_comm]

/-- If i < j and both p_i and p_j occur in a monomial, then p_i p_j divides it. -/
theorem pair_le {d : Exp} {i j : Fin 20} (hlt : i < j)
    (hi : lexCoord i ∈ d.support) (hj : lexCoord j ∈ d.support) : pairExp (i, j) ≤ d := by
  have hne := lexCoord_injective.ne hlt.ne
  have hi' : 1 ≤ d (lexCoord i) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hj' : 1 ≤ d (lexCoord j) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  intro k
  by_cases h : k = lexCoord i
  · subst k
    simpa [pairExp, hne, Ne.symm hne] using hi'
  by_cases h' : k = lexCoord j
  · subst k
    simpa [pairExp, hne, Ne.symm hne] using hj'
  simp [pairExp, Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h']

/-- Every monomial that is not standard is divisible by the incomparable pair of some rule. -/
theorem exists_bad_pair {d : Exp} (h : ¬ Standard d) :
    ∃ k, pairExp (lhs k) ≤ d := by
  unfold Standard at h
  push Not at h
  obtain ⟨a, ha, b, hb, h1, h2⟩ := h
  obtain ⟨i, rfl⟩ := lexCoord_surjective a
  obtain ⟨j, rfl⟩ := lexCoord_surjective b
  rcases lt_trichotomy i j with hlt | he | hgt
  · obtain ⟨k, hk⟩ := (lhs_complete i j hlt).resolve_left h1
    exact ⟨k, hk.symm ▸ pair_le hlt ha hb⟩
  · exact (h1 (he ▸ le_refl _)).elim
  · obtain ⟨k, hk⟩ := (lhs_complete j i hgt).resolve_left h2
    exact ⟨k, hk.symm ▸ pair_le hgt hb ha⟩

/-- The polynomial p straightens: there is a polynomial r, all of whose monomials are standard,
with p − r in the image of d_1. -/
def Straightens (p : R) : Prop :=
  ∃ r : R, (∀ d ∈ r.support, Standard d) ∧ p - r ∈ LinearMap.range first

/-- If p and q straighten, then so does p + q. -/
theorem Straightens.add {p q : R} (hp : Straightens p) (hq : Straightens q) :
    Straightens (p + q) := by
  obtain ⟨r, hr, hpr⟩ := hp
  obtain ⟨s, hs, hqs⟩ := hq
  refine ⟨r + s, ?_, ?_⟩
  · intro d hd
    exact (Finset.mem_union.mp (support_add hd)).elim (hr d) (hs d)
  · rw [add_sub_add_comm]
    exact (LinearMap.range first).add_mem hpr hqs

/-- Let p^e be the monomial of R with exponent e. If b · p^e · p_i p_j straightens for every pair
(i, j) of the list and every b ∈ ℂ, then c · p^e times the signed sum of the list straightens. -/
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

/-- Every monomial c · p^d of R straightens. If d is not standard, divide by an incomparable pair
and replace it by the right side of its rule. Every resulting monomial has strictly smaller cost
(`Gr36.rhs_good`), and the proof is by induction on the cost, in every degree. -/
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

/-- Every polynomial of R straightens. -/
theorem straighten (p : R) : Straightens p := by
  induction p using MvPolynomial.induction_on' with
  | monomial => exact straighten_monomial _ _
  | add _ _ hp hq => exact hp.add hq

/-- The image of the first differential is the cone ideal: the 35 quadrics generate the kernel of
φ. This is an equality of ideals of R, with no radical taken. The quadrics lie in the
kernel by `Gr36.pull_quad`. Conversely, a polynomial in the kernel straightens to a standard
polynomial in the kernel, which is zero by `Gr36.standard_independent`. -/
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

/-- Different rules have different incomparable monomials p_i p_j. -/
theorem lhs_exp_injective : Function.Injective (fun k => pairExp (lhs k)) := by
  intro i j h
  change pairExp (lhs i) = pairExp (lhs j) at h
  have hmem (a : Fin 20) : (a = (lhs i).1 ∨ a = (lhs i).2) ↔
      (a = (lhs j).1 ∨ a = (lhs j).2) := by
    simpa only [mem_pairExp, lexCoord_injective.eq_iff] using
      (show lexCoord a ∈ (pairExp (lhs i)).support ↔ lexCoord a ∈ (pairExp (lhs j)).support by rw [h])
  have h₁ := (hmem _).mp (Or.inl rfl)
  have h₂ := (hmem _).mp (Or.inr rfl)
  have hi := (lhs_bad i).1
  have hj := (lhs_bad j).1
  apply lhs_injective
  exact Prod.ext (by omega) (by omega)

/-- The incomparable monomial of a rule differs from every monomial p_a p_b whose triple a is
componentwise at most its triple b. -/
private theorem lhs_ne_standard (i : Fin 35) (p : Pair)
    (h : plT (lexCoord p.1) ≤ plT (lexCoord p.2)) : pairExp (lhs i) ≠ pairExp p := by
  intro heq
  have hmem (a : Col) (ha : a ∈ (pairExp (lhs i)).support) :=
    (mem_pairExp p a).mp (heq ▸ ha)
  have h₁ := hmem _ ((mem_pairExp (lhs i) _).mpr (Or.inl rfl))
  have h₂ := hmem _ ((mem_pairExp (lhs i) _).mpr (Or.inr rfl))
  have hbad : ¬ plT (lexCoord (lhs i).1) ≤ plT (lexCoord (lhs i).2) := (lhs_bad i).2.1
  have hbad' : ¬ plT (lexCoord (lhs i).2) ≤ plT (lexCoord (lhs i).1) := (lhs_bad i).2.2
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rw [h₁, h₂] at hbad hbad' <;>
    first | exact hbad le_rfl | exact hbad h | exact hbad' h

/-- The coefficient of the degree-two monomial of the pair P in x · p_Q, where p_Q is the monomial
of the pair Q, is the constant term of x if the two monomials are equal, and zero otherwise. -/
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

/-- The coefficient of the incomparable monomial of rule i in x · q_j is the constant
term of x if i = j, and zero otherwise. The right sides of the rules contain only comparable
monomials. -/
theorem coeff_quad (i j : Fin 35) (x : R) :
    coeff (pairExp (lhs i)) (x * quad j) = if i = j then constantCoeff x else 0 := by
  have hzero (l : List (Bool × Pair)) (hl : ∀ a ∈ l, plT (lexCoord a.2.1) ≤ plT (lexCoord a.2.2)) :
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

/-- If Σ_k x_k · q_k = 0, then each x_i has zero constant term, that is, lies in the
homogeneous maximal ideal. The proof takes the coefficient of the incomparable monomial of
rule i. Consequently no quadric lies in the ideal generated by the other 34, and the 35
quadrics are a minimal generating set of the cone ideal. -/
theorem first_minimal {x : Fin 35 → R} (hx : first x = 0) (i : Fin 35) :
    constantCoeff (x i) = 0 := by
  have h := congrArg (coeff (pairExp (lhs i))) hx
  simpa [first_apply, coeff_sum, coeff_quad] using h

/-- The content of p_i p_j: the sum in ℤ⁶ of the indicator vectors e_J (`UnionCorr.S6.plWt`) of
its two triples. -/
def pairWt (p : Pair) : Fin 6 →₀ ℤ := plWt (lexCoord p.1) + plWt (lexCoord p.2)

/-- The a-th entry of the content of a coordinate is 1 if its triple contains a, and 0
otherwise. -/
private theorem plWt_apply (i : Col) (r : Fin 6) :
    plWt i r = if r ∈ plSet i then 1 else 0 := by
  simp [plWt, Finsupp.finsetSum_apply, Finsupp.single_apply]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
/-- Each pair on the right of rule k has the same content as the incomparable pair of rule k. -/
theorem rhs_weight (k : Fin 35) (a : Bool × Pair) (ha : a ∈ rhs k) :
    pairWt a.2 = pairWt (lhs k) := by
  let counts (p : Pair) (r : Fin 6) : ℤ :=
    (if r ∈ plSet (lexCoord p.1) then 1 else 0) + (if r ∈ plSet (lexCoord p.2) then 1 else 0)
  have h : ∀ i, ∀ b ∈ rhs i, ∀ r, counts b.2 r = counts (lhs i) r := by
    unfold counts
    decide
  ext r
  simp only [pairWt, Finsupp.add_apply, plWt_apply]
  exact h k a ha r

/-- Each quadric q_k is homogeneous for the grading in which p_J has weight e_J, and its weight
is the content of the incomparable pair of rule k. Hence the first differential preserves the
six label counts when the k-th basis vector of R³⁵ has this content. -/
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

/-- Each quadric is homogeneous of ordinary degree two. -/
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

/-- Each quadric has constant term zero. -/
theorem constantCoeff_quad (k : Fin 35) : constantCoeff (quad k) = 0 := by
  rw [constantCoeff_eq]
  by_contra h
  have he := quad_homogeneous k h
  simp at he

/-- The coordinate ring R/I of the affine cone over Gr(3,6), where I is the cone ideal. -/
abbrev Cone := R ⧸ coneIdeal

/-- The image of the first differential is the kernel of the quotient map R → R/I, so that
R³⁵ → R → R/I → 0 is exact at R. -/
theorem first_exact : LinearMap.range first = LinearMap.ker coneIdeal.mkQ := by
  rw [Submodule.ker_mkQ, range_first]

/-- The tower A of polynomial matrices over R starts with the Plücker presentation: its term F_0
has rank one, with unique basis index z, and a bijection (`index`) from the 35 rules to the
basis of F_1 sends rule i to a column of the first matrix whose entry is q_i. -/
structure Starts (A : Schreyer.Tower Col ℂ) where
  z : Fin (A.rank 0)
  unique : ∀ j, j = z
  index : Fin 35 ≃ Fin (A.rank 1)
  row : ∀ i, A.col 0 (index i) z = quad i

namespace Starts

variable {A : Schreyer.Tower Col ℂ} (s : Starts A)

/-- The augmentation F_0 → R/I: take the entry at the basis index z and pass to the quotient
by the cone ideal. -/
def aug : (Fin (A.rank 0) → R) →ₗ[R] Cone :=
  coneIdeal.mkQ.comp (LinearMap.proj s.z)

/-- The augmentation is surjective. -/
theorem onto : Function.Surjective s.aug := by
  intro x
  obtain ⟨p, hp⟩ := coneIdeal.mkQ_surjective x
  exact ⟨fun _ => p, hp⟩

/-- After reindexing by the bijection from the rules, the first matrix of the tower acts as
d_1. -/
theorem row_apply (v : Fin (A.rank 1) → R) :
    A.d 0 v s.z = first (v ∘ s.index) := by
  rw [Schreyer.Tower.d, Schreyer.matrix_apply, ← Equiv.sum_comp s.index, first_apply]
  simp only [s.row, Function.comp_apply]

/-- The image of the first matrix of the tower is the kernel of the augmentation. This follows
from `Gr36.first_exact` and does not depend on the higher matrices of the tower. -/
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
