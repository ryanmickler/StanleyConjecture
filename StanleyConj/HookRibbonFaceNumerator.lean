import StanleyConj.GeoKrullHilb
import StanleyConj.GeoKTheory
import StanleyConj.HookRibbonShelling

/-!
# The K-polynomial of a squarefree degeneration

In the notation of GPT Astra 6.3, `mixed_hook_shells.md`, §§2–3, Lemma 2
(commit `6a9e64d`, unpublished), we group the standard monomials by their
exact support. We work degree by degree in the original positive grading
and evaluate only the finite K-polynomial. Characters may then be
specialized even to a grading with both signs.

The argument applies to any homogeneous ideal with the specified leading
exponents. It does not require a partition of the faces into intervals.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo hiding altSum altSum_empty altSum_insert dOp
open Geo.KTheory Finset MvPolynomial

variable {E G : Type*} [DecidableEq E]

/-- The exponents of the leading monomials of the nonzero elements of `I`
are exactly the exponents whose support is outside `Δ`. This asserts
squarefreeness as well as identification of the faces. -/
def SquarefreeInitial (m : MonomialOrder E) (I : Ideal (MvPolynomial E ℂ))
    (Δ : Finset (Finset E)) : Prop :=
  ∀ d : E →₀ ℕ, d.support ∉ Δ ↔ ∃ f ∈ I, f ≠ 0 ∧ m.degree f = d

/-- The exponent vectors of weight `γ` with support exactly `S`. -/
def faceFiber (w : E → G →₀ ℤ) (S : Finset E) (γ : G →₀ ℤ) : Set (E →₀ ℕ) :=
  {d | Finsupp.weight w d = γ ∧ d.support = S}

/-- The coefficient of degree `γ` in the Hilbert series of monomials with
support exactly `S`. -/
def faceCount (w : E → G →₀ ℤ) (S : Finset E) (γ : G →₀ ℤ) : ℤ :=
  (faceFiber w S γ).ncard

variable [Fintype E] {w : E → G →₀ ℤ} {I : Ideal (MvPolynomial E ℂ)}
  {m : MonomialOrder E} {Δ : Finset (Finset E)}

omit [DecidableEq E] in
/-- In a positive grading a prescribed weight and support admit only
finitely many monomials. -/
theorem faceFiber_finite (hw : IsPositiveGrading w) (S : Finset E) (γ : G →₀ ℤ) :
    (faceFiber w S γ).Finite :=
  (ProductAux.finite_weight_fiber w hw γ).subset fun _ h => h.1

/-- The standard monomials of a fixed weight are linearly independent
modulo `I`. A nonzero relation would have a leading exponent in the same
set of standard monomials. -/
theorem SquarefreeInitial.card_le_hilb (h : SquarefreeInitial m I Δ)
    (hw : IsPositiveGrading w) (γ : G →₀ ℤ) (S : Finset (E →₀ ℕ))
    (hS : ∀ d ∈ S, Finsupp.weight w d = γ ∧ d.support ∈ Δ) :
    S.card ≤ hilb w I γ := by
  classical
  obtain ⟨χ, hχ⟩ := hw
  have := KrullAux.finite_gradedPiece χ w hχ γ
  let K := (I.restrictScalars ℂ).comap (gradedPiece w γ).subtype
  let y : S → gradedPiece w γ := fun d =>
    ⟨monomial d.1 1, (hS d.1 d.2).1 ▸ KrullAux.monomial_mem_gradedPiece w d.1 1⟩
  let v : S → gradedPiece w γ ⧸ K := fun d => Submodule.Quotient.mk (y d)
  have hv : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have hmem : (∑ i, c i • y i) ∈ K := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      simpa [map_smul, v] using hc
    let f := ∑ i : S, c i • monomial i.1 (1 : ℂ)
    have hf : f ∈ I := by simpa [y, f] using Submodule.mem_comap.mp hmem
    have hz : f = 0 := by
      by_contra hne
      have hn := (h (m.degree f)).mpr ⟨f, hf, hne, rfl⟩
      apply m.coeff_degree_ne_zero_iff.mpr hne
      change coeff (m.degree f) (∑ i : S, c i • monomial i.1 (1 : ℂ)) = 0
      rw [coeff_sum]
      refine sum_eq_zero fun i _ => ?_
      have hi : i.1 ≠ m.degree f := fun he => hn (he ▸ (hS i.1 i.2).2)
      simp [coeff_smul, coeff_monomial, hi]
    have hcoeff := congrArg (coeff a.1) hz
    unfold f at hcoeff
    rw [coeff_sum] at hcoeff
    simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero,
      coeff_zero] at hcoeff
    rw [sum_eq_single a (fun b _ hb => ite_eq_right fun e => hb (Subtype.ext e))
      (fun hn => absurd (mem_univ a) hn), ite_eq_left rfl] at hcoeff
    exact hcoeff
  have hc := hv.fintype_card_le_finrank
  rwa [Fintype.card_coe] at hc

/-- For a homogeneous ideal with squarefree initial ideal, the Hilbert
function counts monomials by their exact face support. The upper bound
comes from division in the given monomial order. -/
theorem SquarefreeInitial.hilb_eq_sum (h : SquarefreeInitial m I Δ)
    (hw : IsPositiveGrading w) (hI : IsHomogeneousIdeal w I) (γ : G →₀ ℤ) :
    (hilb w I γ : ℤ) = ∑ S ∈ Δ, faceCount w S γ := by
  classical
  let D := ((ProductAux.finite_weight_fiber w hw γ).toFinset).filter
    fun d => d.support ∈ Δ
  have hD (d) : d ∈ D ↔ Finsupp.weight w d = γ ∧ d.support ∈ Δ := by simp [D]
  have hcard : hilb w I γ = D.card := by
    refine le_antisymm ?_ (h.card_le_hilb hw γ D fun d hd => (hD d).mp hd)
    refine KrullAux.hilb_le_card m w I hI {d | d.support ∉ Δ}
      (fun d hd => (h d).mp hd) γ D fun d hd hn => (hD d).mpr ⟨hd, ?_⟩
    exact not_not.mp hn
  have hsplit := card_eq_sum_card_fiberwise (s := D) (t := Δ) (f := Finsupp.support)
    (fun d hd => ((hD d).mp hd).2)
  rw [hcard, hsplit, Nat.cast_sum]
  refine sum_congr rfl fun S hS => ?_
  have he : (↑(D.filter fun d => d.support = S) : Set (E →₀ ℕ)) = faceFiber w S γ := by
    ext d
    simp only [mem_coe, mem_filter, hD, faceFiber, Set.mem_ofPred_eq]
    exact ⟨fun e => ⟨e.1.1, e.2⟩, fun e => ⟨⟨e.1, e.2.symm ▸ hS⟩, e.2⟩⟩
  rw [faceCount, ← he, Set.ncard_coe_finset]

/-- Multiplication of the Hilbert series for support `insert e S` by
`1 - exp(w e)` leaves exactly one copy of `e` times the series for `S`.
Subtracting one from its exponent gives either support, disjointly. -/
theorem dOp_faceCount (hw : IsPositiveGrading w) {S : Finset E} {e : E} (he : e ∉ S) :
    dOp (w e) (faceCount w (insert e S)) = fun γ => faceCount w S (γ - w e) := by
  funext γ
  let U := faceFiber w (insert e S) (γ - w e)
  let V := faceFiber w S (γ - w e)
  have hu : U.Finite := faceFiber_finite hw _ _
  have hv : V.Finite := faceFiber_finite hw _ _
  have hd : Disjoint U V := by
    refine Set.disjoint_left.mpr fun d h₁ h₂ => he ?_
    rw [← h₂.2, h₁.2]
    exact mem_insert_self _ _
  have hs (d : E →₀ ℕ) :
      (d + Finsupp.single e 1).support = insert e d.support := by
    rw [Finsupp.support_add_eq_union, Finsupp.support_single _ one_ne_zero,
      union_comm, singleton_union]
  have hsub (T : Finset E) : insert e T = insert e S ↔ T = insert e S ∨ T = S := by
    constructor
    · intro h
      by_cases hx : e ∈ T
      · exact Or.inl ((insert_eq_of_mem hx).symm.trans h)
      · right
        simpa [hx, he] using congrArg (fun t => Finset.erase t e) h
    · rintro (rfl | rfl) <;> simp
  have split : faceFiber w (insert e S) γ =
      (· + Finsupp.single e 1) '' (U ∪ V) := by
    ext d
    constructor
    · rintro ⟨hw', hS⟩
      have hn : d e ≠ 0 := Finsupp.mem_support_iff.mp (hS.symm ▸ mem_insert_self _ _)
      have hle : Finsupp.single e 1 ≤ d := by rw [Finsupp.single_le_iff]; omega
      have hrem := tsub_add_cancel_of_le hle
      refine ⟨_, ?_, hrem⟩
      have hweight : Finsupp.weight w (d - Finsupp.single e 1) = γ - w e := by
        apply eq_sub_of_add_eq
        simpa only [map_add, Finsupp.weight_single, one_smul, hw'] using
          congrArg (Finsupp.weight w) hrem
      have hsup := (hsub (d - Finsupp.single e 1).support).mp
        ((hs _).symm.trans ((congrArg Finsupp.support hrem).trans hS))
      exact hsup.imp (fun h => ⟨hweight, h⟩) (fun h => ⟨hweight, h⟩)
    · rintro ⟨d, h, rfl⟩
      have hweight : Finsupp.weight w d = γ - w e := h.elim (·.1) (·.1)
      refine ⟨by rw [map_add, Finsupp.weight_single, one_smul, hweight, sub_add_cancel], ?_⟩
      rw [hs, hsub]
      exact h.imp (·.2) (·.2)
  change ((faceFiber w (insert e S) γ).ncard : ℤ) - U.ncard = V.ncard
  rw [split, Set.ncard_image_of_injective _ (add_left_injective _), Set.ncard_union_eq hd hu hv]
  omega

/-- Clearing the variables in the support leaves just the squarefree
monomial of that support, in degree `∑ e ∈ S, w e`. -/
theorem altSum_faceCount [DecidableEq G] (hw : IsPositiveGrading w) (S : Finset E)
    (γ : G →₀ ℤ) :
    altSum w S (faceCount w S) γ = if γ = ∑ e ∈ S, w e then 1 else 0 := by
  induction S using Finset.induction_on generalizing γ with
  | empty =>
    have he : faceFiber w ∅ γ = if γ = 0 then {0} else ∅ := by
      ext d
      by_cases hγ : γ = 0 <;> simp [faceFiber, hγ, and_comm, eq_comm] <;> rintro rfl <;> simp [hγ]
    rw [altSum_empty, faceCount, he, sum_empty]
    split <;> simp
  | @insert e S he ih =>
    rw [altSum_insert _ he, dOp_faceCount hw he, sum_insert he]
    unfold altSum
    simp_rw [sub_right_comm γ _ (w e)]
    rw [← altSum, ih]
    simp only [sub_eq_iff_eq_add, add_comm _ (w e)]

/-- Coefficients of the K-polynomial as a sum over faces. After removing
one copy of every variable of `S`, only the Euler factors outside `S`
remain. No specialization of the Hilbert series is involved. -/
theorem SquarefreeInitial.kPoly_eq_sum [DecidableEq G] (h : SquarefreeInitial m I Δ)
    (hw : IsPositiveGrading w) (hI : IsHomogeneousIdeal w I) (γ : G →₀ ℤ) :
    kPoly w I γ = ∑ S ∈ Δ, ∑ T ∈ (univ \ S).powerset,
      if γ = (∑ e ∈ S, w e) + ∑ e ∈ T, w e then (-1 : ℤ) ^ T.card else 0 := by
  unfold kPoly
  simp_rw [h.hilb_eq_sum hw hI, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  change altSum w univ (faceCount w S) γ = _
  have hd : Disjoint (univ \ S) S := disjoint_left.mpr fun _ he => (mem_sdiff.mp he).2
  have hsplit := altSum_union w hd (faceCount w S)
  rw [sdiff_union_of_subset (subset_univ S)] at hsplit
  rw [hsplit]
  rw [altSum]
  simp only [altSum_faceCount hw, sub_eq_iff_eq_add, mul_ite, mul_one, mul_zero]

/-- Evaluate the K-polynomial at a multiplicative character of the weight
group. For a squarefree degeneration each face contributes its monomial
times the Euler factors of its complement. This is the face sum used in
`mixed_hook_shells.md`, §3, Lemma 2 (`6a9e64d`), before grouping faces. -/
theorem SquarefreeInitial.eval_kPoly {R : Type*} [CommRing R] (h : SquarefreeInitial m I Δ)
    (hw : IsPositiveGrading w) (hI : IsHomogeneousIdeal w I)
    (χ : (G →₀ ℤ) → R) (h0 : χ 0 = 1) (hm : ∀ u v, χ (u + v) = χ u * χ v) :
    ∑ᶠ γ, (kPoly w I γ : R) * χ γ = ∑ S ∈ Δ, Shelling.faceTerm (χ ∘ w) S := by
  classical
  have hprod (S : Finset E) : χ (∑ e ∈ S, w e) = ∏ e ∈ S, χ (w e) := by
    induction S using Finset.induction_on with
    | empty => simp [h0]
    | insert e S he ih => rw [sum_insert he, prod_insert he, hm, ih]
  simp_rw [h.kPoly_eq_sum hw hI, Int.cast_sum, sum_mul]
  rw [finsum_sum_comm]
  · refine sum_congr rfl fun S _ => ?_
    rw [finsum_sum_comm]
    · rw [Shelling.faceTerm, Finset.prod_sub (fun _ => (1 : R)) (χ ∘ w), mul_sum]
      refine sum_congr rfl fun T _ => ?_
      rw [finsum_eq_single _ ((∑ e ∈ S, w e) + ∑ e ∈ T, w e)]
      · simp [hm, hprod]
        ring
      · intro γ hn
        simp [hn]
    · intro T _
      refine (Set.finite_singleton ((∑ e ∈ S, w e) + ∑ e ∈ T, w e)).subset fun γ hγ => ?_
      by_contra hn
      simp only [Set.mem_singleton_iff] at hn
      exact hγ (by simp [hn])
  · intro S _
    refine (((univ \ S).powerset.finite_toSet).image
      (fun T => (∑ e ∈ S, w e) + ∑ e ∈ T, w e)).subset fun γ hγ => ?_
    by_contra hn
    apply hγ
    refine sum_eq_zero fun T hT => ?_
    have ne : γ ≠ (∑ e ∈ S, w e) + ∑ e ∈ T, w e := fun he => hn ⟨T, hT, he.symm⟩
    simp [ne]

end SymFun.HookRibbon.Circular
