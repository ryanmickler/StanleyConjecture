import StanleyConj.GenTCMaps

/-!
# Quadratic equations of a product cone in Geometric KTT

**Source.** *The correction in Geometric KTT and the equivariant Macdonald coefficient*,
`notes/geometric_ktt/gktt_weights.md`, §4, paragraph preceding (6), 27 December 2026.

Consider two cones, each inside its own linear span, so that neither ideal contains a nonzero
linear form. Then both ideals lie in `degGe 2`, the polynomials with no terms of degree less than
two. This file proves that every quadratic equation of the product cone is the sum of a quadratic
equation of the first cone and one of the second, with no mixed terms. The proof works in the
ideal `prodIdeal I J` itself. It uses neither reducedness nor a choice of generators.

`GenKTTHamiltonian` applies this to the Hamiltonian correction of (6). The restriction maps
`restrictInl` and `restrictInr` are also used in `GenKTTLinearFactors`.
-/

open MvPolynomial

namespace UnionCorr.KTT

open StairTC

noncomputable section

variable {σ τ : Type*} {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)}

/-- Let `I` be a proper ideal that is homogeneous for total degree and contains no nonzero
linear form. Then no element of `I` has a constant or linear term. This applies to the ideal of
a cone in its linear span. -/
theorem le_degGe_two_of_no_linear (hI : Window.IsConeIdeal I) (hproper : I ≠ ⊤)
    (hlin : ∀ f ∈ I, f.IsHomogeneous 1 → f = 0) : I ≤ degGe 2 := by
  intro f hf
  have h₀ : constantCoeff f = 0 := by
    have hc := hI f hf 0
    rw [homogeneousComponent_zero, ← constantCoeff_eq] at hc
    by_contra hn
    exact hproper (Ideal.eq_top_of_isUnit_mem _ hc ((isUnit_iff_ne_zero.mpr hn).map C))
  have h := sub_homogeneousComponent_mem (mem_degGe_one h₀)
  rwa [hlin _ (hI f hf 1) (homogeneousComponent_isHomogeneous _ _), sub_zero] at h

/-- If `f` vanishes to order at least `n`, only the constant term of a multiplier
contributes to the degree-`n` component of the product. -/
theorem homogeneousComponent_mul_of_mem_degGe {n : ℕ} {f : MvPolynomial σ ℂ}
    (hf : f ∈ degGe n) (a : MvPolynomial σ ℂ) :
    homogeneousComponent n (a * f) = C (constantCoeff a) * homogeneousComponent n f := by
  have ha : a - C (constantCoeff a) ∈ degGe 1 := mem_degGe_one (by simp)
  have h := mul_mem_degGe ha hf
  rw [add_comm 1 n] at h
  have hz := homogeneousComponent_eq_zero_of_mem_degGe h
  rw [sub_mul, map_sub, homogeneousComponent_C_mul, sub_eq_zero] at hz
  exact hz

/-- When a homogeneous ideal has no terms below degree `n`, the degree-`n` component
of every equation in its extension along a renaming is a renamed degree-`n` equation
of the original ideal. The renaming need not be injective. -/
theorem exists_homogeneous_of_mem_map_rename {n : ℕ} (hI : Window.IsConeIdeal I)
    (hord : I ≤ degGe n) (ι : σ → τ) {F : MvPolynomial τ ℂ} (hF : F ∈ I.map (rename ι)) :
    ∃ f ∈ I, f.IsHomogeneous n ∧ homogeneousComponent n F = rename ι f := by
  have hmap : I.map (rename ι) ≤ degGe n :=
    Ideal.map_le_iff_le_comap.mpr fun _ hf =>
      algHom_mem_degGe (rename ι) (fun _ => by simp) (hord hf)
  induction hF using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f, hf, rfl⟩ := h
    exact ⟨_, hI f hf n, homogeneousComponent_isHomogeneous _ _,
      (rename_homogeneousComponent n f).symm⟩
  | zero => exact ⟨0, I.zero_mem, isHomogeneous_zero _ _ _, by rw [map_zero, map_zero]⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨f, hf, df, ef⟩ := hx
    obtain ⟨g, hg, dg, eg⟩ := hy
    exact ⟨f + g, I.add_mem hf hg, df.add dg, by rw [map_add, ef, eg, map_add]⟩
  | smul a x hx ih =>
    obtain ⟨f, hf, df, ef⟩ := ih
    refine ⟨C (constantCoeff a) * f, I.mul_mem_left _ hf, df.C_mul _, ?_⟩
    rw [smul_eq_mul, homogeneousComponent_mul_of_mem_degGe (hmap hx), ef, map_mul, rename_C]

/-- Restrict a polynomial on the product to the first factor by setting the second
block of variables to zero. -/
def restrictInl : MvPolynomial (σ ⊕ τ) ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval (Sum.elim X 0)

/-- Restrict a polynomial on the product to the second factor by setting the first
block of variables to zero. -/
def restrictInr : MvPolynomial (σ ⊕ τ) ℂ →ₐ[ℂ] MvPolynomial τ ℂ :=
  aeval (Sum.elim 0 X)

variable {Q : MvPolynomial (σ ⊕ τ) ℂ}

/-- If `Q` is homogeneous of weight `m` for a grading of the two sets of variables, so are its
two restrictions. In (6) of `gktt_weights.md`, both quadrics therefore have horizontal degree
one if their sum has horizontal degree one. -/
theorem isWeightedHomogeneous_restrict {M : Type*} [AddCommMonoid M]
    {w : σ → M} {v : τ → M} {m : M} (hw : IsWeightedHomogeneous (Sum.elim w v) Q m) :
    IsWeightedHomogeneous w (restrictInl Q) m ∧ IsWeightedHomogeneous v (restrictInr Q) m := by
  constructor
  · refine isWeightedHomogeneous_algHom restrictInl ?_ hw
    rintro (i | j) <;> rw [restrictInl, aeval_X]
    · exact isWeightedHomogeneous_X _ _ i
    · exact isWeightedHomogeneous_zero _ _ _
  · refine isWeightedHomogeneous_algHom restrictInr ?_ hw
    rintro (i | j) <;> rw [restrictInr, aeval_X]
    · exact isWeightedHomogeneous_zero _ _ _
    · exact isWeightedHomogeneous_X _ _ j

/-- Let `I` and `J` be cone ideals whose elements have no terms of degree less than two. Every
homogeneous quadratic polynomial `Q` in the product ideal is the sum of its two restrictions,
and these are homogeneous quadratic polynomials in `I` and in `J`. This is the step before (6)
in §4 of `gktt_weights.md`. -/
theorem prodIdeal_quadric_split (hI : Window.IsConeIdeal I) (hJ : Window.IsConeIdeal J)
    (hI₂ : I ≤ degGe 2) (hJ₂ : J ≤ degGe 2) (hQ : Q ∈ prodIdeal I J)
    (dQ : Q.IsHomogeneous 2) :
    Q = rename Sum.inl (restrictInl Q) + rename Sum.inr (restrictInr Q) ∧
    restrictInl Q ∈ I ∧ (restrictInl Q).IsHomogeneous 2 ∧
    restrictInr Q ∈ J ∧ (restrictInr Q).IsHomogeneous 2 := by
  obtain ⟨F, hF, G, hG, hFG⟩ := Submodule.mem_sup.mp hQ
  obtain ⟨f, hf, df, ef⟩ := exists_homogeneous_of_mem_map_rename hI hI₂ Sum.inl hF
  obtain ⟨g, hg, dg, eg⟩ := exists_homogeneous_of_mem_map_rename hJ hJ₂ Sum.inr hG
  have eq : Q = rename Sum.inl f + rename Sum.inr g := by
    rw [← homogeneousComponent_eq_self dQ, ← hFG, map_add, ef, eg]
  have left : restrictInl Q = f := by
    have hg₀ := constantCoeff_eq_zero_of_isWeightedHomogeneous dg (by decide)
    rw [eq, restrictInl, map_add, aeval_rename, aeval_rename, Sum.elim_comp_inl,
      Sum.elim_comp_inr, aeval_X_left_apply, aeval_zero, hg₀, map_zero, add_zero]
  have right : restrictInr Q = g := by
    have hf₀ := constantCoeff_eq_zero_of_isWeightedHomogeneous df (by decide)
    rw [eq, restrictInr, map_add, aeval_rename, aeval_rename, Sum.elim_comp_inl,
      Sum.elim_comp_inr, aeval_zero, hf₀, map_zero, aeval_X_left_apply, zero_add]
  rw [left, right]
  exact ⟨eq, hf, df, hg, dg⟩

/-- The polarization of a quadric of the product vanishes on a pair of vectors
from different factors, over any commutative `ℂ`-algebra. The vectors are arbitrary
in the spans of the cones. They need not lie on the cones. -/
theorem prodIdeal_quadric_mixed_polar_aeval {R : Type*} [CommRing R] [Algebra ℂ R]
    (hI : Window.IsConeIdeal I) (hJ : Window.IsConeIdeal J)
    (hI₂ : I ≤ degGe 2) (hJ₂ : J ≤ degGe 2) (hQ : Q ∈ prodIdeal I J)
    (dQ : Q.IsHomogeneous 2) (x : σ → R) (y : τ → R) :
    QuadraticMap.polar (fun z => aeval z Q) (Sum.elim x 0) (Sum.elim 0 y) = 0 := by
  obtain ⟨eq, _, df, _, dg⟩ := prodIdeal_quadric_split hI hJ hI₂ hJ₂ hQ dQ
  have val (u : σ → R) (v : τ → R) :
      aeval (Sum.elim u v) Q = aeval u (restrictInl Q) + aeval v (restrictInr Q) := by
    simpa only [map_add, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr] using
      congrArg (aeval (Sum.elim u v)) eq
  have hxy : Sum.elim x (0 : τ → R) + Sum.elim (0 : σ → R) y = Sum.elim x y := by
    funext i
    cases i <;> simp
  have hf₀ := constantCoeff_eq_zero_of_isWeightedHomogeneous df (by decide)
  have hg₀ := constantCoeff_eq_zero_of_isWeightedHomogeneous dg (by decide)
  rw [QuadraticMap.polar, hxy, val, val, val, aeval_zero, aeval_zero, hf₀, hg₀,
    map_zero, add_zero, zero_add, add_sub_cancel_left, sub_self]

/-- Over `ℂ`, the polarized quadratic equation of the scheme product has zero
mixed block in the direct sum of the two spans. -/
theorem prodIdeal_quadric_mixed_polar (hI : Window.IsConeIdeal I) (hJ : Window.IsConeIdeal J)
    (hI₂ : I ≤ degGe 2) (hJ₂ : J ≤ degGe 2) (hQ : Q ∈ prodIdeal I J)
    (dQ : Q.IsHomogeneous 2) (x : σ → ℂ) (y : τ → ℂ) :
    QuadraticMap.polar (fun z => eval z Q) (Sum.elim x 0) (Sum.elim 0 y) = 0 := by
  simpa only [aeval_eq_eval] using prodIdeal_quadric_mixed_polar_aeval hI hJ hI₂ hJ₂ hQ dQ x y

end

end UnionCorr.KTT
