import StanleyConj.SmoothHornEtaleBase
import StanleyConj.SmoothUnionGraph

/-!
# Dual numbers on the union correspondence

For the binary splitting argument in §3, Lemma 5 of
`notes/smoothness_horn_resolvent.md` (11 December 2026), we use a dual number
point over an arbitrary point of the reduced union correspondence.
Regularity of the disjoint graph determinant allows specialization even
when that determinant vanishes at the chosen point.
-/

open MvPolynomial
namespace UnionCorr.StanleySmooth.Horn.Etale
open WGA
noncomputable section

variable {σ : Type} [Fintype σ] {A : Type} [CommRing A] [Algebra ℂ A]
variable {μ ν lam : YoungDiagram}

/-- Evaluation of polynomials at a point and its tangent vector in the
dual numbers, with the same directional derivative used in `WGA.tanAt`. -/
def jet (z v : σ → ℂ) : MvPolynomial σ ℂ →ₐ[ℂ] DualNumber ℂ where
  toFun f := TrivSqZeroExt.inl (eval z f) + TrivSqZeroExt.inr (derivAt z f v)
  map_zero' := by simp
  map_one' := by simp [derivAt_apply]
  map_add' f g := by simp [add_add_add_comm, add_smul]
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · simp
    · rw [DualNumber.snd_mul]
      simp [derivAt_mul, mul_comm]
  commutes' a := by
    change TrivSqZeroExt.inl (eval z (C a)) + TrivSqZeroExt.inr (derivAt z (C a) v) =
      TrivSqZeroExt.inl a
    simp [derivAt_apply]

/-- A chart variable evaluates to its point coordinate plus its velocity
times the dual number generator. -/
theorem jet_X (z v : σ → ℂ) (i : σ) :
    jet z v (X i) = TrivSqZeroExt.inl (z i) + TrivSqZeroExt.inr (v i) := by
  have h : derivAt z (X i) v = v i := by
    simpa [derivAt_apply] using derivAt_X_sub_C z i v
  change TrivSqZeroExt.inl (eval z (X i : MvPolynomial σ ℂ)) +
    TrivSqZeroExt.inr (derivAt z (X i) v) = _
  rw [h, eval_X]

/-- The two projections of any dual number tuple give the point and
velocity used by its polynomial evaluation. -/
theorem aeval_jet (x : σ → DualNumber ℂ) :
    aeval (R := ℂ) x = jet (residue ∘ x) (TrivSqZeroExt.snd ∘ x) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [aeval_X, jet_X]
  exact (TrivSqZeroExt.inl_fst_add_inr_snd_eq (x i)).symm

/-- A tuple on a reduced finite type base may be tested on complex
points where a regular base function and one further function are
nonzero. If the latter is nonzero at a given dual number point, that
point then satisfies all the equations of the tested locus to first order. -/
theorem specialize [Algebra.FiniteType ℂ A] [IsReduced A]
    {a t : A} (ha : IsSMulRegular A a) (g : A →ₐ[ℂ] DualNumber ℂ)
    (ht : residue (g t) ≠ 0) {S : Set (σ → ℂ)} (x : σ → A)
    (h : ∀ p : A →ₐ[ℂ] ℂ, p a ≠ 0 → p t ≠ 0 → p ∘ x ∈ S) :
    residue ∘ g ∘ x ∈ zeroLocus ℂ (vanishingIdeal ℂ S) ∧
      TrivSqZeroExt.snd ∘ g ∘ x ∈ tanAt (vanishingIdeal ℂ S) (residue ∘ g ∘ x) := by
  have he (f : MvPolynomial σ ℂ) (hf : f ∈ vanishingIdeal ℂ S) :
      jet (residue ∘ g ∘ x) (TrivSqZeroExt.snd ∘ g ∘ x) f = 0 := by
    have hz : a * (t * aeval x f) = 0 := by
      apply eq_zero_of_algHom_eval_zero (K := ℂ)
      intro p
      rw [map_mul, map_mul]
      by_cases h₁ : p a = 0
      · rw [h₁, zero_mul]
      by_cases h₂ : p t = 0
      · rw [h₂, zero_mul, mul_zero]
      have he := mem_vanishingIdeal_iff.mp hf _ (h p h₁ h₂)
      have he' : p (aeval x f) = 0 := by
        change (p.comp (aeval x)) f = 0
        rw [comp_aeval]
        exact he
      rw [he', mul_zero, mul_zero]
    have ht' : t * aeval x f = 0 := ha (hz.trans (mul_zero a).symm)
    have hc := congrArg g ht'
    rw [map_mul, map_zero] at hc
    have hu : IsUnit (g t) := by
      exact TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr ht)
    have hd := hu.mul_left_cancel (hc.trans (mul_zero (g t)).symm)
    change (g.comp (aeval x)) f = 0 at hd
    rw [comp_aeval, aeval_jet] at hd
    exact hd
  constructor
  · intro f hf
    have hh := congrArg TrivSqZeroExt.fst (he f hf)
    simpa [jet, aeval_eq_eval] using hh
  · rw [mem_tanAt]
    intro f hf
    have hh := congrArg TrivSqZeroExt.snd (he f hf)
    simpa [jet] using hh

/-- The first chart tuple of a triple over an arbitrary affine base. -/
abbrev first {B : Type} (u : TVar μ ν lam → B) : ChartVar μ → B := u ∘ Sum.inl

/-- The second chart tuple of a triple over an arbitrary affine base. -/
abbrev second {B : Type} (u : TVar μ ν lam → B) : ChartVar ν → B := u ∘ Sum.inr ∘ Sum.inl

/-- The output chart tuple of a triple over an arbitrary affine base. -/
abbrev third {B : Type} (u : TVar μ ν lam → B) : ChartVar lam → B := u ∘ Sum.inr ∘ Sum.inr

omit [Fintype σ] in
/-- In the coordinate ring of a reduced affine locus, a polynomial
nonzero on its defining set acts injectively. -/
theorem regular_on_graph {S : Set (σ → ℂ)} {f : MvPolynomial σ ℂ}
    (h : ∀ z ∈ S, eval z f ≠ 0) :
    IsSMulRegular (MvPolynomial σ ℂ ⧸ vanishingIdeal ℂ S)
      (Ideal.Quotient.mk (vanishingIdeal ℂ S) f) := by
  intro x y hxy
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [smul_eq_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at hxy
  rw [Ideal.Quotient.eq, mem_vanishingIdeal_iff]
  intro z hz
  have he := mem_vanishingIdeal_iff.mp hxy z hz
  rw [map_mul, aeval_eq_eval] at he
  exact (mul_eq_zero.mp he).resolve_left (h _ hz)

/-- The three universal quotient tuples satisfy their chart relations
already over the coordinate ring of the reduced union. -/
theorem charts {u : TVar μ ν lam → A}
    (h : unionIdeal μ ν lam ≤ RingHom.ker (aeval u).toRingHom) :
    IsChartPoint μ (first u) ∧ IsChartPoint ν (second u) ∧ IsChartPoint lam (third u) := by
  have hc := (chartIdealT_le_unionIdeal μ ν lam).trans h
  rw [chartIdealT, sup_le_iff, sup_le_iff, Ideal.map_le_iff_le_comap,
    Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap] at hc
  have hh {ρ : YoungDiagram} {i : ChartVar ρ → TVar μ ν lam}
      (hi : chartIdeal ρ ≤ (RingHom.ker (aeval u).toRingHom).comap (rename i)) :
      IsChartPoint ρ (u ∘ i) := by
    apply (chartIdeal_le_ker_aeval _).mp
    intro f hf
    have he : aeval u (rename i f) = 0 := hi hf
    rw [aeval_rename] at he
    exact he
  exact ⟨hh hc.1.1, hh hc.1.2, hh hc.2⟩

/-- The reduced union chart has a regular graph determinant, and its
universal triple specializes to any prescribed tangent vector over the
dual numbers. On the determinant open every complex point is disjoint. -/
theorem union_base (hs : lam.size = μ.size + ν.size)
    {z v : TVar μ ν lam → ℂ} (hz : z ∈ zeroLocus ℂ (unionIdeal μ ν lam))
    (hv : v ∈ tanAt (unionIdeal μ ν lam) z) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (_ : Algebra.FiniteType ℂ B)
      (_ : IsReduced B) (a : B) (g : B →ₐ[ℂ] DualNumber ℂ) (u : TVar μ ν lam → B),
      IsSMulRegular B a ∧ IsChartPoint μ (first u) ∧ IsChartPoint ν (second u) ∧
      IsChartPoint lam (third u) ∧ residue ∘ g ∘ u = z ∧ TrivSqZeroExt.snd ∘ g ∘ u = v ∧
      ∀ p : B →ₐ[ℂ] ℂ, p a ≠ 0 → p ∘ u ∈ unionSet μ ν lam := by
  let e := cellEquiv hs
  let I := unionIdeal μ ν lam
  let B := MvPolynomial (TVar μ ν lam) ℂ ⧸ I
  let q := Ideal.Quotient.mkₐ ℂ I
  let u := q ∘ X
  let a := q (UnionDim.detPT e)
  have hi : I.IsRadical := by
    intro f hf
    obtain ⟨n, hn⟩ := hf
    apply mem_vanishingIdeal_iff.mpr
    intro w hw
    have he := mem_vanishingIdeal_iff.mp hn w hw
    rw [map_pow] at he
    exact (IsNilpotent.eq_zero ⟨n, he⟩)
  have ha : IsSMulRegular B a :=
    regular_on_graph (S := unionSet μ ν lam) fun _ hw => ((mem_unionSet_iff_graph e).mp hw).2
  have hc : I ≤ RingHom.ker (aeval u).toRingHom := by
    rw [show aeval u = q from (aeval_unique q).symm]
    intro f hf
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
  obtain ⟨h₁, h₂, h₃⟩ := charts hc
  have hh (f : MvPolynomial (TVar μ ν lam) ℂ) (hf : f ∈ I) : jet z v f = 0 := by
    change TrivSqZeroExt.inl (eval z f) + TrivSqZeroExt.inr (derivAt z f v) = _
    rw [show eval z f = 0 from hz f hf, mem_tanAt.mp hv f hf]
    simp
  let g := Ideal.Quotient.liftₐ I (jet z v) hh
  have hg : g.comp q = jet z v := Ideal.Quotient.liftₐ_comp _ _ _
  refine ⟨B, inferInstance, inferInstance, inferInstance,
    (Ideal.isRadical_iff_quotient_reduced I).mp hi,
    a, g, u, ha, h₁, h₂, h₃, ?_, ?_, ?_⟩
  · funext i
    change residue ((g.comp q) (X i)) = _
    rw [hg, jet_X]
    simp [residue]
  · funext i
    change TrivSqZeroExt.snd ((g.comp q) (X i)) = _
    rw [hg, jet_X]
    simp
  · intro p hne
    have he : aeval (p ∘ u) = p.comp q := (aeval_unique (p.comp q)).symm
    apply (mem_unionSet_iff_graph e).mpr
    constructor
    · intro f hf
      rw [he, AlgHom.comp_apply]
      have hzq : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (graphIdeal_le_unionIdeal e hf)
      rw [hzq, map_zero]
    · rw [← aeval_eq_eval, he]
      exact hne

end
end UnionCorr.StanleySmooth.Horn.Etale
