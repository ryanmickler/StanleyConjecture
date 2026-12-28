import StanleyConj.GenKTTJetInitial
import StanleyConj.GenKTTJetCenter

/-!
# Universal finite point of a centered affine scheme

Let `I` be an ideal in the polynomial ring with variables `σ`. An `InfPoint` is a family on the
scheme defined by `I`, over a ℂ-algebra `R` with a residue map to ℂ, whose residue is the origin.
Suppose that the origin lies on the scheme. For each `n > 0` the quotient `CutRing I n` by `I`
and all polynomials of order at least `n` has such a family, the classes of the variables, and
the nth power of its residue kernel is zero.

`GenKTTInfMap.lean` uses these universal families to represent constructions over nilpotent
extensions of ℂ by polynomial substitutions. The application is the comparison at disjoint
supports in §2 of `notes/geometric_ktt/horn_separation.md`.
-/

noncomputable section
namespace UnionCorr.KTT
open MvPolynomial StairTC

variable {σ τ : Type} {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

/-- A family `x` over `R` on the scheme defined by `I` whose residue under `r` is the origin. The
kernel of `r` is not required to be nilpotent. -/
structure InfPoint (I : Ideal (MvPolynomial σ ℂ)) (r : R →ₐ[ℂ] ℂ) (x : σ → R) : Prop where
  /-- Every coordinate has residue zero. -/
  center : ∀ i, r (x i) = 0
  /-- The equations of the scheme hold as identities in `R`. -/
  vanishes : ∀ f ∈ I, aeval x f = 0

namespace InfPoint

variable {I : Ideal (MvPolynomial σ ℂ)} {r : R →ₐ[ℂ] ℂ} {s : S →ₐ[ℂ] ℂ} {x : σ → R}

/-- A map of algebras compatible with the two residue maps sends a family on the scheme to a
family on the same scheme, again with residue the origin. -/
theorem map (hx : InfPoint I r x) (g : R →ₐ[ℂ] S) (hg : s.comp g = r) :
    InfPoint I s (g ∘ x) where
  center i := (AlgHom.congr_fun hg _).trans (hx.center i)
  vanishes f hf := by
    have he : aeval (g ∘ x) = g.comp (aeval x) := by
      ext i
      simp
    rw [he,AlgHom.comp_apply,hx.vanishes _ hf,map_zero]

/-- The residue of the value of a polynomial at an infinitesimal family is its constant term. -/
theorem constant (hx : InfPoint I r x) (f : MvPolynomial σ ℂ) :
    r (aeval x f) = constantCoeff f := by
  have h : r.comp (aeval x) = aeval (0 : σ → ℂ) := by
    ext i
    simp [hx.center]
  simpa only [AlgHom.comp_apply,aeval_eq_eval,eval_zero] using AlgHom.congr_fun h f

/-- If every monomial of `f` has degree at least `n`, the value of `f` at an infinitesimal family
lies in the nth power of the residue kernel. -/
theorem order (hx : InfPoint I r x) (n : ℕ) {f : MvPolynomial σ ℂ} (hf : f ∈ degGe n) :
    aeval x f ∈ RingHom.ker r.toRingHom ^ n := by
  have he : (WGA.ptIdeal (0 : σ → ℂ)).map (aeval x) ≤ RingHom.ker r.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, RingHom.mem_ker]
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,hx.constant] using
      (show constantCoeff g = 0 from by simpa [WGA.mem_ptIdeal] using hg)
  rw [FilteredTrace.degGe_eq_origin_power] at hf
  have h := Ideal.pow_right_mono he n
  rw [← Ideal.map_pow] at h
  exact h (Ideal.mem_map_of_mem _ hf)

end InfPoint

/-- The coordinate ring of the nth infinitesimal neighborhood of the origin in the scheme defined
by `I`. It is the quotient of the polynomial ring by `I` and all polynomials whose monomials have
degree at least `n`. -/
abbrev CutRing (I : Ideal (MvPolynomial σ ℂ)) (n : ℕ) :=
  MvPolynomial σ ℂ ⧸ (I ⊔ degGe n)

namespace CutRing

variable {I : Ideal (MvPolynomial σ ℂ)} {n : ℕ}

/-- The residue map of `CutRing I n` for `n > 0`, given by evaluation at the origin. It is
defined when all polynomials in `I` have zero constant term, that is, when the origin lies on the
scheme. -/
def res (h : I ≤ degGe 1) (hn : 0 < n) : CutRing I n →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ _ (aeval (0 : σ → ℂ)) (by
    intro f hf
    rw [aeval_eq_eval,eval_zero]
    exact constantCoeff_of_mem_degGe_one ((sup_le h (degGe_mono hn)) hf))

/-- The residue of the class of `f` is the constant term of `f`. -/
@[simp] theorem res_mk (h : I ≤ degGe 1) (hn : 0 < n) (f : MvPolynomial σ ℂ) :
    res h hn (Ideal.Quotient.mk _ f) = constantCoeff f := by
  change aeval (0 : σ → ℂ) f = _
  rw [aeval_eq_eval,eval_zero]

/-- The nth power of the residue kernel of `CutRing I n` is zero. -/
theorem nil (h : I ≤ degGe 1) (hn : 0 < n) :
    RingHom.ker (res h hn).toRingHom ^ n = ⊥ := by
  let π := Ideal.Quotient.mk (I ⊔ degGe n)
  have he : RingHom.ker (res h hn).toRingHom ≤ (WGA.ptIdeal (0 : σ → ℂ)).map π := by
    intro x hx
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker] at hx
    apply Ideal.mem_map_of_mem
    rw [WGA.mem_ptIdeal, eval_zero, ← res_mk h hn]
    exact hx
  apply bot_unique
  refine (Ideal.pow_right_mono he n).trans ?_
  rw [← Ideal.map_pow, ← FilteredTrace.degGe_eq_origin_power]
  exact (Ideal.map_mono (show degGe n ≤ I ⊔ degGe n from le_sup_right)).trans_eq
    (Ideal.map_quotient_self _)

/-- The universal family over `CutRing I n`, the tuple of classes of the variables. -/
def vars (I : Ideal (MvPolynomial σ ℂ)) (n : ℕ) (i : σ) : CutRing I n :=
  Ideal.Quotient.mk _ (X i)

/-- The value of `f` at the universal family is the class of `f`. -/
theorem eval_vars (f : MvPolynomial σ ℂ) :
    aeval (vars I n) f = Ideal.Quotient.mk _ f := by
  have he : aeval (vars I n) = Ideal.Quotient.mkₐ ℂ (I ⊔ degGe n) :=
    MvPolynomial.algHom_ext fun i => by rw [aeval_X]; rfl
  rw [he]
  rfl

/-- The universal family is an infinitesimal family on the scheme defined by `I`. -/
theorem point (h : I ≤ degGe 1) (hn : 0 < n) : InfPoint I (res h hn) (vars I n) where
  center i := by simp [vars]
  vanishes f hf := by
    rw [eval_vars,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_left hf

end CutRing
end UnionCorr.KTT
