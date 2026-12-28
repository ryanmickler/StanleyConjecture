import StanleyConj.GenKTTInfPoint

/-!
# Linearizing a construction on infinitesimal families

Let `I` and `J` be ideals in two polynomial rings. An `InfMap I J` assigns to each infinitesimal
family on the scheme of `I` an infinitesimal family on the scheme of `J`, over every ℂ-algebra
whose residue map has nilpotent kernel, compatibly with base change. For each `n > 0` such a map
is given by a polynomial substitution (`InfMap.lift`), which computes it on every family over an
algebra whose residue kernel has nth power zero (`InfMap.evaluate`).

`GenKTTInfLinear.lean` takes the linear part of these substitutions and proves that it acts on
tangent cones. The application is joining and splitting at disjoint supports in §2 of
`notes/geometric_ktt/horn_separation.md`. The numbers of variables for `I` and `J` may differ,
and need not equal the tangent dimensions of the schemes.
-/

noncomputable section
namespace UnionCorr.KTT
open MvPolynomial StairTC

variable {σ τ R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
  {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)}
  {r : R →ₐ[ℂ] ℂ} {s : S →ₐ[ℂ] ℂ} {x : σ → R} {y : τ → R}

/-- A map from infinitesimal families on the scheme of `I` to infinitesimal families on the
scheme of `J`. It is given by a relation between tuples. Over every ℂ-algebra with nilpotent
residue kernel the relation assigns a unique family on `J` to each family on `I`, and it is
preserved by maps of algebras. -/
structure InfMap (I : Ideal (MvPolynomial σ ℂ)) (J : Ideal (MvPolynomial τ ℂ)) where
  /-- The relation between an input tuple and an output tuple. -/
  graph : ∀ {R : Type} [CommRing R] [Algebra ℂ R], (σ → R) → (τ → R) → Prop
  /-- Over an algebra with nilpotent residue kernel, each family on `I` is related to a unique
  family on `J`. -/
  existsUnique : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (r : R →ₐ[ℂ] ℂ),
    IsNilpotent (RingHom.ker r.toRingHom) → ∀ x, InfPoint I r x →
      ∃! y, InfPoint J r y ∧ graph x y
  /-- The relation is preserved by every map of ℂ-algebras. -/
  change : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    {x : σ → R} {y : τ → R}, graph x y → ∀ g : R →ₐ[ℂ] S, graph (g ∘ x) (g ∘ y)

namespace InfMap
variable (D : InfMap I J)

/-- Suppose that all polynomials in `I` have zero constant term, and let `n > 0`. The map sends
the universal family over `CutRing I n` to the classes of a tuple `F` of polynomials with zero
constant terms. Substituting `F` sends every element of `J` into the sum of `I` and the ideal of
polynomials of order at least `n`. -/
theorem lift (h : I ≤ degGe 1) {n : ℕ} (hn : 0 < n) :
    ∃ F : τ → MvPolynomial σ ℂ, (∀ i, constantCoeff (F i) = 0) ∧
      InfPoint J (CutRing.res h hn) (Ideal.Quotient.mk (I ⊔ degGe n) ∘ F) ∧
      D.graph (CutRing.vars I n) (Ideal.Quotient.mk (I ⊔ degGe n) ∘ F) ∧
      ∀ f ∈ J, aeval F f ∈ I ⊔ degGe n := by
  obtain ⟨u,⟨hu,hg⟩,_⟩ := D.existsUnique _ ⟨n,CutRing.nil h hn⟩ _ (CutRing.point h hn)
  choose F hF using fun i => Ideal.Quotient.mk_surjective (u i)
  have he : Ideal.Quotient.mk (I ⊔ degGe n) ∘ F = u := funext hF
  refine ⟨F,fun i => ?_,by rwa [he],by rwa [he],fun f hf => ?_⟩
  · rw [← CutRing.res_mk h hn, hF, hu.center]
  have hh : (Ideal.Quotient.mkₐ ℂ (I ⊔ degGe n)).comp (aeval F) = aeval u := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    exact hF i
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact (AlgHom.congr_fun hh f).trans (hu.vanishes f hf)

/-- Let the classes of the polynomials `F` be the value of the map on the universal family over
`CutRing I n`, as in `InfMap.lift`. If the residue kernel of `R` has nth power zero and the map
sends the family `x` over `R` to `y`, then the value of `F i` at `x` is `y i`. -/
theorem evaluate (h : I ≤ degGe 1) {n : ℕ} (hn : 0 < n)
    {F : τ → MvPolynomial σ ℂ}
    (hg : D.graph (CutRing.vars I n) (Ideal.Quotient.mk (I ⊔ degGe n) ∘ F))
    (hp : InfPoint J (CutRing.res h hn) (Ideal.Quotient.mk (I ⊔ degGe n) ∘ F))
    (hr : RingHom.ker r.toRingHom ^ n = ⊥) (hx : InfPoint I r x)
    (hy : InfPoint J r y) (hxy : D.graph x y) (i : τ) :
    aeval x (F i) = y i := by
  have he : I ⊔ degGe n ≤ RingHom.ker (aeval x).toRingHom := by
    apply sup_le
    · exact fun f hf => RingHom.mem_ker.mpr (hx.vanishes f hf)
    intro f hf
    apply RingHom.mem_ker.mpr
    have hv := hx.order n hf
    rwa [hr,Ideal.mem_bot] at hv
  let g : CutRing I n →ₐ[ℂ] R :=
    Ideal.Quotient.liftₐ _ (aeval x) (fun _ hf => RingHom.mem_ker.mp (he hf))
  have hgv : g ∘ CutRing.vars I n = x := funext fun j => aeval_X x j
  have hh := D.change hg g
  rw [hgv] at hh
  have hr' : r.comp g = CutRing.res h hn := by
    apply AlgHom.ext
    intro t
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective t
    rw [CutRing.res_mk]
    exact hx.constant f
  have hz := (D.existsUnique r ⟨n,hr⟩ x hx).unique
    (y₁ := g ∘ Ideal.Quotient.mk (I ⊔ degGe n) ∘ F) (y₂ := y)
  exact congrFun (hz ⟨hp.map g hr',hh⟩ ⟨hy,hxy⟩) i

end InfMap
end UnionCorr.KTT
