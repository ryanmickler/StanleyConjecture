import StanleyConj.HoneycombJoin
import StanleyConj.SmoothHornEtaleJet

/-!
# Étale splitting of union families over nilpotent thickenings

Let `R` be a commutative ℂ-algebra with a residue map `res : R →ₐ[ℂ] ℂ` whose kernel is
nilpotent. A family over `R` is a tuple of chart coordinates with values in `R`. This module
proves the single-chart steps used in `GenKTTArtinParts.lean` to split a family on the union
correspondence into two families with disjoint supports. This is the disjoint-support argument
after (2) in §2 of `notes/geometric_ktt/horn_separation.md`. The proof follows the tangent-vector
argument of `SmoothHornEtale.lean` for §3, Lemma 5 of `notes/stanley_8_5/smoothness_and_8_5.md`.

* `lift_pair` lifts a disjoint decomposition of the residue point to `R`. It uses that disjoint
  union is a formally étale map of charts.
* `union_base` and `split_chart` realize the family and its two parts over a reduced base of
  finite type.
* `specialize` checks equations at complex points of such a base and transfers them to `R`, where
  they hold as identities.

`R` is not assumed to be finite-dimensional or reduced.
-/

noncomputable section

namespace UnionCorr.KTT

open MvPolynomial Isospectral StanleySmooth StanleySmooth.Horn
open StanleySmooth.Horn.Etale (first second third cellEquiv)
open scoped TensorProduct

variable {R : Type} [CommRing R] [Algebra ℂ R]

namespace EtaleArtin

variable {A P D : Type} [CommRing A] [CommRing P] [CommRing D]
  [Algebra ℂ A] [Algebra ℂ P] [Algebra ℂ D]
variable {μ ν lam : YoungDiagram}
variable (res : R →ₐ[ℂ] ℂ) (hnil : IsNilpotent (RingHom.ker res.toRingHom))

/-- A complex algebra map to the ground field is split surjective. -/
private theorem res_surjective : Function.Surjective res :=
  fun c => ⟨algebraMap ℂ R c, res.commutes c⟩

include hnil in
/-- An element of `R` with nonzero residue is a unit, because the kernel of the residue map is
nilpotent. -/
theorem isUnit_of_res_ne_zero {t : R} (ht : res t ≠ 0) : IsUnit t := by
  apply hnil.isUnit_quotient_mk_iff.mp
  let e := Ideal.quotientKerAlgEquivOfSurjective (res_surjective res)
  exact (isUnit_map_iff e _).mp (isUnit_iff_ne_zero.mpr ht)

include hnil in
/-- Let `A` be a reduced ℂ-algebra of finite type, `a` a nonzerodivisor of `A`, `t` an element of
`A`, and `x` a family over `A`. Suppose that `x` takes a value in `S` at every complex point of
`A` where `a` and `t` are both nonzero. If `t` has nonzero residue at the `R`-point `g`, then
every polynomial vanishing on `S` vanishes at the specialized family `g ∘ x`, as an identity in
`R`. The residue of `a` may be zero. -/
theorem specialize {σ : Type} [Algebra.FiniteType ℂ A] [IsReduced A]
    {a t : A} (ha : IsSMulRegular A a) (g : A →ₐ[ℂ] R)
    (ht : res (g t) ≠ 0) {S : Set (σ → ℂ)} (x : σ → A)
    (h : ∀ p : A →ₐ[ℂ] ℂ, p a ≠ 0 → p t ≠ 0 → p ∘ x ∈ S) :
    vanishingIdeal ℂ S ≤ RingHom.ker (aeval (g ∘ x)).toRingHom := by
  intro f hf
  have hz : a * (t * aeval x f) = 0 := by
    apply eq_zero_of_algHom_eval_zero (K := ℂ)
    intro p
    rw [map_mul, map_mul]
    by_cases h₁ : p a = 0
    · rw [h₁, zero_mul]
    by_cases h₂ : p t = 0
    · rw [h₂, zero_mul, mul_zero]
    have he : p (aeval x f) = 0 := by
      change (p.comp (aeval x)) f = 0
      rw [comp_aeval]
      exact mem_vanishingIdeal_iff.mp hf _ (h p h₁ h₂)
    rw [he, mul_zero, mul_zero]
  have ht' : t * aeval x f = 0 := ha (hz.trans (mul_zero a).symm)
  have hc := congrArg g ht'
  rw [map_mul, map_zero] at hc
  have hd := (isUnit_of_res_ne_zero res hnil ht).mul_left_cancel (hc.trans (mul_zero (g t)).symm)
  change (g.comp (aeval x)) f = 0 at hd
  rw [comp_aeval] at hd
  exact hd

/-- Every family `v` over `R` that satisfies the equations of `unionIdeal` is the specialization,
by a map `g`, of a family `u` over a reduced ℂ-algebra `B` of finite type. The family `u`
satisfies the chart equations of the three diagrams. At every complex point of `B` where the
nonzerodivisor `a` is nonzero, `u` is a point of `unionSet`, that is, two disjoint schemes and
their union. In the proof `B` is the coordinate ring of the reduced union correspondence in the
chart and `a` is the class of the graph determinant. `R` can be any commutative ℂ-algebra, and no
residue map is used. -/
theorem union_base (hs : lam.size = μ.size + ν.size)
    {v : TVar μ ν lam → R} (hv : unionIdeal μ ν lam ≤ RingHom.ker (aeval v).toRingHom) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (_ : Algebra.FiniteType ℂ B)
      (_ : IsReduced B) (a : B) (g : B →ₐ[ℂ] R) (u : TVar μ ν lam → B),
      IsSMulRegular B a ∧ IsChartPoint μ (first u) ∧ IsChartPoint ν (second u) ∧
      IsChartPoint lam (third u) ∧ g ∘ u = v ∧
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
    Etale.regular_on_graph (S := unionSet μ ν lam) fun _ hw => ((mem_unionSet_iff_graph e).mp hw).2
  have hc : I ≤ RingHom.ker (aeval u).toRingHom := by
    rw [show aeval u = q from (aeval_unique q).symm]
    intro f hf
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
  obtain ⟨h₁, h₂, h₃⟩ := Etale.charts hc
  let g := Ideal.Quotient.liftₐ I (aeval v) (fun _ hf => hv hf)
  have hg : g.comp q = aeval v := Ideal.Quotient.liftₐ_comp _ _ _
  refine ⟨B, inferInstance, inferInstance, inferInstance,
    (Ideal.isRadical_iff_quotient_reduced I).mp hi, a, g, u, ha, h₁, h₂, h₃, ?_, ?_⟩
  · funext i
    change (g.comp q) (X i) = _
    rw [hg, aeval_X]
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

/-- Let `D` be étale over `P`, and let `r : P → A` be a map to a reduced ℂ-algebra of finite
type. Compatible `R`-points of `A` and `D` come from one `R`-point of a reduced ℂ-algebra `B` of
finite type, the tensor product `A ⊗[P] D`. A nonzerodivisor `a` of `A` remains a nonzerodivisor
in `B`, because `B` is flat over `A`. -/
private theorem extend [Algebra.FiniteType ℂ A] [IsReduced A]
    (r : P →ₐ[ℂ] A) (d : P →ₐ[ℂ] D)
    (he : letI := d.toRingHom.toAlgebra; Algebra.Etale P D)
    (a : A) (ha : IsSMulRegular A a)
    (g : A →ₐ[ℂ] R) (f : D →ₐ[ℂ] R)
    (h : f.comp d = g.comp r) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (_ : Algebra.FiniteType ℂ B)
      (_ : IsReduced B) (j : A →ₐ[ℂ] B) (k : D →ₐ[ℂ] B) (u : B →ₐ[ℂ] R),
      IsSMulRegular B (j a) ∧ k.comp d = j.comp r ∧ u.comp j = g ∧ u.comp k = f := by
  let : Algebra P D := d.toRingHom.toAlgebra
  let : IsScalarTower ℂ P D := IsScalarTower.of_algHom d
  let : Algebra P A := r.toRingHom.toAlgebra
  let : IsScalarTower ℂ P A := IsScalarTower.of_algHom r
  let : Algebra.Etale P D := he
  let B := A ⊗[P] D
  let : Algebra.Etale A B := inferInstanceAs (Algebra.Etale A (A ⊗[P] D))
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  let : IsReduced B := Etale.reduced_of_etale (A := A)
  let : Algebra.FiniteType ℂ B := Algebra.FiniteType.trans (S := A)
    inferInstance (Algebra.FiniteType.of_finitePresentation (R := A) (A := B))
  let j : A →ₐ[ℂ] B := (Algebra.TensorProduct.includeLeft (R := P) (S := P) (B := D)).restrictScalars ℂ
  let k : D →ₐ[ℂ] B := (Algebra.TensorProduct.includeRight (R := P) (A := A)).restrictScalars ℂ
  let : Algebra P R := (g.comp r).toRingHom.toAlgebra
  let : IsScalarTower ℂ P R := IsScalarTower.of_algHom (g.comp r)
  let g' : A →ₐ[P] R := { g.toRingHom with commutes' := fun _ => rfl }
  let f' : D →ₐ[P] R :=
    { f.toRingHom with commutes' := fun x => DFunLike.congr_fun h x }
  let u : B →ₐ[P] R :=
    Algebra.TensorProduct.lift g' f' fun _ _ => Commute.all _ _
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, j, k,
    u.restrictScalars ℂ, IsSMulRegular.of_flat (S := B) ha, ?_, ?_, ?_⟩
  · ext x
    change Algebra.TensorProduct.includeRight (R := P) (A := A) (algebraMap P D x) =
      Algebra.TensorProduct.includeLeft (R := P) (S := P) (B := D) (algebraMap P A x)
    rw [AlgHom.commutes, AlgHom.commutes]
  · exact congrArg (AlgHom.restrictScalars ℂ)
      (show u.comp Algebra.TensorProduct.includeLeft = g' from
        Algebra.TensorProduct.lift_comp_includeLeft _ _ _)
  · exact congrArg (AlgHom.restrictScalars ℂ)
      (show u.comp Algebra.TensorProduct.includeRight = f' from
        Algebra.TensorProduct.lift_comp_includeRight' _ _ _)

include hnil in
/-- Let `D` be formally étale over `P`, and let `p` be an `R`-point of `P`. A complex point `f₀`
of `D` over the residue of `p` lifts to an `R`-point of `D` over `p`. Only the existence of the
lift is stated here. -/
private theorem lift_residue (d : P →ₐ[ℂ] D)
    (he : letI := d.toRingHom.toAlgebra; Algebra.FormallyEtale P D)
    (p : P →ₐ[ℂ] R) (f₀ : D →ₐ[ℂ] ℂ) (h : f₀.comp d = res.comp p) :
    ∃ f : D →ₐ[ℂ] R, f.comp d = p ∧ res.comp f = f₀ := by
  let : Algebra P D := d.toRingHom.toAlgebra
  let : IsScalarTower ℂ P D := IsScalarTower.of_algHom d
  let : Algebra.FormallyEtale P D := he
  let : Algebra P R := p.toRingHom.toAlgebra
  let : IsScalarTower ℂ P R := IsScalarTower.of_algHom p
  let : Algebra P ℂ := (res.comp p).toRingHom.toAlgebra
  let π : R →ₐ[P] ℂ := { res.toRingHom with commutes' := fun _ => rfl }
  let F₀ : D →ₐ[P] ℂ := { f₀.toRingHom with commutes' := fun a => AlgHom.congr_fun h a }
  have hπ : Function.Surjective π := res_surjective res
  let F := Algebra.FormallySmooth.liftOfSurjective F₀ π hπ hnil
  exact ⟨F.restrictScalars ℂ, AlgHom.ext fun a => F.commutes a,
    AlgHom.ext fun x => Algebra.FormallySmooth.liftOfSurjective_apply F₀ π hπ hnil x⟩

include hnil in
/-- Let `p` be a family over `R` in the chart of `lam` whose residue is the disjoint union of the
complex chart points `x` and `y`. Then `p` is the disjoint union of two families over `R` with
residues `x` and `y`. The pair is given as an `R`-point `f` of `DisjointUnionChart e`, the open
set of disjoint pairs whose union lies in the chart of `lam`. The kernel of the residue map is
nilpotent and may be zero. -/
theorem lift_pair (e : Cell lam ≃ Cell μ ⊕ Cell ν)
    (p : ChartRing lam →ₐ[ℂ] R) (x : ChartVar μ → ℂ) (y : ChartVar ν → ℂ)
    (h : Sum.elim x (Sum.elim y (chartHomEquiv lam (res.comp p)).val) ∈ unionSet μ ν lam) :
    ∃ f : DisjointUnionChart e →ₐ[ℂ] R, f.comp (disjointUnionChartHom e) = p ∧
      (chartHomEquiv μ ((res.comp f).comp (Etale.left e))).val = x ∧
      (chartHomEquiv ν ((res.comp f).comp (Etale.right e))).val = y := by
  let p₁ := (chartHomEquiv μ).symm ⟨x, h.1⟩
  let p₂ := (chartHomEquiv ν).symm ⟨y, h.2.1⟩
  have hx : (chartHomEquiv μ p₁).val = x := congrArg Subtype.val ((chartHomEquiv μ).apply_symm_apply _)
  have hy : (chartHomEquiv ν p₂).val = y := congrArg Subtype.val ((chartHomEquiv ν).apply_symm_apply _)
  have h₁ : (chartFamilyEquiv μ p₁).val = pointIdeal μ x := congrArg (pointIdeal μ) hx
  have h₂ : (chartFamilyEquiv ν p₂).val = pointIdeal ν y := congrArg (pointIdeal ν) hy
  obtain ⟨f₀, hf₀, hpair⟩ := exists_disjointUnionChart_of_eq_inf e p₁ p₂ (res.comp p)
    (by rw [h₁, h₂]; exact Ideal.isCoprime_iff_sup_eq.mpr h.2.2.2.1)
    (by rw [h₁, h₂]; exact h.2.2.2.2)
  obtain ⟨f, hf, hreduce⟩ := lift_residue res hnil (disjointUnionChartHom e)
    (disjointUnionChart_formallyEtale e) p f₀ hf₀
  have hx' : f₀.comp (Etale.left e) = p₁ := (chartFamilyEquiv μ).injective
    (Subtype.ext (congrArg Prod.fst hpair))
  have hy' : f₀.comp (Etale.right e) = p₂ := (chartFamilyEquiv ν).injective
    (Subtype.ext (congrArg Prod.snd hpair))
  exact ⟨f, hf, by rw [hreduce, hx', hx], by rw [hreduce, hy', hy]⟩

/-- An `R`-point of `DisjointUnionChart e` gives two chart families with comaximal ideals and a
third family whose ideal is their intersection, as an equality of ideals over `R`. -/
private theorem joined_of_chart (e : Cell lam ≃ Cell μ ⊕ Cell ν)
    (p : DisjointUnionChart e →ₐ[ℂ] R) :
    Honeycomb.Joined (chartHomEquiv μ (p.comp (Etale.left e))).val
      (chartHomEquiv ν (p.comp (Etale.right e))).val
      (chartHomEquiv lam (p.comp (disjointUnionChartHom e))).val :=
  ⟨(chartHomEquiv μ _).property, (chartHomEquiv ν _).property, (chartHomEquiv lam _).property,
    isCoprime_disjointUnionFactors e p, chartFamilyEquiv_comp_disjointUnionChartHom e p⟩

include hnil in
/-- Let `z` be a family in the chart of `lam` over a reduced ℂ-algebra `A` of finite type, and
let `g` be an `R`-point of `A`. Suppose that the residue of `g ∘ z` is the disjoint union of the
complex points `x` and `y`. After a base change `j : A → B` the family `z` is the disjoint union
of two families `l` and `r`. This is an equality of ideals over `B`, so it holds after every
further base change. The point `g` extends to an `R`-point `u` of `B` at which `l` and `r` have
residues `x` and `y`. The ring `B` is again reduced and of finite type, and the nonzerodivisor
`a` remains a nonzerodivisor in `B`. -/
theorem split_chart [Algebra.FiniteType ℂ A] [IsReduced A]
    (hs : lam.size = μ.size + ν.size) {a : A} (ha : IsSMulRegular A a)
    (g : A →ₐ[ℂ] R) (z : ChartVar lam → A)
    (hz : IsChartPoint lam z) (x : ChartVar μ → ℂ) (y : ChartVar ν → ℂ)
    (h : Sum.elim x (Sum.elim y (res ∘ g ∘ z)) ∈ unionSet μ ν lam) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (_ : Algebra.FiniteType ℂ B)
      (_ : IsReduced B) (j : A →ₐ[ℂ] B) (u : B →ₐ[ℂ] R)
      (l : ChartVar μ → B) (r : ChartVar ν → B),
      IsSMulRegular B (j a) ∧ u.comp j = g ∧ res ∘ u ∘ l = x ∧ res ∘ u ∘ r = y ∧
      Honeycomb.Joined l r (j ∘ z) := by
  let e := cellEquiv hs
  let t := (chartHomEquiv lam).symm ⟨z, hz⟩
  have ht : (chartHomEquiv lam t).val = z :=
    congrArg Subtype.val ((chartHomEquiv lam).apply_symm_apply _)
  obtain ⟨f, hf, hx, hy⟩ := lift_pair res hnil e (g.comp t) x y (by
    change Sum.elim x (Sum.elim y (res ∘ g ∘ (chartHomEquiv lam t).val)) ∈ _
    rw [ht]
    exact h)
  obtain ⟨B, i₁, i₂, i₃, i₄, j, k, u, hj, hk, hg, hu⟩ :=
    extend t (disjointUnionChartHom e) (disjointUnionChart_etale e) a ha g f hf
  have hjoin := joined_of_chart e k
  rw [hk] at hjoin
  rw [← ht]
  rw [← hu] at hx hy
  exact ⟨B, i₁, i₂, i₃, i₄, j, u, _, _, hj, hg, hx, hy, hjoin⟩

end EtaleArtin

end UnionCorr.KTT
