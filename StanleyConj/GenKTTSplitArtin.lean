import StanleyConj.HoneycombJoin
import StanleyConj.SmoothHornEtale

/-!
# Splitting one chart over a nilpotent thickening

Let `Z` be a family over `R` in one Hilbert chart, where the residue map `R → ℂ` has nilpotent
kernel. Given an ordered decomposition of the residue point of `Z` into two disjoint schemes,
`split_artin` lifts it to a unique ordered pair of chart families over `R`. The ideals of the two
families are comaximal and their intersection is the ideal of `Z`, as ideals over `R`. The proof
uses that the chart of disjoint pairs is formally étale over the chart of their union.

This is part of the disjoint-support argument after (2) in §2 of
`notes/geometric_ktt/horn_separation.md`. `GenKTTArtinUnique.lean` uses the uniqueness to compare
two splittings of the same family. The equations of the union correspondence do not enter here.
They are treated in `GenKTTArtinParts.lean`.
-/

noncomputable section
namespace UnionCorr.KTT

open Isospectral StanleySmooth StanleySmooth.Horn

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- Let `D` be formally étale over `A`, and let `t` be an `R`-point of `A`. When the residue map
has nilpotent kernel, a complex point `f₀` of `D` over the residue of `t` lifts to a unique
`R`-point of `D` over `t`. Formal smoothness gives existence and formal unramifiedness gives
uniqueness. -/
private theorem lift_etale_point {A D : Type} [CommRing A] [CommRing D]
    [Algebra ℂ A] [Algebra ℂ D] (d : A →ₐ[ℂ] D)
    (he : letI := d.toRingHom.toAlgebra; Algebra.FormallyEtale A D)
    (res : R →ₐ[ℂ] ℂ) (hnil : IsNilpotent (RingHom.ker res))
    (t : A →ₐ[ℂ] R) (f₀ : D →ₐ[ℂ] ℂ) (h : f₀.comp d = res.comp t) :
    ∃! f : D →ₐ[ℂ] R, f.comp d = t ∧ res.comp f = f₀ := by
  let : Algebra A D := d.toRingHom.toAlgebra
  let : IsScalarTower ℂ A D := IsScalarTower.of_algHom d
  let : Algebra A R := t.toRingHom.toAlgebra
  let : IsScalarTower ℂ A R := IsScalarTower.of_algHom t
  let : Algebra A ℂ := (res.comp t).toRingHom.toAlgebra
  let : Algebra.FormallyEtale A D := he
  let r : R →ₐ[A] ℂ := { res.toRingHom with commutes' := fun _ => rfl }
  let g : D →ₐ[A] ℂ := { f₀.toRingHom with commutes' := fun a => AlgHom.congr_fun h a }
  have hr : Function.Surjective r := fun c => ⟨algebraMap ℂ R c, res.commutes c⟩
  let F := Algebra.FormallySmooth.liftOfSurjective g r hr hnil
  have hF (x : D) : res (F x) = f₀ x :=
    Algebra.FormallySmooth.liftOfSurjective_apply g r hr hnil x
  refine ⟨F.restrictScalars ℂ, ⟨AlgHom.ext fun a => F.commutes a, AlgHom.ext hF⟩, ?_⟩
  rintro f ⟨hf, hf₀⟩
  let G : D →ₐ[A] R := { f.toRingHom with commutes' := fun a => AlgHom.congr_fun hf a }
  have hGF : G = F := Algebra.FormallyUnramified.ext' res.toRingHom hnil G F
    fun x => (AlgHom.congr_fun hf₀ x).trans (hF x).symm
  exact AlgHom.ext fun x => AlgHom.congr_fun hGF x

variable {ρ σ τ : YoungDiagram} (e : Cell τ ≃ Cell ρ ⊕ Cell σ)

/-- The coordinates of the two families, in order, given by an `R`-point of `DisjointUnionChart
e`, the open set of disjoint pairs whose union lies in the chart of `τ`. -/
private def chartPair (f : DisjointUnionChart e →ₐ[ℂ] R) :
    (ChartVar ρ → R) × (ChartVar σ → R) :=
  ((chartHomEquiv ρ (f.comp (Etale.left e))).val,
    (chartHomEquiv σ (f.comp (Etale.right e))).val)

/-- The coordinates of the two families determine the `R`-point of `DisjointUnionChart e`, since
they determine the two ideals. -/
private theorem chartPair_injective :
    Function.Injective (chartPair (R := R) e) := by
  intro f g h
  apply disjointUnionFactors_injective e
  exact Prod.ext (congrArg (pointIdeal ρ) (congrArg Prod.fst h))
    (congrArg (pointIdeal σ) (congrArg Prod.snd h))

/-- Over any commutative ℂ-algebra, the output family of a point of `DisjointUnionChart e` is the
disjoint union of the two families of `chartPair`. -/
private theorem chartPair_joined (f : DisjointUnionChart e →ₐ[ℂ] R) :
    Honeycomb.Joined (chartPair e f).1 (chartPair e f).2
      (chartHomEquiv τ (f.comp (disjointUnionChartHom e))).val :=
  ⟨(chartHomEquiv ρ _).property, (chartHomEquiv σ _).property,
    (chartHomEquiv τ _).property, isCoprime_disjointUnionFactors e f,
    chartFamilyEquiv_comp_disjointUnionChartHom e f⟩

/-- Conversely, if the family given by `t` is the disjoint union of `X` and `Y`, there is a point
of `DisjointUnionChart e` over `t` whose two families are `X` and `Y`. -/
private theorem exists_chartPair (t : ChartRing τ →ₐ[ℂ] R)
    {X : ChartVar ρ → R} {Y : ChartVar σ → R}
    (h : Honeycomb.Joined X Y (chartHomEquiv τ t).val) :
    ∃ f : DisjointUnionChart e →ₐ[ℂ] R,
      f.comp (disjointUnionChartHom e) = t ∧ chartPair e f = (X, Y) := by
  obtain ⟨l, hl⟩ := (chartHomEquiv ρ).surjective ⟨X, h.left⟩
  obtain ⟨r, hr⟩ := (chartHomEquiv σ).surjective ⟨Y, h.right⟩
  have hx : (chartHomEquiv ρ l).val = X := congrArg Subtype.val hl
  have hy : (chartHomEquiv σ r).val = Y := congrArg Subtype.val hr
  rw [← hx, ← hy] at h ⊢
  obtain ⟨f, hf, hpair⟩ := exists_disjointUnionChart_of_eq_inf e l r t h.disjoint h.ideal
  have h₁ : f.comp (Etale.left e) = l :=
    (chartFamilyEquiv ρ).injective (Subtype.ext (congrArg Prod.fst hpair))
  have h₂ : f.comp (Etale.right e) = r :=
    (chartFamilyEquiv σ).injective (Subtype.ext (congrArg Prod.snd hpair))
  exact ⟨f, hf, by rw [chartPair, h₁, h₂]⟩

variable {x : ChartVar ρ → ℂ} {y : ChartVar σ → ℂ} {z : ChartVar τ → ℂ}
    {Z : ChartVar τ → R}

/-- Let `|τ| = |ρ| + |σ|`. Let `Z` be a family over `R` in the chart of `τ` with residue `z`, and
suppose that `z` is the disjoint union of `x` and `y`. If the residue map has nilpotent kernel,
there is a unique ordered pair of chart families over `R` with residues `x` and `y` whose
disjoint union is `Z`. The union is an equality of ideals over `R`. `R` need not be
finite-dimensional, and either diagram may be empty. -/
theorem split_artin (hs : τ.size = ρ.size + σ.size)
    (res : R →ₐ[ℂ] ℂ) (hnil : IsNilpotent (RingHom.ker res))
    (hZ : IsChartPoint τ Z) (hz : res ∘ Z = z) (h : Honeycomb.Joined x y z) :
    ∃! XY : (ChartVar ρ → R) × (ChartVar σ → R),
      res ∘ XY.1 = x ∧ res ∘ XY.2 = y ∧ Honeycomb.Joined XY.1 XY.2 Z := by
  let e := Etale.cellEquiv hs
  obtain ⟨t, ht⟩ := (chartHomEquiv τ).surjective ⟨Z, hZ⟩
  have htZ : (chartHomEquiv τ t).val = Z := congrArg Subtype.val ht
  have h₀ : Honeycomb.Joined x y (chartHomEquiv τ (res.comp t)).val := by
    change Honeycomb.Joined x y (res ∘ (chartHomEquiv τ t).val)
    rwa [htZ, hz]
  obtain ⟨f₀, hf₀, hxy⟩ := exists_chartPair e (res.comp t) h₀
  obtain ⟨f, ⟨hf, hr⟩, huniq⟩ := lift_etale_point (disjointUnionChartHom e)
    (disjointUnionChart_formallyEtale e) res hnil t f₀ hf₀
  have hres : (res ∘ (chartPair e f).1, res ∘ (chartPair e f).2) = (x, y) := by
    change chartPair e (res.comp f) = _
    rw [hr, hxy]
  have hj := chartPair_joined e f
  rw [hf, htZ] at hj
  refine ⟨chartPair e f, ⟨congrArg Prod.fst hres, congrArg Prod.snd hres, hj⟩, ?_⟩
  rintro ⟨X, Y⟩ ⟨hX, hY, hXY⟩
  obtain ⟨g, hg, hpair⟩ := exists_chartPair e t (X := X) (Y := Y) (by rwa [htZ])
  have hg₀ : res.comp g = f₀ := by
    apply chartPair_injective e
    change (res ∘ (chartPair e g).1, res ∘ (chartPair e g).2) = chartPair e f₀
    rw [hpair, hxy]
    exact Prod.ext hX hY
  rw [← hpair, huniq g ⟨hg, hg₀⟩]

/-- The statement of `split_artin` when the decomposition of the residue point is given as a
point of `unionSet`. This is the form of the three conditions in `JoinPoint`. -/
theorem split_artin_of_graph (hs : τ.size = ρ.size + σ.size)
    (res : R →ₐ[ℂ] ℂ) (hnil : IsNilpotent (RingHom.ker res))
    (hZ : IsChartPoint τ Z) (hz : res ∘ Z = z)
    (h : Etale.triple x y z ∈ unionSet ρ σ τ) :
    ∃! XY : (ChartVar ρ → R) × (ChartVar σ → R),
      res ∘ XY.1 = x ∧ res ∘ XY.2 = y ∧ Honeycomb.Joined XY.1 XY.2 Z :=
  split_artin hs res hnil hZ hz
    ⟨h.1, h.2.1, h.2.2.1, Ideal.isCoprime_iff_sup_eq.mpr h.2.2.2.1, h.2.2.2.2⟩

end UnionCorr.KTT
