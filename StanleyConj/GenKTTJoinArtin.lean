import StanleyConj.GenKTTJoinPoint

/-!
# Joining union families over a nilpotent extension

Let `R` be a commutative ℂ-algebra with a residue map to ℂ whose kernel is nilpotent.
`JoinPoint.join_artin` takes families over `R` on the union correspondences of two children `A`
and `B`, whose residue points have a disjoint union in the chart of `T`, and joins them to a
family over `R` on the union correspondence of `T`. It extends `JoinPoint.lift` from the dual
numbers to all such `R`. `GenKTTDisjointGraph.lean` uses it for one direction of the comparison
at disjoint supports, after (2) in §2 of `notes/geometric_ktt/horn_separation.md`.

Both child families are specializations of families over a product of two reduced union charts.
The determinants that test the three disjoint unions are nonzero at the residue point, hence
units in `R`. Where they are invertible, the parent equations hold at a dense set of complex
points of a reduced base, so they hold identically on that base. After specialization they hold
as identities in `R`, including the nilpotent part.
-/

noncomputable section
namespace UnionCorr.KTT

open StanleySmooth StanleySmooth.Horn StanleySmooth.Horn.Etale ChartBasis Isospectral MvPolynomial
open scoped TensorProduct

variable {R D : Type} [CommRing R] [Algebra ℂ R] [CommRing D] [Algebra ℂ D]

variable {T A B : Triple}

namespace JoinArtin

/-- The statement of `Etale.union_base` for a family over any commutative ℂ-algebra `R`. A family
`X` over `R` on the union correspondence of `A` is the specialization of a family `u` over a
reduced ℂ-algebra `P` of finite type. At every complex point of `P` where the nonzerodivisor `a`
is nonzero, `u` is a point of `unionSet`. -/
private theorem child_base (ha : A.2.2.size = A.1.size + A.2.1.size)
    {X : A.V → R} (hX : ∀ f ∈ unionIdeal A.1 A.2.1 A.2.2, aeval X f = 0) :
    ∃ (P : Type) (_ : CommRing P) (_ : Algebra ℂ P) (_ : Algebra.FiniteType ℂ P)
      (_ : IsReduced P) (a : P) (g : P →ₐ[ℂ] R) (u : A.V → P),
      IsSMulRegular P a ∧ Honeycomb.Charts A.honey u ∧ g ∘ u = X ∧
      ∀ p : P →ₐ[ℂ] ℂ, p a ≠ 0 → p ∘ u ∈ unionSet A.1 A.2.1 A.2.2 := by
  let e := cellEquiv ha
  let I := unionIdeal A.1 A.2.1 A.2.2
  let P := MvPolynomial A.V ℂ ⧸ I
  let q := Ideal.Quotient.mkₐ ℂ I
  let u := q ∘ MvPolynomial.X
  let a := q (UnionDim.detPT e)
  have hi : I.IsRadical := by
    intro f hf
    obtain ⟨n, hn⟩ := hf
    apply mem_vanishingIdeal_iff.mpr
    intro w hw
    have he := mem_vanishingIdeal_iff.mp hn w hw
    rw [map_pow] at he
    exact IsNilpotent.eq_zero ⟨n, he⟩
  have hr : IsSMulRegular P a :=
    regular_on_graph (S := unionSet A.1 A.2.1 A.2.2)
      fun _ hw => ((mem_unionSet_iff_graph e).mp hw).2
  have hc : I ≤ RingHom.ker (aeval u).toRingHom := by
    rw [show aeval u = q from (aeval_unique q).symm]
    exact fun _ hf => Ideal.Quotient.eq_zero_iff_mem.mpr hf
  obtain ⟨h₁, h₂, h₃⟩ := charts hc
  let g := Ideal.Quotient.liftₐ I (aeval X) hX
  have hg : g.comp q = aeval X := Ideal.Quotient.liftₐ_comp _ _ _
  refine ⟨P, inferInstance, inferInstance, inferInstance,
    (Ideal.isRadical_iff_quotient_reduced I).mp hi, a, g, u, hr, ⟨h₁, h₂, h₃⟩, ?_, ?_⟩
  · funext i
    change (g.comp q) (MvPolynomial.X i) = _
    rw [hg, aeval_X]
  · intro p hp
    have he : aeval (p ∘ u) = p.comp q := (aeval_unique (p.comp q)).symm
    apply (mem_unionSet_iff_graph e).mpr
    constructor
    · intro f hf
      rw [he, AlgHom.comp_apply]
      have hz : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (graphIdeal_le_unionIdeal e hf)
      rw [hz, map_zero]
    · rw [← aeval_eq_eval, he]
      exact hp

/-- Families `X` and `Y` on the union correspondences of the two children are simultaneous
specializations of families `l` and `r` over one reduced ℂ-algebra `P` of finite type. It is the
tensor product of the two rings of `child_base`. At every complex point of `P` where the
nonzerodivisor `d` is nonzero, both `l` and `r` are points of `unionSet`. -/
private theorem pair_base (ha : A.2.2.size = A.1.size + A.2.1.size)
    (hb : B.2.2.size = B.1.size + B.2.1.size) {X : A.V → R} {Y : B.V → R}
    (hX : ∀ f ∈ unionIdeal A.1 A.2.1 A.2.2, aeval X f = 0)
    (hY : ∀ f ∈ unionIdeal B.1 B.2.1 B.2.2, aeval Y f = 0) :
    ∃ (P : Type) (_ : CommRing P) (_ : Algebra ℂ P) (_ : Algebra.FiniteType ℂ P)
      (_ : IsReduced P) (d : P) (g : P →ₐ[ℂ] R) (l : A.V → P) (r : B.V → P),
      IsSMulRegular P d ∧ Honeycomb.Charts A.honey l ∧ Honeycomb.Charts B.honey r ∧
      g ∘ l = X ∧ g ∘ r = Y ∧ ∀ p : P →ₐ[ℂ] ℂ, p d ≠ 0 →
        p ∘ l ∈ unionSet A.1 A.2.1 A.2.2 ∧ p ∘ r ∈ unionSet B.1 B.2.1 B.2.2 := by
  obtain ⟨P, _, _, _, _, a, f, u, hr, hu, hx, hf⟩ := child_base (A := A) ha hX
  obtain ⟨Q, _, _, _, _, b, g, v, hs, hv, hy, hg⟩ := child_base (A := B) hb hY
  let D := P ⊗[ℂ] Q
  let : IsReduced D := Honeycomb.product_reduced
  let : Algebra.FiniteType ℂ D := Algebra.FiniteType.trans (S := P) inferInstance inferInstance
  let i : P →ₐ[ℂ] D := Algebra.TensorProduct.includeLeft
  let j : Q →ₐ[ℂ] D := Algebra.TensorProduct.includeRight
  let k : D →ₐ[ℂ] R := Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _
  have hi : k.comp i = f := Algebra.TensorProduct.lift_comp_includeLeft _ _ _
  have hj : k.comp j = g := Algebra.TensorProduct.lift_comp_includeRight' _ _ _
  refine ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, i a * j b, k,
    i ∘ u, j ∘ v, Honeycomb.product_regular hr hs,
    ⟨hu.h₁.map i.toRingHom, hu.h₂.map i.toRingHom, hu.h₃.map i.toRingHom⟩,
    ⟨hv.h₁.map j.toRingHom, hv.h₂.map j.toRingHom, hv.h₃.map j.toRingHom⟩, ?_, ?_, ?_⟩
  · change k.comp i ∘ u = _
    rwa [hi]
  · change k.comp j ∘ v = _
    rwa [hj]
  · intro p hp
    rw [map_mul, mul_ne_zero_iff] at hp
    exact ⟨hf (p.comp i) hp.1, hg (p.comp j) hp.2⟩

/-- An element of `R` whose residue is a unit is itself a unit when the residue kernel is
nilpotent, since it differs from a nonzero scalar by an element of the kernel. -/
private theorem unit_of_residue (res : R →ₐ[ℂ] ℂ)
    (hnil : IsNilpotent (RingHom.ker res.toRingHom)) {u : R} (hu : IsUnit (res u)) :
    IsUnit u := by
  apply hnil.isUnit_quotient_mk_iff.mp
  have he : Ideal.Quotient.mk (RingHom.ker res.toRingHom) u =
      Ideal.Quotient.mk _ (algebraMap ℂ R (res u)) := by
    apply Ideal.Quotient.eq.mpr
    apply RingHom.mem_ker.mpr
    change res (u - algebraMap ℂ R (res u)) = 0
    rw [map_sub, res.commutes, Algebra.algebraMap_self_apply, sub_self]
  rw [he]
  exact (hu.map (algebraMap ℂ R)).map _

/-- Let `x` and `y` be families over `D` in two charts, and let `g` be an `R`-point of `D` at
which their residues have a disjoint union in the chart of `ρ`. There is an element `d` of `D`
with invertible image in `R` such that `x` and `y` have a disjoint union in the chart of `ρ` over
every `D`-algebra where `d` is invertible. In the proof `d` is the determinant comparing the
monomials of `ρ` with the bases of the two input quotients. -/
private theorem chart_open {α β ρ : YoungDiagram} (hs : ρ.size = α.size + β.size)
    (res : R →ₐ[ℂ] ℂ) (hnil : IsNilpotent (RingHom.ker res.toRingHom))
    (g : D →ₐ[ℂ] R) {x : ChartVar α → D} {y : ChartVar β → D}
    (hx : IsChartPoint α x) (hy : IsChartPoint β y)
    (hc : Honeycomb.Compatible ρ (res ∘ g ∘ x) (res ∘ g ∘ y)) :
    ∃ d : D, IsUnit (g d) ∧ ∀ (S : Type) [CommRing S] [Algebra ℂ S]
      (j : D →ₐ[ℂ] S), IsUnit (j d) → ∃ z : ChartVar ρ → S,
        Honeycomb.Joined (j ∘ x) (j ∘ y) z := by
  let e := cellEquiv hs
  let d := disjointUnionDet (chart_monomialBasis α x hx).1 (chart_monomialBasis β y hy).1 e
  refine ⟨d, unit_of_residue res hnil ?_, ?_⟩
  · change IsUnit ((res.comp g).toRingHom d)
    unfold d
    rw [map_disjointUnionDet hx hy e (res.comp g).toRingHom, isUnit_disjointUnionDet_iff]
    exact hc
  · intro S _ _ j hd
    change IsUnit (j.toRingHom d) at hd
    unfold d at hd
    rw [map_disjointUnionDet hx hy e j.toRingHom, isUnit_disjointUnionDet_iff] at hd
    obtain ⟨z, ⟨hz, he⟩, _⟩ := chart_of_monomialBasis _ _ hd.2
    exact ⟨z, hx.map j.toRingHom, hy.map j.toRingHom, hz, hd.1, he⟩

/-- Let `S` be the localization of `D` that inverts the product of the three elements of
`chart_open`. Over `S` the families `l` and `r` have disjoint unions in all three diagrams, and
the `R`-point `g` factors through `S`. The ring `S` is reduced and of finite type, and the
nonzerodivisor `a` remains a nonzerodivisor in `S` because localization is flat. -/
private theorem join_open [Algebra.FiniteType ℂ D] [IsReduced D]
    (hm : T.1.size = A.1.size + B.1.size) (hn : T.2.1.size = A.2.1.size + B.2.1.size)
    (hl : T.2.2.size = A.2.2.size + B.2.2.size)
    (res : R →ₐ[ℂ] ℂ) (hnil : IsNilpotent (RingHom.ker res.toRingHom))
    {a : D} (ha : IsSMulRegular D a) (g : D →ₐ[ℂ] R)
    {l : A.V → D} {r : B.V → D} (hx : Honeycomb.Charts A.honey l)
    (hy : Honeycomb.Charts B.honey r)
    (hc : Honeycomb.CompatibleTriple A.honey B.honey T.honey (res ∘ g ∘ l) (res ∘ g ∘ r)) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra ℂ S) (_ : Algebra.FiniteType ℂ S)
      (_ : IsReduced S) (j : D →ₐ[ℂ] S) (u : S →ₐ[ℂ] R) (z : T.V → S),
      IsSMulRegular S (j a) ∧ u.comp j = g ∧
        Honeycomb.JoinedTriple A.honey B.honey T.honey (j ∘ l) (j ∘ r) z := by
  obtain ⟨d₁, h₁, j₁⟩ := chart_open hm res hnil g hx.h₁ hy.h₁ hc.h₁
  obtain ⟨d₂, h₂, j₂⟩ := chart_open hn res hnil g hx.h₂ hy.h₂ hc.h₂
  obtain ⟨d₃, h₃, j₃⟩ := chart_open hl res hnil g hx.h₃ hy.h₃ hc.h₃
  let d := d₁ * d₂ * d₃
  have hd : IsUnit (g d) := by
    unfold d
    rw [map_mul, map_mul]
    exact (h₁.mul h₂).mul h₃
  let S := Localization.Away d
  let j := IsScalarTower.toAlgHom ℂ D S
  let u : S →ₐ[ℂ] R := IsLocalization.Away.liftAlgHom d (f := g) hd
  have hu : u.comp j = g := by
    apply AlgHom.ext
    intro b
    exact IsLocalization.Away.lift_eq (S := S) d (g := g.toRingHom) hd b
  have hj : IsUnit (j (d₁ * d₂ * d₃)) := IsLocalization.Away.algebraMap_isUnit d
  simp only [map_mul, IsUnit.mul_iff] at hj
  obtain ⟨z₁, hz₁⟩ := j₁ S j hj.1.1
  obtain ⟨z₂, hz₂⟩ := j₂ S j hj.1.2
  obtain ⟨z₃, hz₃⟩ := j₃ S j hj.2
  let : Algebra.FiniteType ℂ S := Algebra.FiniteType.trans (S := D) inferInstance inferInstance
  let : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing ℂ D
  let : IsReduced S := reduced_of_etale (A := D)
  exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, j, u, triple z₁ z₂ z₃,
    IsSMulRegular.of_flat (S := S) ha, hu, hz₁, hz₂, hz₃⟩

/-- Let `Z` be a family over a reduced ℂ-algebra `D` of finite type which is a point of
`unionSet` at every complex point where the nonzerodivisor `a` is nonzero. Then every
specialization `u ∘ Z` satisfies the equations of the union correspondence, as identities in `R`.
`R` need not be reduced. -/
private theorem specialize [Algebra.FiniteType ℂ D] [IsReduced D]
    {a : D} (ha : IsSMulRegular D a) (u : D →ₐ[ℂ] R) (Z : T.V → D)
    (h : ∀ p : D →ₐ[ℂ] ℂ, p a ≠ 0 → p ∘ Z ∈ unionSet T.1 T.2.1 T.2.2) :
    ∀ f ∈ unionIdeal T.1 T.2.1 T.2.2, aeval (u ∘ Z) f = 0 := by
  intro f hf
  have he : a * aeval Z f = 0 := by
    apply eq_zero_of_algHom_eval_zero (K := ℂ)
    intro p
    rw [map_mul]
    by_cases hp : p a = 0
    · rw [hp, zero_mul]
    have hv : p (aeval Z f) = 0 := by
      change (p.comp (aeval Z)) f = 0
      rw [comp_aeval]
      exact mem_vanishingIdeal_iff.mp hf _ (h p hp)
    rw [hv, mul_zero]
  have hz : aeval Z f = 0 := ha (he.trans (mul_zero a).symm)
  change aeval (fun i => u (Z i)) f = 0
  rw [← comp_aeval, AlgHom.comp_apply, hz, map_zero]

end JoinArtin

/-- **Joining families over a nilpotent extension.** Let `z` be the disjoint union of `x` and `y`
in the sense of `JoinPoint`, where the output size of each child is the sum of its input sizes.
Let `X` and `Y` be families over `R` with residues `x` and `y` that satisfy the union equations
of `A` and `B`. If the residue map has nilpotent kernel, there is a family `Z` over `R` with
residue `z` that satisfies the union equations of `T` and is the disjoint union of `X` and `Y` in
each of the three diagrams. The union equations and the three equalities of ideals hold over `R`,
not only at the residue point. `R` need not be reduced or of finite type over ℂ. -/
theorem JoinPoint.join_artin {x : A.V → ℂ} {y : B.V → ℂ} {z : T.V → ℂ}
    (J : JoinPoint T A B x y z) (ha : A.2.2.size = A.1.size + A.2.1.size)
    (hb : B.2.2.size = B.1.size + B.2.1.size)
    (res : R →ₐ[ℂ] ℂ) (hnil : IsNilpotent (RingHom.ker res.toRingHom))
    {X : A.V → R} {Y : B.V → R} (hx : res ∘ X = x) (hy : res ∘ Y = y)
    (hX : ∀ f ∈ unionIdeal A.1 A.2.1 A.2.2, aeval X f = 0)
    (hY : ∀ f ∈ unionIdeal B.1 B.2.1 B.2.2, aeval Y f = 0) :
    ∃ Z : T.V → R, res ∘ Z = z ∧
      (∀ f ∈ unionIdeal T.1 T.2.1 T.2.2, aeval Z f = 0) ∧
      Honeycomb.JoinedTriple A.honey B.honey T.honey X Y Z := by
  obtain ⟨D, _, _, _, _, a, g, l, r, hreg, hl, hr, hgl, hgr, hgraph⟩ :=
    JoinArtin.pair_base (A := A) (B := B) ha hb hX hY
  have hc : Honeycomb.CompatibleTriple A.honey B.honey T.honey (res ∘ g ∘ l) (res ∘ g ∘ r) := by
    rw [hgl, hgr, hx, hy]
    exact ⟨compatible_of_graph J.mu, compatible_of_graph J.nu, compatible_of_graph J.lam⟩
  obtain ⟨S, _, _, _, _, j, u, Z, hreg', hu, hj⟩ :=
    JoinArtin.join_open (T := T) (A := A) (B := B) J.hm J.hn J.hl res hnil g
      (ha := hreg) hl hr hc
  have hjoined := hj.map u
  change Honeycomb.JoinedTriple A.honey B.honey T.honey
    (u.comp j ∘ l) (u.comp j ∘ r) (u ∘ Z) at hjoined
  rw [hu, hgl, hgr] at hjoined
  refine ⟨u ∘ Z, ?_, ?_, hjoined⟩
  · have hres := hjoined.map res
    rw [hx, hy] at hres
    exact triple_ext (chart_eq_of_joined J.mu hres.h₁) (chart_eq_of_joined J.nu hres.h₂)
      (chart_eq_of_joined J.lam hres.h₃)
  · apply JoinArtin.specialize (T := T) hreg' u Z
    intro p hp
    obtain ⟨h₁, h₂⟩ := hgraph (p.comp j) hp
    exact (hj.map p).graph h₁ h₂

end UnionCorr.KTT
