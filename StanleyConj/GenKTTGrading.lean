import StanleyConj.GenKTT
import StanleyConj.MacdonaldFlowFramedGrading
import StanleyConj.UnionMacEquivariant

/-!
# Geometric KTT in simultaneous tangent coordinates

Let `T` be a triple of diagrams whose rows are divided between two triples `A` and `B`, the
children of `T`. This file states the strong form of Geometric KTT, equation (1) of
`notes/geometric_ktt/gktt_weights.md`. It compares the tangent cones of the three union
correspondences inside the full tangent spaces of the products of Hilbert schemes, called the
ambient spaces, and not only inside the linear spans of the cones.

`SplitCoordinates T A B` consists of linear coordinates on the three ambient spaces and a
bijection between those of `A` and `B` together and those of `T`. The bijection identifies the
ideal of the cone of `T` with the ideal of the product of the cones of `A` and `B`, and it
preserves horizontal weights. `GeometricKTT` asserts that such coordinates exist at every
essential Horn splitting of a triple on the union correspondence. `GenKTTAmbientTheorem` proves
it.

Through the bijection the torus of the plane acts on the product in a second way, transported from
`T`. The difference between the transported and the original vertical weight of a coordinate is
the correction `SplitCoordinates.gamma`. When the monomial points of `A` and `B` lie on their
union correspondences, the transported action preserves the ideal of each child cone
(`left_homogeneous` and `right_homogeneous`). `GenKTTAction` deduces that the corrections preserve
these ideals too.
-/

open MvPolynomial Geo SymFun

noncomputable section
namespace UnionCorr.KTT

/-- Weights of the torus of the plane together with the degree of dilation. The element
`a ε₁ + b ε₂ + d deg` has horizontal weight `a`, vertical weight `b` and dilation degree `d`. -/
abbrev PlaneDegree := TBasis →₀ ℤ

/-- Linear coordinates on the tangent space at the monomial point `I_T` of the product of the
three Hilbert schemes, chosen as weight vectors for the torus of the plane. We call this space
the ambient space of `T`. It contains the tangent cone of the union correspondence. -/
abbrev Ambient (T : Triple) := TangentCoordinates T.1 T.2.1 T.2.2

/-- If `I_T` lies on the union correspondence, every equation of its tangent cone in the chart
has zero constant term. Indeed the lowest form of a polynomial with no constant term has no
constant term. -/
theorem chart_origin {T : Triple} (h : T.OnU) :
    T.tc ≤ RingHom.ker (constantCoeff : MvPolynomial T.V ℂ →+* ℂ) := by
  classical
  rw [Triple.tc, tangentConeIdeal, Ideal.span_le]
  rintro _ ⟨f, hf, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, lowForm, constantCoeff_eq, coeff_homogeneousComponent]
  split_ifs
  · rw [← constantCoeff_eq]
    exact h f hf
  · rfl

/-- If every variable has dilation degree one, the dilation degree of a monomial is its total
degree. -/
theorem degree_weight {σ : Type} {w : σ → PlaneDegree} (hw : ∀ i, w i .deg = 1)
    (d : σ →₀ ℕ) : Finsupp.weight w d .deg = (d.degree : ℤ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finsupp.finsetSum_apply, hw,
    Finsupp.degree_apply]

/-- If `I_T` lies on the union correspondence, every equation of the tangent cone in ambient
coordinates has zero constant term. The origin therefore lies on the cone, and in a product of
cones the variables of one factor can be set to zero. -/
theorem ambient_origin {T : Triple} (A : Ambient T) (h : T.OnU) :
    ∀ f ∈ A.coneIdeal, constantCoeff f = 0 := by
  classical
  intro f hf
  by_contra hn
  have hc := A.homogeneous f hf 0
  have he : weightedHomogeneousComponent A.weight 0 f = C (constantCoeff f) := by
    ext d
    rw [coeff_weightedHomogeneousComponent, coeff_C, constantCoeff_eq]
    by_cases hd : d = 0
    · subst d; simp
    · rw [ite_eq_right (Ne.symm hd), ite_eq_right]
      intro hz
      have hd' := degree_weight A.degree d
      rw [hz, Finsupp.zero_apply] at hd'
      exact hd ((Finsupp.degree_eq_zero_iff d).mp (by exact_mod_cast hd'.symm))
  rw [he] at hc
  have h1 := A.coneIdeal.mul_mem_left (C (constantCoeff f)⁻¹) hc
  rw [← C_mul, inv_mul_cancel₀ hn, C_1] at h1
  have hcom : A.coneIdeal.comap A.restrict = T.tc := by
    rw [TangentCoordinates.coneIdeal, Ideal.comap_map_of_surjective' _ A.restrict_surjective,
      sup_eq_left.mpr A.ker_le_cone]
  have hm : (1 : MvPolynomial T.V ℂ) ∈ T.tc := by
    rw [← hcom, Ideal.mem_comap, map_one]
    exact h1
  have hh := chart_origin h hm
  rw [RingHom.mem_ker, map_one] at hh
  exact one_ne_zero hh

section Product

variable {σ τ : Type} (I : Ideal (MvPolynomial σ ℂ)) (J : Ideal (MvPolynomial τ ℂ))

/-- A polynomial in the first variables vanishes on the product scheme
exactly when it belongs to the first ideal, provided the second scheme
contains the origin. -/
theorem prodIdeal_comap_inl (h : ∀ f ∈ J, constantCoeff f = 0) :
    (prodIdeal I J).comap (rename Sum.inl) = I := by
  let p : MvPolynomial (σ ⊕ τ) ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
    aeval (Sum.elim X (fun _ => 0))
  have hl : p.comp (rename Sum.inl) = AlgHom.id ℂ _ := by
    ext i; simp [p]
  have hr : p.comp (rename Sum.inr) = aeval (fun _ : τ => 0) := by
    ext i; simp [p]
  have hp : prodIdeal I J ≤ I.comap p := by
    apply sup_le
    · rw [Ideal.map_le_iff_le_comap]
      intro f hf
      change p.comp (rename Sum.inl) f ∈ I
      rwa [hl]
    · rw [Ideal.map_le_iff_le_comap]
      intro f hf
      change p.comp (rename Sum.inr) f ∈ I
      rw [hr, aeval_zero', h f hf, map_zero]
      exact I.zero_mem
  refine le_antisymm (fun f hf => ?_) (Ideal.map_le_iff_le_comap.mp le_sup_left)
  have hm : p.comp (rename Sum.inl) f ∈ I := hp hf
  rwa [hl] at hm

/-- Contracting the product ideal to the second variables recovers the
second factor when the first scheme contains the origin. -/
theorem prodIdeal_comap_inr (h : ∀ f ∈ I, constantCoeff f = 0) :
    (prodIdeal I J).comap (rename Sum.inr) = J := by
  let p : MvPolynomial (σ ⊕ τ) ℂ →ₐ[ℂ] MvPolynomial τ ℂ :=
    aeval (Sum.elim (fun _ => 0) X)
  have hl : p.comp (rename Sum.inl) = aeval (fun _ : σ => 0) := by
    ext i; simp [p]
  have hr : p.comp (rename Sum.inr) = AlgHom.id ℂ _ := by
    ext i; simp [p]
  have hp : prodIdeal I J ≤ J.comap p := by
    apply sup_le
    · rw [Ideal.map_le_iff_le_comap]
      intro f hf
      change p.comp (rename Sum.inl) f ∈ J
      rw [hl, aeval_zero', h f hf, map_zero]
      exact J.zero_mem
    · rw [Ideal.map_le_iff_le_comap]
      intro f hf
      change p.comp (rename Sum.inr) f ∈ J
      rwa [hr]
  refine le_antisymm (fun f hf => ?_) (Ideal.map_le_iff_le_comap.mp le_sup_right)
  have hm : p.comp (rename Sum.inr) f ∈ J := hp hf
  rwa [hr] at hm

end Product

/-- Simultaneous coordinates for a triple `T` and two triples `A` and `B`, as in (1) of
`gktt_weights.md`. The data are linear coordinates on the three ambient tangent spaces, each a
weight vector for the torus of the plane, and a bijection from the coordinates of `A` and `B`
together to those of `T`. The bijection identifies the ideal of the tangent cone of `T` with
the ideal of the product of the tangent cones of `A` and `B`. This is an equality of ideals and
not only of radicals. Matched coordinates have equal horizontal weights. No condition is
imposed on the vertical weights. Their differences are the corrections `gamma`. -/
structure SplitCoordinates (T A B : Triple) where
  /-- Coordinates on the ambient space of `T`. -/
  parent : Ambient T
  /-- Coordinates on the ambient space of `A`. -/
  left : Ambient A
  /-- Coordinates on the ambient space of `B`. -/
  right : Ambient B
  /-- The bijection from the coordinates of `A` and `B` to the coordinates of `T`. -/
  join : left.Coord ⊕ right.Coord ≃ parent.Coord
  /-- After renaming the variables along `join`, the ideal of the cone of `T` is the ideal of
  the product of the cones of `A` and `B`. -/
  equations : parent.coneIdeal.comap (rename join) = prodIdeal left.coneIdeal right.coneIdeal
  /-- Matched coordinates have the same horizontal weight. -/
  horizontal : ∀ i, parent.weight (join i) .e1 =
    Sum.elim left.weight right.weight i .e1

/-- **Geometric KTT in ambient coordinates** (statement). Let `|λ| = |μ| + |ν|` and let
`(I, J, K)` be an essential Horn splitting of `T = (μ, ν; λ)`, with rows numbered from 0. Let
`A` be the triple of the selected rows and `B` the triple of the remaining rows. If `I_T` lies
on the union correspondence, then `T`, `A` and `B` have simultaneous coordinates
(`SplitCoordinates`). The comparison includes the linear equations of the cones.

`GeometricKTT.kttStatement` in `GenKTTFactorization` deduces `KTTStatement` from this
statement. `geometricKTT_holds` in `GenKTTAmbientTheorem` proves it. -/
def GeometricKTT : Prop :=
  ∀ (μ ν lam : YoungDiagram) (I J K : Finset ℕ), lam.size = μ.size + ν.size →
    IsSplitting μ ν lam I J K → IsEssentialHorn I J K → OnUnion μ ν lam →
      Nonempty (SplitCoordinates (μ,ν,lam) (fac1 μ ν lam I J K) (fac2 μ ν lam I J K))

namespace SplitCoordinates

variable {T A B : Triple} (S : SplitCoordinates T A B)

/-- The weight of a coordinate of `A` or `B` for the action transported from `T`. It is the
weight of the matching coordinate of `T`. -/
def transported (i : S.left.Coord ⊕ S.right.Coord) : PlaneDegree :=
  S.parent.weight (S.join i)

/-- The weight of a coordinate of `A` or `B` for the child's own action of the torus of the
plane. This is the centred action of `gktt_weights.md`. -/
def centred : S.left.Coord ⊕ S.right.Coord → PlaneDegree :=
  Sum.elim S.left.weight S.right.weight

/-- The correction at a coordinate of `A` or `B`: its transported vertical weight minus its own
vertical weight. -/
def gamma (i : S.left.Coord ⊕ S.right.Coord) : ℤ :=
  S.transported i .e2 - S.centred i .e2

/-- The transported weight of a coordinate is its own weight plus `gamma` times `ε₂`. The
horizontal weights agree by `horizontal`, and every coordinate has dilation degree one. -/
theorem transported_eq (i : S.left.Coord ⊕ S.right.Coord) :
    S.transported i = S.centred i + S.gamma i • wt2 0 1 := by
  ext b
  cases b with
  | e1 => simpa [wt2_e1, centred, transported] using S.horizontal i
  | e2 => simp [gamma, wt2_e2]
  | deg =>
    simp only [Finsupp.add_apply, Finsupp.smul_apply, wt2_deg, smul_zero, add_zero]
    cases i <;> simp [centred, transported, TangentCoordinates.degree]

/-- The ideal of the product of the cones of `A` and `B` is homogeneous for the weights
transported from `T`. -/
theorem product_homogeneous :
    IsHomogeneousIdeal S.transported (prodIdeal S.left.coneIdeal S.right.coneIdeal) := by
  rw [← S.equations]
  exact KPolyFinite.isHomogeneousIdeal_comap_rename S.join S.parent.weight _
    S.parent.homogeneous

/-- If the monomial point of `B` lies on its union correspondence, the ideal of the cone of `A`
is homogeneous for the weights transported from `T`. It is the contraction of the product ideal
to the variables of `A`. -/
theorem left_homogeneous (hB : B.OnU) :
    IsHomogeneousIdeal (fun i => S.transported (.inl i)) S.left.coneIdeal := by
  have h := KPolyFinite.isHomogeneousIdeal_comap_rename Sum.inl _ _ S.product_homogeneous
  rwa [prodIdeal_comap_inl _ _ (ambient_origin S.right hB)] at h

/-- If the monomial point of `A` lies on its union correspondence, the ideal of the cone of `B`
is homogeneous for the weights transported from `T`. -/
theorem right_homogeneous (hA : A.OnU) :
    IsHomogeneousIdeal (fun i => S.transported (.inr i)) S.right.coneIdeal := by
  have h := KPolyFinite.isHomogeneousIdeal_comap_rename Sum.inr _ _ S.product_homogeneous
  rwa [prodIdeal_comap_inr _ _ (ambient_origin S.left hA)] at h

end SplitCoordinates
end UnionCorr.KTT
