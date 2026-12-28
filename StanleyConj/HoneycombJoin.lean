import StanleyConj.HoneycombTwoCenter

/-!
# Assembling tangent vectors on separate supports

Let two child triples have points on their union correspondences whose supports are disjoint. This
module joins a tangent vector of each child to a tangent vector of the parent. §3 of
`notes/stanley_8_5/canonical_diagram/interval_rule.md` uses this for children with Schur
coefficient one (`join_tangents`), and Geometric KTT uses it for size-matched children of any
multiplicity (`join_tangents_of_size`).

In the proof the two children are extended to families over a reduced base. The three disjoint
unions exist where certain determinants are invertible. The parent equations are checked on the
dense open set where both children are graphs, and hold on the base because it is reduced.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram


open WGA KTT Horn Horn.Etale ChartBasis Isospectral MvPolynomial
open scoped TensorProduct

variable {α β ρ : YoungDiagram}
variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- The two specialized ideals are disjoint and their intersection
has the indicated monomial basis. -/
def Compatible (ρ : YoungDiagram) (x : ChartVar α → ℂ) (y : ChartVar β → ℂ) : Prop :=
  IsCoprime (pointIdeal α x) (pointIdeal β y) ∧
  MonomialBasisOf ρ (pointIdeal α x ⊓ pointIdeal β y)

/-- A simultaneous union on an affine base with its two chart projections. -/
structure Joined (x : ChartVar α → R) (y : ChartVar β → R) (z : ChartVar ρ → R) : Prop where
  /-- First chart equations. -/
  left : IsChartPoint α x
  /-- Second chart equations. -/
  right : IsChartPoint β y
  /-- Output chart equations. -/
  output : IsChartPoint ρ z
  /-- Disjointness over the entire base. -/
  disjoint : IsCoprime (pointIdeal α x) (pointIdeal β y)
  /-- The output ideal is the intersection over the entire base. -/
  ideal : pointIdeal ρ z = pointIdeal α x ⊓ pointIdeal β y

/-- Disjointness makes this intersection compatible with any coefficient
specialization, including a specialization to dual numbers. -/
theorem Joined.map {x : ChartVar α → R} {y : ChartVar β → R} {z : ChartVar ρ → R}
    (h : Joined x y z) (f : R →ₐ[ℂ] S) : Joined (f ∘ x) (f ∘ y) (f ∘ z) := by
  change Joined (f.toRingHom ∘ x) (f.toRingHom ∘ y) (f.toRingHom ∘ z)
  refine ⟨h.left.map f.toRingHom, h.right.map f.toRingHom, h.output.map f.toRingHom, ?_, ?_⟩
  · apply Ideal.isCoprime_iff_sup_eq.mpr
    rw [← map_pointIdeal f.toRingHom h.left, ← map_pointIdeal f.toRingHom h.right,
      ← Ideal.map_sup, h.disjoint.sup_eq, Ideal.map_top]
  · rw [← map_pointIdeal f.toRingHom h.output, ← map_pointIdeal f.toRingHom h.left,
      ← map_pointIdeal f.toRingHom h.right, h.ideal, map_inf_of_isCoprime _ h.disjoint]

/-- A single determinant open suffices to form a disjoint union of the
two families near a specified dual point. The localization is flat, so
a regular function remains regular. -/
theorem join_chart [Algebra.FiniteType ℂ R] [IsReduced R]
    (hs : ρ.size = α.size + β.size) {a : R} (ha : IsSMulRegular R a)
    (g : R →ₐ[ℂ] DualNumber ℂ) {x : ChartVar α → R} {y : ChartVar β → R}
    (hx : IsChartPoint α x) (hy : IsChartPoint β y)
    (h : Compatible ρ (residue ∘ g ∘ x) (residue ∘ g ∘ y)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (_ : Algebra.FiniteType ℂ B)
      (_ : IsReduced B) (j : R →ₐ[ℂ] B) (u : B →ₐ[ℂ] DualNumber ℂ) (z : ChartVar ρ → B),
      IsSMulRegular B (j a) ∧ u.comp j = g ∧ Joined (j ∘ x) (j ∘ y) z := by
  let e := cellEquiv hs
  let d := disjointUnionDet (chart_monomialBasis α x hx).1 (chart_monomialBasis β y hy).1 e
  have hd : IsUnit (g d) := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    change IsUnit ((residue.comp g).toRingHom d)
    unfold d
    rw [map_disjointUnionDet hx hy e (residue.comp g).toRingHom, isUnit_disjointUnionDet_iff]
    exact h
  let B := Localization.Away d
  let j := IsScalarTower.toAlgHom ℂ R B
  let u : B →ₐ[ℂ] DualNumber ℂ := IsLocalization.Away.liftAlgHom d (f := g) hd
  have hu : u.comp j = g := by
    apply AlgHom.ext
    intro r
    exact IsLocalization.Away.lift_eq (S := B) d (g := g.toRingHom) hd r
  have hh : IsUnit (j.toRingHom d) := IsLocalization.Away.algebraMap_isUnit d
  unfold d at hh
  rw [map_disjointUnionDet hx hy e j.toRingHom, isUnit_disjointUnionDet_iff] at hh
  obtain ⟨z,⟨hz,he⟩,-⟩ := chart_of_monomialBasis _ _ hh.2
  let : Algebra.FiniteType ℂ B := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  let : IsReduced B := reduced_of_etale (A := R)
  exact ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,j,u,z,
    IsSMulRegular.of_flat (S := B) ha,hu,hx.map j.toRingHom,hy.map j.toRingHom,hz,hh.1,he⟩

variable {T A B : Triple}

/-- Coordinates over one algebra on all three charts of a boundary. -/
abbrev Family (T : Triple) (R : Type) := TVar T.μ T.ν T.lam → R

/-- The three Hilbert chart equations. -/
structure Charts (T : Triple) (x : Family T R) : Prop where
  /-- First input. -/
  h₁ : IsChartPoint T.μ (first x)
  /-- Second input. -/
  h₂ : IsChartPoint T.ν (second x)
  /-- Output. -/
  h₃ : IsChartPoint T.lam (third x)

/-- Simultaneous disjoint union of the corresponding three families. -/
structure JoinedTriple (A B T : Triple) (x : Family A R) (y : Family B R)
    (z : Family T R) : Prop where
  /-- First inputs. -/
  h₁ : Joined (first x) (first y) (first z)
  /-- Second inputs. -/
  h₂ : Joined (second x) (second y) (second z)
  /-- Outputs. -/
  h₃ : Joined (third x) (third y) (third z)

/-- The three determinant tests at a complex point. -/
structure CompatibleTriple (A B T : Triple) (x : Vectors A) (y : Vectors B) : Prop where
  /-- First inputs. -/
  h₁ : Compatible T.μ (comp1 x) (comp1 y)
  /-- Second inputs. -/
  h₂ : Compatible T.ν (comp2 x) (comp2 y)
  /-- Outputs. -/
  h₃ : Compatible T.lam (comp3 x) (comp3 y)

/-- Specialization preserves all three disjoint unions. -/
theorem JoinedTriple.map {x : Family A R} {y : Family B R} {z : Family T R}
    (h : JoinedTriple A B T x y z) (f : R →ₐ[ℂ] S) :
    JoinedTriple A B T (f ∘ x) (f ∘ y) (f ∘ z) :=
  ⟨h.h₁.map f,h.h₂.map f,h.h₃.map f⟩

/-- On complex points the two graph conditions and disjointness of the
outputs imply the parent graph condition. The output disjointness gives
both cross-disjointness conditions. -/
theorem JoinedTriple.graph {x : Vectors A} {y : Vectors B} {z : Vectors T}
    (h : JoinedTriple A B T x y z)
    (hx : x ∈ unionSet A.μ A.ν A.lam) (hy : y ∈ unionSet B.μ B.ν B.lam) :
    z ∈ unionSet T.μ T.ν T.lam := by
  obtain ⟨_,_,_,ha,he⟩ := hx
  obtain ⟨_,_,_,hb,hf⟩ := hy
  refine ⟨h.h₁.output,h.h₂.output,h.h₃.output,?_,?_⟩
  · change pointIdeal _ (first z) ⊔ pointIdeal _ (second z) = ⊤
    rw [h.h₁.ideal,h.h₂.ideal]
    have hc := h.h₃.disjoint
    change IsCoprime (pointIdeal A.lam (comp3 x)) (pointIdeal B.lam (comp3 y)) at hc
    rw [he,hf] at hc
    exact (coprime_inf (coprime_inf (Ideal.isCoprime_iff_sup_eq.mpr ha)
      (Ideal.isCoprime_iff_sup_eq.mpr (top_unique
        (hc.sup_eq.symm.le.trans (sup_le_sup inf_le_left inf_le_right))))).symm (coprime_inf
      (Ideal.isCoprime_iff_sup_eq.mpr (top_unique
        (hc.symm.sup_eq.symm.le.trans (sup_le_sup inf_le_left inf_le_right)))) (Ideal.isCoprime_iff_sup_eq.mpr hb)).symm).symm.sup_eq
  · change pointIdeal _ (third z) = pointIdeal _ (first z) ⊓ pointIdeal _ (second z)
    rw [h.h₁.ideal,h.h₂.ideal,h.h₃.ideal]
    change pointIdeal _ (comp3 x) ⊓ pointIdeal _ (comp3 y) =
      (pointIdeal _ (comp1 x) ⊓ pointIdeal _ (comp1 y)) ⊓
        (pointIdeal _ (comp2 x) ⊓ pointIdeal _ (comp2 y))
    rw [he,hf]
    ac_rfl

/-- Form all three disjoint unions after restricting to a common open
neighborhood of the dual number point. -/
theorem join_three [Algebra.FiniteType ℂ R] [IsReduced R]
    (hm : T.μ.size = A.μ.size + B.μ.size) (hn : T.ν.size = A.ν.size + B.ν.size)
    (hl : T.lam.size = A.lam.size + B.lam.size)
    {a : R} (ha : IsSMulRegular R a) (g : R →ₐ[ℂ] DualNumber ℂ)
    {x : Family A R} {y : Family B R} (hx : Charts A x) (hy : Charts B y)
    (h : CompatibleTriple A B T (residue ∘ g ∘ x) (residue ∘ g ∘ y)) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra ℂ D) (_ : Algebra.FiniteType ℂ D)
      (_ : IsReduced D) (j : R →ₐ[ℂ] D) (u : D →ₐ[ℂ] DualNumber ℂ) (z : Family T D),
      IsSMulRegular D (j a) ∧ u.comp j = g ∧ JoinedTriple A B T (j ∘ x) (j ∘ y) z := by
  obtain ⟨D₁,_,_,_,_,j₁,g₁,z₁,ha₁,hg₁,h₁⟩ := join_chart hm ha g hx.h₁ hy.h₁ h.h₁
  obtain ⟨D₂,_,_,_,_,j₂,g₂,z₂,ha₂,hg₂,h₂⟩ := join_chart hn ha₁ g₁
    (hx.h₂.map j₁.toRingHom) (hy.h₂.map j₁.toRingHom) (by
      have hh := h.h₂
      rw [← hg₁] at hh
      exact hh)
  let j₂₁ := j₂.comp j₁
  obtain ⟨D₃,_,_,_,_,j₃,g₃,z₃,ha₃,hg₃,h₃⟩ := join_chart hl ha₂ g₂
    (hx.h₃.map j₂₁.toRingHom) (hy.h₃.map j₂₁.toRingHom) (by
      have hh := h.h₃
      rw [← hg₁, ← hg₂] at hh
      exact hh)
  let j := j₃.comp j₂₁
  let z := triple (j₃ ∘ j₂ ∘ z₁) (j₃ ∘ z₂) z₃
  refine ⟨D₃,inferInstance,inferInstance,inferInstance,inferInstance,j,g₃,z,ha₃,?_,
    h₁.map (j₃.comp j₂),h₂.map j₃,h₃⟩
  rw [← hg₁, ← hg₂, ← hg₃]
  rfl

/-- The product of two reduced affine bases over the complex numbers
is reduced. Apply the product radical calculation to the zero ideal. -/
theorem product_reduced [IsReduced R] [IsReduced S] [Algebra.FiniteType ℂ S] :
    IsReduced (R ⊗[ℂ] S) := by
  have h := productIdeal_radical (K := ℂ) (⊥ : Ideal R) (⊥ : Ideal S)
  rw [Ideal.radical_bot_of_isReduced,Ideal.radical_bot_of_isReduced] at h
  have hz : productIdeal (K := ℂ) (⊥ : Ideal R) (⊥ : Ideal S) = ⊥ := by
    simp [productIdeal]
  rw [hz] at h
  exact Ideal.isRadical_bot_iff.mp (Ideal.radical_eq_iff.mp h)

/-- The two dense opens on which the child triples are disjoint graphs
give a dense open of the product, by flatness over each factor. -/
theorem product_regular {r : R} {s : S} (hr : IsSMulRegular R r) (hs : IsSMulRegular S s) :
    IsSMulRegular (R ⊗[ℂ] S) ((Algebra.TensorProduct.includeLeft : R →ₐ[ℂ] R ⊗[ℂ] S) r *
      (Algebra.TensorProduct.includeRight : S →ₐ[ℂ] R ⊗[ℂ] S) s) := by
  apply IsSMulRegular.mul
  · exact IsSMulRegular.of_flat (S := R ⊗[ℂ] S) hr
  · let e := Algebra.TensorProduct.comm ℂ R S
    have he : IsSMulRegular (S ⊗[ℂ] R) ((Algebra.TensorProduct.includeLeft : S →ₐ[ℂ] S ⊗[ℂ] R) s) :=
      IsSMulRegular.of_flat (S := S ⊗[ℂ] R) hs
    intro x y h
    apply e.injective
    apply he
    have hh := congrArg e h
    simpa [smul_eq_mul,e, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.includeLeft_apply] using hh

/-- Let the output size of each child be the sum of its input sizes, and let `x + εv` and `y + εw`
be tangent vectors of the two union correspondences. They are specializations of families over one
reduced ℂ-algebra `D` of finite type. An element `d` of `D` is a nonzerodivisor, and both children
lie on their union correspondences at each complex point where `d` is nonzero. This is the common
base used for (3) in §2 of `notes/geometric_ktt/horn_separation.md`. -/
theorem pair_base_of_size
    (ha : A.lam.size = A.μ.size + A.ν.size) (hb : B.lam.size = B.μ.size + B.ν.size) {x v : Vectors A} {y w : Vectors B}
    (hx : x ∈ zeroLocus ℂ (unionIdeal A.μ A.ν A.lam))
    (hy : y ∈ zeroLocus ℂ (unionIdeal B.μ B.ν B.lam))
    (hv : v ∈ tanAt (unionIdeal A.μ A.ν A.lam) x)
    (hw : w ∈ tanAt (unionIdeal B.μ B.ν B.lam) y) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra ℂ D) (_ : Algebra.FiniteType ℂ D)
      (_ : IsReduced D) (d : D) (g : D →ₐ[ℂ] DualNumber ℂ) (l : Family A D) (r : Family B D),
      IsSMulRegular D d ∧ Charts A l ∧ Charts B r ∧ g ∘ l = infinitesimal x v ∧
      g ∘ r = infinitesimal y w ∧
      ∀ p : D →ₐ[ℂ] ℂ, p d ≠ 0 → p ∘ l ∈ unionSet A.μ A.ν A.lam ∧
        p ∘ r ∈ unionSet B.μ B.ν B.lam := by
  obtain ⟨P,_,_,_,_,a,f,u,hr,h₁,h₂,h₃,hx',hv',hf⟩ :=
    union_base ha hx hv
  obtain ⟨Q,_,_,_,_,b,g,z,hs,k₁,k₂,k₃,hy',hw',hg⟩ :=
    union_base hb hy hw
  let D := P ⊗[ℂ] Q
  let : IsReduced D := product_reduced
  let : Algebra.FiniteType ℂ D := Algebra.FiniteType.trans (S := P) inferInstance inferInstance
  let i : P →ₐ[ℂ] D := Algebra.TensorProduct.includeLeft
  let j : Q →ₐ[ℂ] D := Algebra.TensorProduct.includeRight
  let k : D →ₐ[ℂ] DualNumber ℂ := Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _
  have hi : k.comp i = f := Algebra.TensorProduct.lift_comp_includeLeft _ _ _
  have hj : k.comp j = g := Algebra.TensorProduct.lift_comp_includeRight' _ _ _
  refine ⟨D,inferInstance,inferInstance,inferInstance,inferInstance,i a * j b,k,i ∘ u,j ∘ z,
    product_regular hr hs, ⟨h₁.map i.toRingHom,h₂.map i.toRingHom,h₃.map i.toRingHom⟩,
    ⟨k₁.map j.toRingHom,k₂.map j.toRingHom,k₃.map j.toRingHom⟩,?_,?_,?_⟩
  · change k.comp i ∘ u = _
    rw [hi,← hx',← hv']
    funext t
    exact (TrivSqZeroExt.inl_fst_add_inr_snd_eq _).symm
  · change k.comp j ∘ z = _
    rw [hj,← hy',← hw']
    funext t
    exact (TrivSqZeroExt.inl_fst_add_inr_snd_eq _).symm
  · intro p hp
    rw [map_mul,mul_ne_zero_iff] at hp
    exact ⟨hf (p.comp i) hp.1,hg (p.comp j) hp.2⟩

/-- A reduced affine base for a pair of child tangents, with a common
dense open where both are actual union graphs. -/
theorem pair_base (ha : A.One) (hb : B.One) {x v : Vectors A} {y w : Vectors B}
    (hx : x ∈ zeroLocus ℂ (unionIdeal A.μ A.ν A.lam))
    (hy : y ∈ zeroLocus ℂ (unionIdeal B.μ B.ν B.lam))
    (hv : v ∈ tanAt (unionIdeal A.μ A.ν A.lam) x)
    (hw : w ∈ tanAt (unionIdeal B.μ B.ν B.lam) y) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra ℂ D) (_ : Algebra.FiniteType ℂ D)
      (_ : IsReduced D) (d : D) (g : D →ₐ[ℂ] DualNumber ℂ) (l : Family A D) (r : Family B D),
      IsSMulRegular D d ∧ Charts A l ∧ Charts B r ∧ g ∘ l = infinitesimal x v ∧
      g ∘ r = infinitesimal y w ∧
      ∀ p : D →ₐ[ℂ] ℂ, p d ≠ 0 → p ∘ l ∈ unionSet A.μ A.ν A.lam ∧
        p ∘ r ∈ unionSet B.μ B.ν B.lam :=
  pair_base_of_size (lrCoeff_eq_one_size ha).symm (lrCoeff_eq_one_size hb).symm
    hx hy hv hw

/-- **Joining tangents at arbitrary multiplicity.** Let `A` and `B` be triples whose output size is
the sum of the input sizes, and let the three sizes of `T` be the sums of those of `A` and `B`. Let
`x` and `y` be points of their unions that are compatible with `T` (`CompatibleTriple`), and let `v`
and `w` be tangent vectors of the unions there. Then there are a point `z` of the union of `T` and a
tangent vector `t` at `z` such that, over the dual numbers, the three ideals of `(z, t)` are the
disjoint unions of those of `(x, v)` and `(y, w)`. This is used for (3) in §2 of
`notes/geometric_ktt/horn_separation.md`. -/
theorem join_tangents_of_size
    (ha : A.lam.size = A.μ.size + A.ν.size) (hb : B.lam.size = B.μ.size + B.ν.size)
    (hm : T.μ.size = A.μ.size + B.μ.size) (hn : T.ν.size = A.ν.size + B.ν.size)
    (hl : T.lam.size = A.lam.size + B.lam.size)
    {x v : Vectors A} {y w : Vectors B}
    (hx : x ∈ zeroLocus ℂ (unionIdeal A.μ A.ν A.lam))
    (hy : y ∈ zeroLocus ℂ (unionIdeal B.μ B.ν B.lam))
    (hv : v ∈ tanAt (unionIdeal A.μ A.ν A.lam) x)
    (hw : w ∈ tanAt (unionIdeal B.μ B.ν B.lam) y)
    (h : CompatibleTriple A B T x y) :
    ∃ z ∈ zeroLocus ℂ (unionIdeal T.μ T.ν T.lam),
      ∃ t ∈ tanAt (unionIdeal T.μ T.ν T.lam) z,
        JoinedTriple A B T (infinitesimal x v) (infinitesimal y w) (infinitesimal z t) := by
  obtain ⟨D,_,_,_,_,d,g,l,r,hreg,hl',hr,hx',hy',hgraph⟩ := pair_base_of_size ha hb hx hy hv hw
  have hc : CompatibleTriple A B T (residue ∘ g ∘ l) (residue ∘ g ∘ r) := by
    rw [hx',hy']
    simpa [Function.comp_def,residue,infinitesimal] using h
  obtain ⟨D',_,_,_,_,j,k,z,ha',hk,hj⟩ := join_three hm hn hl hreg g hl' hr hc
  obtain ⟨hz,ht⟩ := specialize (S := unionSet T.μ T.ν T.lam) (t := 1) ha' k (by simp) z
    (fun p hp _ => (hj.map p).graph (hgraph (p.comp j) hp).1 (hgraph (p.comp j) hp).2)
  refine ⟨_,hz,_,ht,?_⟩
  have H := hj.map k
  change JoinedTriple A B T (k.comp j ∘ l) (k.comp j ∘ r) (k ∘ z) at H
  have he : infinitesimal (residue ∘ k ∘ z) (TrivSqZeroExt.snd ∘ k ∘ z) = k ∘ z := by
    funext i
    exact TrivSqZeroExt.inl_fst_add_inr_snd_eq _
  rw [hk,hx',hy'] at H
  rw [he]
  exact H

/-- The two given tangent vectors determine a tangent on the reduced parent
union whenever the three disjoint unions are in the indicated charts. -/
theorem join_tangents (ha : A.One) (hb : B.One)
    (hm : T.μ.size = A.μ.size + B.μ.size) (hn : T.ν.size = A.ν.size + B.ν.size)
    (hl : T.lam.size = A.lam.size + B.lam.size)
    {x v : Vectors A} {y w : Vectors B}
    (hx : x ∈ zeroLocus ℂ (unionIdeal A.μ A.ν A.lam))
    (hy : y ∈ zeroLocus ℂ (unionIdeal B.μ B.ν B.lam))
    (hv : v ∈ tanAt (unionIdeal A.μ A.ν A.lam) x)
    (hw : w ∈ tanAt (unionIdeal B.μ B.ν B.lam) y)
    (h : CompatibleTriple A B T x y) :
    ∃ z ∈ zeroLocus ℂ (unionIdeal T.μ T.ν T.lam),
      ∃ t ∈ tanAt (unionIdeal T.μ T.ν T.lam) z,
        JoinedTriple A B T (infinitesimal x v) (infinitesimal y w) (infinitesimal z t) :=
  join_tangents_of_size (lrCoeff_eq_one_size ha).symm (lrCoeff_eq_one_size hb).symm
    hm hn hl hx hy hv hw h

end UnionCorr.StanleySmooth.Honeycomb
end
