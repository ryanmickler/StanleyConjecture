import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Transport of a basis under a diagonal degeneration

Let `W₁` and `W₀` be subspaces of `ℂ^σ` of the same dimension, and give each coordinate an integer
degree. Suppose that the part of highest degree of every vector of `W₁` belongs to `W₀`. We
construct a linear isomorphism `W₁ ≃ W₀` that preserves the part of highest degree of every
vector, together with matching bases (`rank_transport`).

`GenKTTTangentTransport` applies this to the tangent spaces of the union correspondence at the
separated point and at the monomial point, with the negative vertical weights as degrees. The two
dimensions agree when (3) in §2 of `notes/geometric_ktt/horn_separation.md` is an equality.

For the proof, project the part of each degree onto the vectors of that degree in `W₀`. The
resulting map `W₁ → W₀` preserves the part of highest degree, so it is injective, and equality of
dimensions makes it surjective. It follows that vectors supported in single degrees span `W₀`. A
basis chosen from them has inverse images with no terms above the assigned degrees.
-/

noncomputable section

open Module

namespace UnionCorr.KTT

variable {σ : Type*}

/-- The part of a coordinate vector supported in degree `d` for the grading `g`. -/
def degreePart (g : σ → ℤ) (d : ℤ) : (σ → ℂ) →ₗ[ℂ] (σ → ℂ) where
  toFun x i := if g i = d then x i else 0
  map_add' x y := by
    funext i
    by_cases h : g i = d <;> simp [h]
  map_smul' c x := by
    funext i
    by_cases h : g i = d <;> simp [h]

/-- The coordinate `i` of the degree-`d` part of `x` is `x i` if `i` has degree `d`, and zero
otherwise. -/
theorem degreePart_apply (g : σ → ℤ) (d : ℤ) (x : σ → ℂ) (i : σ) :
    degreePart g d x i = if g i = d then x i else 0 := rfl

/-- The vectors `x` and `y` have the same part of highest degree: whenever `x` vanishes in all
degrees above `d`, the vectors agree in all degrees at least `d`. For finite coordinate sets,
`y` is zero if `x` is zero. -/
def SameLeadingPart (g : σ → ℤ) (x y : σ → ℂ) : Prop :=
  ∀ d : ℤ, (∀ i, d < g i → x i = 0) → ∀ i, d ≤ g i → y i = x i

/-- On a finite coordinate space, having the same part of highest degree is a symmetric
relation. -/
theorem SameLeadingPart.symm [Fintype σ] {g : σ → ℤ} {x y : σ → ℂ}
    (h : SameLeadingPart g x y) : SameLeadingPart g y x := by
  classical
  intro d hy
  have hx (i : σ) (hi : d < g i) : x i = 0 := by
    by_contra hne
    let s := Finset.univ.filter (fun j => x j ≠ 0)
    have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    obtain ⟨j, hj, hmax⟩ := s.exists_max_image g ⟨i, his⟩
    have htop (k : σ) (hk : g j < g k) : x k = 0 := by
      by_contra hk'
      exact hk.not_ge (hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩))
    exact (Finset.mem_filter.mp hj).2
      ((h (g j) htop j le_rfl).symm.trans (hy j (hi.trans_le (hmax i his))))
  exact fun i hi => (h d hx i hi).symm

/-- Project the degree-`d` component onto the subspace of `W` supported in
degree `d`. The projection fixes the component whenever it already lies in `W`. -/
private theorem exists_degree_projection (g : σ → ℤ) (W : Submodule ℂ (σ → ℂ)) (d : ℤ) :
    ∃ P : (σ → ℂ) →ₗ[ℂ] W,
      (∀ x i, g i ≠ d → (P x).val i = 0) ∧
      ∀ x, degreePart g d x ∈ W → (P x).val = degreePart g d x := by
  let U : Submodule ℂ (σ → ℂ) :=
    { carrier := {x | x ∈ W ∧ ∀ i, g i ≠ d → x i = 0}
      zero_mem' := ⟨W.zero_mem, fun _ _ => rfl⟩
      add_mem' := fun hx hy => ⟨W.add_mem hx.1 hy.1, fun i hi => by
        rw [Pi.add_apply, hx.2 i hi, hy.2 i hi, zero_add]⟩
      smul_mem' := fun c _ hx => ⟨W.smul_mem c hx.1, fun i hi => by
        rw [Pi.smul_apply, hx.2 i hi, smul_zero]⟩ }
  have hU : U ≤ W := fun _ hx => hx.1
  obtain ⟨p, hp⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨Submodule.inclusion hU ∘ₗ p ∘ₗ degreePart g d, fun x => (p (degreePart g d x)).2.2, ?_⟩
  intro x hx
  have hu : degreePart g d x ∈ U :=
    ⟨hx, fun i hi => by rw [degreePart_apply, ite_eq_right hi]⟩
  have hfix : p (degreePart g d x) = ⟨degreePart g d x, hu⟩ :=
    LinearMap.congr_fun hp ⟨_, hu⟩
  exact congrArg Subtype.val hfix

variable [Fintype σ] {W₀ W₁ : Submodule ℂ (σ → ℂ)}

/-- If vectors supported in single degrees span the subspace, choose a
homogeneous basis indexed by its dimension. -/
private theorem homogeneous_basis_of_span (g : σ → ℤ)
    (hs : ⊤ ≤ Submodule.span ℂ {x : W₀ | ∃ d : ℤ, ∀ i, g i ≠ d → x.val i = 0}) :
    ∃ (b : Basis (Fin (finrank ℂ W₀)) ℂ W₀) (δ : Fin (finrank ℂ W₀) → ℤ),
      ∀ j i, g i ≠ δ j → (b j).val i = 0 := by
  obtain ⟨s, hsub, hsp, hli⟩ := exists_linearIndependent ℂ
    {x : W₀ | ∃ d : ℤ, ∀ i, g i ≠ d → x.val i = 0}
  have h : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : s → W₀)) := by
    rw [Subtype.range_coe, hsp]
    exact hs
  let b := Basis.mk hli h
  let e := b.indexEquiv (finBasis ℂ W₀)
  choose δ hδ using fun j : s => hsub j.property
  refine ⟨b.reindex e, δ ∘ e.symm, fun j => ?_⟩
  simp only [Basis.reindex_apply, b, Basis.mk_apply, Function.comp_apply]
  exact hδ (e.symm j)

/-- Transport of a basis under a diagonal degeneration. Let `W₁` and `W₀` have the same
dimension. Suppose that whenever a vector of `W₁` vanishes in all degrees above `d`, its
degree-`d` part belongs to `W₀`. This is a condition on the highest nonzero degree only, since
for larger `d` the degree-`d` part is zero.

Then there is a linear isomorphism `e : W₁ ≃ W₀` preserving the part of highest degree of every
vector. There are also bases `b₁` of `W₁` and `b₀` of `W₀` and degrees `δ` such that `e` maps
`b₁ j` to `b₀ j`, the vector `b₁ j` vanishes in all degrees above `δ j`, and `b₀ j` is the
degree-`δ j` part of `b₁ j`. -/
theorem rank_transport (g : σ → ℤ) (hr : finrank ℂ W₀ = finrank ℂ W₁)
    (hlead : ∀ x ∈ W₁, ∀ d : ℤ, (∀ i, d < g i → x i = 0) → degreePart g d x ∈ W₀) :
    ∃ e : W₁ ≃ₗ[ℂ] W₀, (∀ x : W₁, SameLeadingPart g x (e x)) ∧
      ∃ (b₁ : Basis (Fin (finrank ℂ W₀)) ℂ W₁) (b₀ : Basis (Fin (finrank ℂ W₀)) ℂ W₀)
        (δ : Fin (finrank ℂ W₀) → ℤ), ∀ j, e (b₁ j) = b₀ j ∧
          (∀ i, δ j < g i → (b₁ j).val i = 0) ∧
          (b₀ j).val = degreePart g (δ j) (b₁ j) := by
  classical
  choose P hsupport hfix using exists_degree_projection g W₀
  let D := Finset.univ.image g
  let T : W₁ →ₗ[ℂ] W₀ := ∑ d ∈ D, (P d).comp W₁.subtype
  have hT (x : W₁) : SameLeadingPart g x (T x) := by
    intro d hx i hi
    have hmem := hlead x x.property (g i) (fun k hk => hx k (hi.trans_lt hk))
    have hiD : g i ∈ D := Finset.mem_image_of_mem g (Finset.mem_univ i)
    unfold T
    rw [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply,
      Finset.sum_eq_single_of_mem (g i) hiD]
    · rw [LinearMap.comp_apply, Submodule.subtype_apply, hfix _ _ hmem, degreePart_apply,
        ite_eq_left rfl]
    · exact fun d' _ hd' => hsupport d' x i (Ne.symm hd')
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have h := (hT x).symm
    rw [hx] at h
    exact Subtype.ext (funext fun i => h (g i) (fun _ _ => rfl) i le_rfl)
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr.symm).mp hinj
  let e := LinearEquiv.ofBijective T ⟨hinj, hsurj⟩
  have hs : ⊤ ≤ Submodule.span ℂ {x : W₀ | ∃ d : ℤ, ∀ i, g i ≠ d → x.val i = 0} := by
    intro y _
    obtain ⟨x, rfl⟩ := hsurj y
    unfold T
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun d _ => Submodule.subset_span ⟨d, hsupport d x⟩
  obtain ⟨b, δ, hb⟩ := homogeneous_basis_of_span g hs
  refine ⟨e, hT, b.map e.symm, b, δ, fun j => ?_⟩
  rw [Basis.map_apply, LinearEquiv.apply_symm_apply]
  have he : SameLeadingPart g (e.symm (b j)) (e (e.symm (b j))) := hT _
  rw [LinearEquiv.apply_symm_apply] at he
  have hagree := he.symm (δ j) (fun i hi => hb j i hi.ne')
  refine ⟨rfl, fun i hi => (hagree i hi.le).trans (hb j i hi.ne'), ?_⟩
  funext i
  rw [degreePart_apply]
  split
  next hi => exact (hagree i hi.ge).symm
  next hi => exact hb j i hi

end UnionCorr.KTT

end
