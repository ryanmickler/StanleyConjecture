import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Projection

/-!
# A criterion for a direct summand of a module of functions

This is a general lemma for the last part of step 4 of the proof in
`notes/grojnowski_union/grassmannian_section.md`. Let `A` be a finite free commutative algebra with
a linear functional `α` such that every linear functional on `A` is multiplication by an element
followed by `α`. Let `B` be a direct summand of `A`, and let `w` be a family of elements that spans
`A`. An element `x` of `A` gives the function `t ↦ α (x * w t)`. The lemma `split_of_evaluation`
says that the functions given by the elements of `B` form a direct summand of the module of all
functions, and that this summand is isomorphic to `B`. The base can be any commutative ring.

In the application `A` is the ordered output, `B` is `firstBlockSpan`, the family `w` consists of
the labelled products, and the module of functions is `Γ`.
-/

namespace UnionCorr.Plucker

variable {S A W V : Type} [CommRing S] [CommRing A] [Algebra S A]
  [Module.Free S A] [Module.Finite S A]

/-- Suppose that every linear functional on `A` is multiplication by an element followed by `α`, and
that the family `w` spans `A`. Then there is a linear map from the module of all functions on `V` to
`A` that recovers `x` from every function whose value at `z t` is `α (x * w t)` for all `t`. Each
coordinate of `x` in a basis of `A` is a fixed linear combination of these values. -/
private theorem exists_recovery_map (w : W → A) (z : W → V) (α : Module.Dual S A)
    (hsurj : ∀ l : Module.Dual S A, ∃ x, ∀ y, α (x * y) = l y)
    (hw : Submodule.span S (Set.range w) = ⊤) :
    ∃ L : (V → S) →ₗ[S] A, ∀ (x : A) (F : V → S),
      (∀ t, α (x * w t) = F (z t)) → L F = x := by
  have heval (y : A) : ∃ φ : Module.Dual S (V → S), ∀ (x : A) (F : V → S),
      (∀ t, α (x * w t) = F (z t)) → φ F = α (x * y) := by
    have hy : y ∈ Submodule.span S (Set.range w) := hw.symm ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t, rfl⟩ := hy
      exact ⟨LinearMap.proj (z t), fun _ _ h => (h t).symm⟩
    | zero => exact ⟨0, by simp⟩
    | add y y' _ _ ih ih' =>
      obtain ⟨φ, hφ⟩ := ih
      obtain ⟨ψ, hψ⟩ := ih'
      refine ⟨φ + ψ, fun x F h => ?_⟩
      rw [LinearMap.add_apply, hφ x F h, hψ x F h, mul_add, map_add]
    | smul a y _ ih =>
      obtain ⟨φ, hφ⟩ := ih
      refine ⟨a • φ, fun x F h => ?_⟩
      rw [LinearMap.smul_apply, hφ x F h, mul_smul_comm, map_smul]
  let b := Module.Free.chooseBasis S A
  have hcoord (i : Module.Free.ChooseBasisIndex S A) :
      ∃ φ : Module.Dual S (V → S), ∀ (x : A) (F : V → S),
        (∀ t, α (x * w t) = F (z t)) → φ F = b.coord i x := by
    obtain ⟨y, hy⟩ := hsurj (b.coord i)
    obtain ⟨φ, hφ⟩ := heval y
    refine ⟨φ, fun x F h => ?_⟩
    rw [hφ x F h, mul_comm, hy]
  choose φ hφ using hcoord
  refine ⟨b.equivFun.symm.toLinearMap.comp (LinearMap.pi φ), fun x F h => ?_⟩
  apply b.equivFun.injective
  change b.equivFun (b.equivFun.symm (LinearMap.pi φ F)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact funext fun i => hφ i x F h

/-- Let `A` be a finite free commutative algebra in which every linear functional is multiplication
by an element followed by `α`. Let `B` be a submodule of `A` with a projection `r` onto it, let `w`
be a family that spans `A`, and let `z` be a surjective map to `V`. Suppose that the pullbacks along
`z` of the functions in `G` are exactly the functions `t ↦ α (x * w t)` for `x` in `B`; this is the
content of `h₁` and `h₂`. Then `G` is a direct summand of the module of all functions on `V`, and it
is isomorphic to `B`.

The proof composes the map of `exists_recovery_map` with `r`. The restriction of the composite to
`G` is bijective, so its kernel is a complement of `G`. -/
theorem split_of_evaluation (B : Submodule S A) (G : Submodule S (V → S))
    (w : W → A) (z : W → V) (α : Module.Dual S A) (hz : Function.Surjective z)
    (hsurj : ∀ l : Module.Dual S A, ∃ x, ∀ y, α (x * y) = l y)
    (hw : Submodule.span S (Set.range w) = ⊤)
    (h₁ : ∀ x ∈ B, ∃ F ∈ G, ∀ t, α (x * w t) = F (z t))
    (h₂ : ∀ F ∈ G, ∃ x ∈ B, ∀ t, α (x * w t) = F (z t))
    (r : A →ₗ[S] B) (hr : r.comp B.subtype = LinearMap.id) :
    IsComplemented G ∧ Nonempty (B ≃ₗ[S] G) := by
  obtain ⟨L, hL⟩ := exists_recovery_map w z α hsurj hw
  let f := r.comp L
  have hf (x : B) (F : V → S) (h : ∀ t, α (x.val * w t) = F (z t)) : f F = x := by
    rw [show f F = r (L F) from rfl, hL x.val F h]
    exact LinearMap.congr_fun hr x
  have heval (F : G) (t : W) : α ((f F.val).val * w t) = F.val (z t) := by
    obtain ⟨x, hx, h⟩ := h₂ F.val F.property
    rw [hf ⟨x, hx⟩ F.val h]
    exact h t
  have hbij : Function.Bijective (f.comp G.subtype) := by
    constructor
    · intro F H h
      change f F.val = f H.val at h
      apply Subtype.ext
      funext v
      obtain ⟨t, rfl⟩ := hz v
      rw [← heval F t, ← heval H t, h]
    · intro x
      obtain ⟨F, hF, h⟩ := h₁ x.val x.property
      exact ⟨⟨F, hF⟩, hf x F h⟩
  let e := LinearEquiv.ofBijective (f.comp G.subtype) hbij
  let proj := e.symm.toLinearMap.comp f
  exact ⟨⟨proj.ker, LinearMap.isCompl_of_proj (f := proj) (fun F => e.symm_apply_apply F)⟩,
    ⟨e.symm⟩⟩

end UnionCorr.Plucker
