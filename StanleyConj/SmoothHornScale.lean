import StanleyConj.SmoothHornIncidence

/-!
# Restricting a vector field to the fixed locus

The argument in §3 of `notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026)
uses the degree-one part of a Hamiltonian. For the algebraic separation
argument we only need a field preserving the fixed locus and changing a
given invariant linear function. We successively eliminate the moving
coordinates of the field on that locus by diagonal conjugation.
-/

noncomputable section
namespace UnionCorr.StanleySmooth.Horn.Flow
open MvPolynomial
variable {σ : Type} [Fintype σ]

/-- Coordinatewise scaling by nonzero complex numbers. -/
def scale (c : σ → ℂˣ) (x : σ → ℂ) : σ → ℂ := fun i => c i * x i

/-- The substitution representing the same diagonal action on polynomials. -/
def substScale (c : σ → ℂˣ) (i : σ) : Poly σ := C (c i : ℂ) * X i

omit [Fintype σ] in
/-- Evaluating the substitution amounts to acting on the point. -/
theorem eval_scale (c : σ → ℂˣ) (x : σ → ℂ) (f : Poly σ) :
    eval x (aeval (substScale c) f) = eval (scale c x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q ih jh => simp only [map_add, ih, jh]
  | mul_X p i ih => simp only [map_mul, ih, aeval_X, eval_X, substScale, eval_C, scale]

omit [Fintype σ] in
/-- The substitutions associated with inverse scalings cancel. -/
theorem scale_cancel (c : σ → ℂˣ) (x : σ → ℂ) : scale c⁻¹ (scale c x) = x := by
  funext i
  simp [scale]

/-- Conjugation by a diagonal change of variables. -/
def conjugate (c : σ → ℂˣ) (H : σ → Poly σ) (i : σ) : Poly σ :=
  C (c i : ℂ) * aeval (substScale c⁻¹) (H i)

/-- Differentiating after a change of coordinates agrees with applying
the conjugate field before the same substitution. -/
theorem along_scale (c : σ → ℂˣ) (H : σ → Poly σ) (f : Poly σ) :
    along H (aeval (substScale c) f) =
      aeval (substScale c) (along (conjugate c H) f) := by
  apply along_subst
  intro i
  have he : aeval (substScale c) (aeval (substScale c⁻¹) (H i)) = H i :=
    MvPolynomial.funext fun x => by rw [eval_scale, eval_scale, scale_cancel]
  rw [conjugate, map_mul, he]
  simp [substScale, along_mul, along_C, along_X]

/-- Conjugation preserves tangency whenever both scalings preserve
the set used to define the vanishing ideal. -/
theorem stable_conjugate {S : Set (σ → ℂ)} {c : σ → ℂˣ} {H : σ → Poly σ}
    (hf : Set.MapsTo (scale c) S S) (hb : Set.MapsTo (scale c⁻¹) S S)
    (h : Stable H (vanishingIdeal ℂ S)) :
    Stable (conjugate c H) (vanishingIdeal ℂ S) := by
  intro f h₁
  have hs : aeval (substScale c) f ∈ vanishingIdeal ℂ S := by
    rw [mem_vanishingIdeal_iff]
    intro p hp
    rw [aeval_eq_eval, eval_scale]
    exact mem_vanishingIdeal_iff.mp h₁ _ (hf hp)
  have he := h _ hs
  rw [along_scale, mem_vanishingIdeal_iff] at he
  rw [mem_vanishingIdeal_iff]
  intro p hp
  have ht := he _ (hb hp)
  rw [aeval_eq_eval, eval_scale, show scale c (scale c⁻¹ p) = p by
    simpa only [inv_inv] using scale_cancel c⁻¹ p] at ht
  exact ht

/-- Subtract a scalar multiple of the original field from its conjugate. -/
def remove (c : σ → ℂˣ) (H : σ → Poly σ) (i j : σ) : Poly σ :=
  conjugate c H j - C (c i : ℂ) * H j

/-- The elimination step preserves tangency. -/
theorem stable_remove {S : Set (σ → ℂ)} {c : σ → ℂˣ} {H : σ → Poly σ}
    (hf : Set.MapsTo (scale c) S S) (hb : Set.MapsTo (scale c⁻¹) S S)
    (h : Stable H (vanishingIdeal ℂ S)) (i : σ) :
    Stable (remove c H i) (vanishingIdeal ℂ S) := by
  intro f h₁
  have he : along (remove c H i) f = along (conjugate c H) f - C (c i : ℂ) * along H f := by
    rw [along, along, along, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [remove, mul_sub, mul_left_comm _ (C _)]
  rw [he]
  exact Ideal.sub_mem _ (stable_conjugate hf hb h f h₁) (Ideal.mul_mem_left _ _ (h f h₁))

omit [Fintype σ] in
/-- On the fixed locus each component of the new field is multiplied
by the difference of two eigenvalues. In particular component `i` is zero. -/
theorem eval_remove {c : σ → ℂˣ} (H : σ → Poly σ) (i : σ)
    {p : σ → ℂ} (hp : p ∈ fixed (fun j => c j ≠ 1)) :
    eval p ∘ remove c H i = scale c (eval p ∘ H) - (c i : ℂ) • (eval p ∘ H) := by
  have he : scale c⁻¹ p = p := by
    funext j
    by_cases hj : c j = 1
    · simp [scale, hj]
    · simp [scale, hp j hj]
  funext j
  simp only [Function.comp_apply, remove, conjugate, map_sub, map_mul, eval_C,
    eval_scale, he, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, scale]

/-- A tangent field detected at zero by an invariant linear form
can be chosen to preserve the diagonal action's fixed locus. Each step zeros a moving
coordinate and rescales the other components on the fixed locus. -/
theorem restrict_field {S : Set (σ → ℂ)} {c : σ → ℂˣ} {H : σ → Poly σ}
    (hf : Set.MapsTo (scale c) S S) (hb : Set.MapsTo (scale c⁻¹) S S)
    (L : Module.Dual ℂ (σ → ℂ)) (hL : ∀ x, L (scale c x) = L x)
    (h : Stable H (vanishingIdeal ℂ S)) (hd : L (eval 0 ∘ H) ≠ 0) :
    ∃ G, Stable G (vanishingIdeal ℂ S) ∧ L (eval 0 ∘ G) ≠ 0 ∧
      Stable G (vanishingIdeal ℂ (fixed (fun i => c i ≠ 1))) := by
  classical
  let F := fun i => c i ≠ 1
  have hi (s : Finset σ) : ∃ G, Stable G (vanishingIdeal ℂ S) ∧ L (eval 0 ∘ G) ≠ 0 ∧
      ∀ p ∈ fixed F, ∀ j ∈ s, F j → eval p (G j) = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨H,h,hd,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨G,hg,hg',hs⟩ := ih
      by_cases hi : c i = 1
      · refine ⟨G,hg,hg',fun p hp j hj hj' => hs p hp j ?_ hj'⟩
        exact (Finset.mem_insert.mp hj).resolve_left (fun e => hj' (e.symm ▸ hi))
      refine ⟨remove c G i, stable_remove hf hb hg i, ?_, ?_⟩
      · have hn : (1 : ℂ) - c i ≠ 0 :=
          sub_ne_zero.mpr fun e => hi (Units.ext e.symm)
        rw [eval_remove G i (show (0 : σ → ℂ) ∈ fixed F from fun _ _ => rfl),
          map_sub, map_smul, hL, smul_eq_mul, ← one_sub_mul]
        exact mul_ne_zero hn hg'
      · intro p hp j hj hj'
        change (eval p ∘ remove c G i) j = _
        rw [eval_remove G i hp]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp [scale]
        · simp [scale, hs p hp j hj hj']
  obtain ⟨G,hg,hg',hv⟩ := hi Finset.univ
  exact ⟨G, hg, hg', stable_fixed fun p hp i => hv p hp i (Finset.mem_univ _)⟩

end UnionCorr.StanleySmooth.Horn.Flow
