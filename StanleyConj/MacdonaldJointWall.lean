import StanleyConj.MacdonaldCrossingWall

/-!
# The joint diagonal wall

*Wall factorization on a single route triangulation*,
`b0e09dd:notes/bdd_route_walls.md`, §1, (3).
After both diagonal pivots are removed, one additional orthant
coordinate measures the total l crossing between the two blocks.
It does not label a new endpoint. Its positive amounts have weight
one, giving 1/(1−s) in place of the usual window factor.
-/

noncomputable section

open Finset

namespace MacdonaldFlow.Wall

open Cone

namespace Board

variable {E K : Type} [DecidableEq E] [Fintype E] [Field K] (B : Board E)

/-- Evaluate a projected tiling with an arbitrary weight for each
positive endpoint. The support of the margin determines the weight. -/
theorem weighted_window {A : Finset (Finset E)} (hA : Tiling B.margins A)
    (w v : E → K) (hv : ∀ e ∈ B.window, v e ≠ 0)
    (hne : ∀ e, (∏ i ∈ B.ends e, v i) ≠ 1) :
    (∑ S ∈ A, (∏ i ∈ S.biUnion B.ends, w i) *
      ∏ e ∈ S, (∏ i ∈ B.ends e, v i) / (1 - ∏ i ∈ B.ends e, v i)) =
    ∏ e ∈ B.window, (1 + w e * v e / (1 - v e)) := by
  have h := hA.compare B.window_tiling (B.character v)
    (by simp [character]) (B.character_add v hv)
    (fun e => by rw [B.character_ray]; exact hne e)
    (fun S => ∏ i ∈ S.biUnion B.ends, w i) (fun S => ∏ i ∈ S, w i)
    (fun _ _ _ hb he => by rw [B.support_eq he (mem_powerset.mp hb)])
  simp only [B.character_ray] at h
  rw [h, prod_one_add]
  refine sum_congr rfl fun S hS => ?_
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun e he => by
    rw [B.axis e (mem_powerset.mp hS he), prod_singleton, mul_div_assoc]

/-- The double star sum after removing both pivots. The axis b is the
crossing amount. All other axes record nonpivot row or column margins. -/
def jointSum (A : Finset (Finset (Option (Option E)))) (b : E) (η : K) (v : E → K) : K :=
  η^2 * ∑ S ∈ Cone.star (Cone.star A), η ^ ((S.biUnion B.ends).erase b).card *
    ∏ e ∈ S, (∏ i ∈ B.ends e, v i) / (1 - ∏ i ∈ B.ends e, v i)

/-- Joint restriction (3) in the two integral splitting coordinates.
The remaining window is the union of the two ordinary diagonal windows.
The factor at the distinguished coordinate has no extra η. -/
theorem joint_wall {A : Finset (Finset (Option (Option E)))}
    {off₁ : (Option E → ℕ) →+ ℕ} {off₂ : (E → ℕ) →+ ℕ}
    (hA : Tiling (liftMap (liftMap B.margins off₂) off₁) A)
    {b : E} (hb : b ∈ B.window) (η : K) (v : E → K)
    (hv : ∀ e ∈ B.window, v e ≠ 0)
    (hne : ∀ e, (∏ i ∈ B.ends e, v i) ≠ 1) :
    B.jointSum A b η v =
      η^2 * (∏ i ∈ B.window.erase b, (1 + η * v i / (1 - v i))) / (1 - v b) := by
  let w : E → K := fun e => if e ≠ b then η else 1
  have hw (T : Finset E) : (∏ i ∈ T, w i) = η ^ (T.erase b).card := by
    have he : T.filter (fun i => i ≠ b) = T.erase b := by ext; simp [and_comm]
    unfold w
    rw [← prod_filter, he, prod_const]
  have he := B.weighted_window hA.star.star w v hv hne
  simp only [hw] at he
  have hn : 1 - v b ≠ 0 := by
    have h := hne b
    rw [B.axis b hb, prod_singleton] at h
    exact sub_ne_zero.mpr h.symm
  rw [jointSum, he, ← prod_erase_mul _ _ hb]
  have hp : (∏ i ∈ B.window.erase b, (1 + w i * v i / (1 - v i))) =
      ∏ i ∈ B.window.erase b, (1 + η * v i / (1 - v i)) :=
    prod_congr rfl fun i hi => by simp [w, (mem_erase.mp hi).1]
  rw [hp, show w b = 1 by simp [w], one_mul]
  field_simp
  ring

/-- The double-pole coefficient of the crossing part, after subtracting
the product of the two independent diagonal blocks. The parameter s
is the value at the crossing of the two pivot endpoints. -/
theorem joint_sub_diagonal (η s W : K) (hs : s ≠ 1) (hη : η ≠ 0) :
    (η^2 * W^2 / (1-s) - η^2 * W^2) / η = W^2 * (η*s/(1-s)) := by
  have h := sub_ne_zero.mpr hs.symm
  field_simp
  ring

end Board

end MacdonaldFlow.Wall
