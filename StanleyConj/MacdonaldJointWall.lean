import StanleyConj.MacdonaldCrossingWall

/-!
# The joint restriction to two diagonal walls

This module evaluates the star sum on the three-block board of
`MacdonaldCrossingWall` after restriction to the walls of two pivots, one in each diagonal
block, `MacdonaldFlow.Wall.Board.joint_wall`. It also proves the scalar identity behind the
cancellation of double poles in the crossing sum, `MacdonaldFlow.Wall.Board.joint_sub_diagonal`.

**The three-block board.** Its rows are two lists A and B and its columns two lists C and D,
each of n variables, and its boxes are the blocks AC, BC and BD. The value of a box is the
product of its row and column variables. Fix one pivot in AC and one in BD. After both pivots
are removed by their splitting coordinates, the projected lattice has the coordinates of the
two diagonal windows and one further coordinate l, the total amount in the crossing block BC.
The coordinate l does not label an endpoint, so a positive amount at l contributes no factor η.

**Lean form.** The notation of `MacdonaldCrossingWall` is used: a board
(`MacdonaldFlow.Wall.Board`) with window 𝒲, the sets ∂e and ∂S of window labels, window
variables v and v_e := ∏_{i ∈ ∂e} v_i, and the star st(·) of `MacdonaldStarProjection`. The
board is given with a window label b for the coordinate l, and the window variable v_b is the
value of the character on l. For a tiling Δ of the twice lifted map, with arbitrary additive
corrections o₁ and o₂ (`liftMap (liftMap B.margins off₂) off₁` in Lean), the twice projected
star is st(st(Δ)). The joint sum (`MacdonaldFlow.Wall.Board.jointSum`) is

  η² ∑_{S ∈ st(st(Δ))} η^{|∂S ∖ {b}|} ∏_{e ∈ S} v_e/(1 − v_e).

**Main results.**

* `MacdonaldFlow.Wall.Board.weighted_window`: for any tiling of the projection, any weights
  w on window labels and v as in `MacdonaldFlow.Wall.Board.crossing_wall`, the sum with a
  factor w_i for each window label i with a positive projected margin equals
  ∏_{e ∈ 𝒲} (1 + w_e v_e/(1 − v_e)).
* `MacdonaldFlow.Wall.Board.joint_wall`: if b is a window label, v_i ≠ 0 on the window and
  v_e ≠ 1 for every box, then the joint sum equals
  η² ∏_{i ∈ 𝒲 ∖ {b}} (1 + η v_i/(1 − v_i)) / (1 − v_b). This is equation (3) of the source,
  R_{A_i C_j} R_{B_k D_h} Ψ = η² W^{AC} W^{BD}/(1 − B_k C_j). There R_e is the restriction to
  the wall of the box e, Ψ is the face sum of `MacdonaldCrossingWall`, and W^{AC} and W^{BD}
  are the products of Ω(v_e) := (1 − z v_e)/(1 − v_e), with z := 1 − η, over the window boxes
  of the two pivots in their own blocks.
* `MacdonaldFlow.Wall.Board.joint_sub_diagonal`: for all W and for η ≠ 0 and s ≠ 1,
  (η² W²/(1 − s) − η² W²)/η = W² · η s/(1 − s). This is the computation behind (5) of the
  source.

As in `MacdonaldCrossingWall`, the identification of the star sums with restrictions to walls
is the written Lemma `lem:Rbstar` of the manuscript and is not proved here.

**Sources.** Equations (3) and (5) in §§1–2 of the note *Wall factorization on a single route
triangulation*, `bdd_route_walls.md`, on the unpushed branch `codex/bdd-circular-lattice`
(commit `b0e09dd`). On this branch the subsection "One integral triangulation" of §3, "Wall
restrictions", in `notes/inprogress/macdonald_flow_polytope/construction_record.md` records the
Lean results.
-/

noncomputable section

open Finset

namespace MacdonaldFlow.Wall

open OpenCone

namespace Board

variable {E K : Type} [DecidableEq E] [Fintype E] [Field K] (B : Board E)

/-- Let A be a tiling of the projection, let w and v be functions on E with v_i ≠ 0 on the window,
and let v_e := ∏_{i ∈ ∂e} v_i ≠ 1 for every box e. Then
∑_{S ∈ A} (∏_{i ∈ ∂S} w_i) ∏_{e ∈ S} v_e/(1 − v_e) = ∏_{e ∈ 𝒲} (1 + w_e v_e/(1 − v_e)).
The weight of a face depends only on the set of window labels with a positive projected
margin, so `MacdonaldFlow.Wall.OpenCone.Tiling.compare` replaces A by the orthant on the
window. -/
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

/-- The joint star sum after removal of two pivots:
η² ∑_{S ∈ st(st(A))} η^{|∂S ∖ {b}|} ∏_{e ∈ S} v_e/(1 − v_e). The factor η² comes from
the two pivots. The label b is the crossing coordinate l and contributes no factor η. The other
window labels are row or column margins outside the pivots and each contributes η when
positive. -/
def jointSum (A : Finset (Finset (Option (Option E)))) (b : E) (η : K) (v : E → K) : K :=
  η^2 * ∑ S ∈ OpenCone.star (OpenCone.star A), η ^ ((S.biUnion B.ends).erase b).card *
    ∏ e ∈ S, (∏ i ∈ B.ends e, v i) / (1 - ∏ i ∈ B.ends e, v i)

/-- The joint restriction (3). Let A be a tiling of the twice lifted map with arbitrary additive
corrections off₁ and off₂, let b be a window label, let v_i ≠ 0 on the window, and let
v_e ≠ 1 for every box e. Then the joint sum equals
η² ∏_{i ∈ 𝒲 ∖ {b}} (1 + η v_i/(1 − v_i)) / (1 − v_b). The twice projected star is a tiling
by two applications of `MacdonaldFlow.Wall.OpenCone.Tiling.star`, and `weighted_window` applies
with weight η away from b and weight 1 at b. This is (3) in §1 of the note `bdd_route_walls.md`
(unpushed branch `codex/bdd-circular-lattice`, commit `b0e09dd`). -/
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

/-- For η ≠ 0 and s ≠ 1, (η² W²/(1 − s) − η² W²)/η = W² · η s/(1 − s). In (5) of the note
`bdd_route_walls.md`, §2, the first term is the joint restriction of the face sum Ψ, the second
that of the product of the two diagonal master sums, and s is the value of the crossing box
at the two pivot endpoints. The right side is W² x(s) with x(s) = η s/(1 − s). -/
theorem joint_sub_diagonal (η s W : K) (hs : s ≠ 1) (hη : η ≠ 0) :
    (η^2 * W^2 / (1-s) - η^2 * W^2) / η = W^2 * (η*s/(1-s)) := by
  have h := sub_ne_zero.mpr hs.symm
  field_simp
  ring

end Board

end MacdonaldFlow.Wall
