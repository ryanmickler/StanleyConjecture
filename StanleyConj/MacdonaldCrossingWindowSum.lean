import StanleyConj.MacdonaldWallInterpolation

/-!
# The crossing sum as a sum of window products

This module combines the interpolation of `MacdonaldWallInterpolation` with the crossing wall
formula of `MacdonaldCrossingWall`. Under explicit hypotheses on a family of faces, the
crossing sum equals η times the sum over the crossing boxes e of x(t v_e) times the window
product at e, `MacdonaldFlow.Wall.Crossing.crossingSum_eq`.

**Objects.** The notation of `MacdonaldWallInterpolation` is used: E is a finite set of boxes
with values v : E → K, C ⊆ E is the set of crossing boxes, A is a family of faces with
coefficients f, m_r(t) is the monomial of the box r when C is scaled by t, x(m) := η m/(1 − m),
Σ_C(t) is the crossing sum and R_e is the wall value at e. Boards are those of
`MacdonaldCrossingWall`, with window 𝒲, the sets ∂S of window labels and the star st(·). For a
box e, E ∖ {e} (`MacdonaldFlow.Wall.Crossing.Rest e`) is the set of the other boxes, and A_e
(`MacdonaldFlow.Wall.Crossing.pointed A e`) is the same family of faces with e relabelled as the
pivot `none`. The structure `MacdonaldFlow.Wall.Crossing.Data A C f η v` provides, for each
crossing box e,

* a board on the other boxes (`MacdonaldFlow.Wall.Board`), recording the window of e and the
  window labels of the endpoints of each box;
* a tiling of the lifted map of that board by A_e;
* the coefficient f(S ∪ {e}) = η^{|∂S| + 1 − |S|} for every face S of the star of A_e, where
  the exponent is the number of components of a forest face;
* the rectangle identity at the wall of e: at t = 1/v_e, the monomial of each other box is the
  product of the monomials of its window labels.

The window value of e with board B (`MacdonaldFlow.Wall.Crossing.windowValue C η v e B`) is
w_e := ∏_{i ∈ 𝒲} (1 + x(m_i(1/v_e))).

**Main results.**

* `MacdonaldFlow.Wall.Crossing.atWall_eq_product`: under the hypotheses of one entry of the
  data, R_e = η w_e. This is `MacdonaldFlow.Wall.Board.forestStar_eq` after the faces
  containing e are matched with the star of A_e.
* `MacdonaldFlow.Wall.Crossing.crossingSum_eq`: given the data, if all v_e are nonzero, the
  values on C are pairwise distinct, v_e ≠ 1 for e ∉ C and t v_e ≠ 1 for e ∈ C, then
  Σ_C(t) = η ∑_{e ∈ C} x(t v_e) w_e.

The existence of the data for the two-position board of the source is not proved in Lean. It
is an explicit hypothesis.

**Sources.** Theorem 2, equation (4), in §2 of the note *Wall factorization on a single route
triangulation*, `bdd_route_walls.md`, on the unpushed branch `codex/bdd-circular-lattice`
(commit `b0e09dd`), where the window value at the crossing box (i, j) is the product P_j Q_i
defined there. On this branch
the subsection "One integral triangulation" of §3, "Wall restrictions", in
`notes/inprogress/macdonald_flow_polytope/construction_record.md` records the Lean result.
-/

noncomputable section

open Finset

namespace MacdonaldFlow.Wall

namespace Crossing

open OpenCone

variable {E K : Type} [Fintype E] [DecidableEq E] [Field K]

/-- The boxes other than e. -/
abbrev Rest (e : E) := {r : E // r ≠ e}

/-- The map from Option (Rest e) to E that sends the pivot `none` to e and every other label to
itself. -/
def restore (e : E) : Option (Rest e) → E
  | none => e
  | some r => r.val

/-- The pointed family A_e: the family A of faces written with e relabelled as the pivot `none`,
that is, the subsets of Option (Rest e) whose image in E lies in A. -/
def pointed (A : Finset (Finset E)) (e : E) : Finset (Finset (Option (Rest e))) :=
  univ.filter fun S => S.image (restore e) ∈ A

/-- The face of E obtained from a set S of other boxes by adding e. -/
def includePivot (e : E) (S : Finset (Rest e)) : Finset E :=
  insert e (S.image Subtype.val)

/-- A set S of boxes other than e lies in the star of the pointed family if and only if S ∪ {e}
lies in A. -/
theorem mem_pointed_star (A : Finset (Finset E)) (e : E) (S : Finset (Rest e)) :
    S ∈ OpenCone.star (pointed A e) ↔ includePivot e S ∈ A := by
  simp [pointed, includePivot, image_image, Function.comp_def, restore]

omit [Fintype E] in
/-- Removing e from S ∪ {e} gives the image of S in E. -/
theorem erase_pivot (e : E) (S : Finset (Rest e)) :
    (includePivot e S).erase e = S.image Subtype.val := by
  have h : e ∉ S.image Subtype.val := by
    intro he
    obtain ⟨r, _, hr⟩ := mem_image.mp he
    exact r.property hr
  exact erase_insert h

/-- The value at the wall of a crossing box e is η times its window product. Let B be a board on
the boxes other than e, with window 𝒲, let the pointed family A_e be a tiling of the lifted
map of B, let f(S ∪ {e}) = η^{|∂S| + 1 − |S|} for every face S of the star of A_e, and at
t = 1/v_e let the monomial of each other box be the product of the monomials of its window
labels. If these monomials are nonzero on the window and differ from 1 for every box other
than e, then R_e = η ∏_{i ∈ 𝒲} (1 + x(m_i(1/v_e))). The faces of A containing e correspond to
the star of A_e, and `MacdonaldFlow.Wall.Board.forestStar_eq` evaluates the sum. -/
theorem atWall_eq_product (A : Finset (Finset E)) (C : Finset E) (f : Finset E → K)
    (η : K) (v : E → K) (e : E) (B : Board (Rest e))
    (hA : Tiling (liftMap B.margins B.off) (pointed A e))
    (hf : ∀ S ∈ OpenCone.star (pointed A e),
      f (includePivot e S) = η ^ ((S.biUnion B.ends).card + 1 - S.card))
    (hw : ∀ r : Rest e, mon C v (v e)⁻¹ r.val =
      ∏ i ∈ B.ends r, mon C v (v e)⁻¹ i.val)
    (hn : ∀ i ∈ B.window, mon C v (v e)⁻¹ i.val ≠ 0)
    (hd : ∀ r : Rest e, mon C v (v e)⁻¹ r.val ≠ 1) :
    atWall A C f η v e =
      η * ∏ i ∈ B.window, (1 + series η (mon C v (v e)⁻¹ i.val) 1) := by
  let y : Rest e → K := fun i => mon C v (v e)⁻¹ i.val
  have hne : ∀ r, (∏ i ∈ B.ends r, y i) ≠ 1 := by
    intro r
    exact (hw r) ▸ hd r
  have hp := B.forestStar_eq hA η y hn hne
  simp only [series, one_mul]
  refine Eq.trans ?_ hp
  symm
  apply sum_bij (fun S _ => includePivot e S)
  · intro S hS
    exact mem_filter.mpr ⟨(mem_pointed_star A e S).mp hS, mem_insert_self _ _⟩
  · intro S _ T _ hST
    have he := congrArg (fun U : Finset E => U.erase e) hST
    simp only [erase_pivot] at he
    exact (image_injective Subtype.val_injective) he
  · intro T hT
    obtain ⟨hA', he⟩ := mem_filter.mp hT
    let S := univ.filter fun r : Rest e => r.val ∈ T
    have hs : includePivot e S = T := by
      ext r
      rw [includePivot, mem_insert, mem_image]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact he
        · exact (mem_filter.mp hi).2
      · intro hr
        by_cases h : r = e
        · exact Or.inl h
        · exact Or.inr ⟨⟨r, h⟩, mem_filter.mpr ⟨mem_univ _, hr⟩, rfl⟩
    exact ⟨S, (mem_pointed_star A e S).mpr (hs.symm ▸ hA'), hs⟩
  · intro S hS
    rw [hf S hS, erase_pivot, prod_image Subtype.val_injective.injOn]
    congr 1
    refine prod_congr rfl fun r _ => ?_
    simp only [series, one_mul, hw r, y]


/-- The data of a crossing board in the splitting coordinates of each crossing pivot: for every
crossing box e, a board on the other boxes, a tiling of its lifted map by the pointed family
A_e, the forest coefficients f(S ∪ {e}) = η^{|∂S| + 1 − |S|} on the star of A_e, and the
rectangle identities for the monomials at t = 1/v_e. -/
structure Data (A : Finset (Finset E)) (C : Finset E) (f : Finset E → K)
    (η : K) (v : E → K) where
  /-- For each crossing box e, a board on the other boxes recording the window of e and the
  window labels of the endpoints of each box. -/
  board : ∀ e ∈ C, Board (Rest e)
  /-- For each crossing box e, the pointed family is a tiling of the lifted map of its board,
  whose first coordinate is the splitting coordinate of e. -/
  tiling : ∀ e (he : e ∈ C), Tiling (liftMap (board e he).margins (board e he).off)
    (pointed A e)
  /-- The coefficient of S ∪ {e} is η^{|∂S| + 1 − |S|}. The exponent is the number of
  components of the forest face, counted with the pivot. -/
  coeff : ∀ e (he : e ∈ C) S, S ∈ OpenCone.star (pointed A e) →
    f (includePivot e S) = η ^ ((S.biUnion (board e he).ends).card + 1 - S.card)
  /-- At t = 1/v_e the monomial of every other box is the product of the monomials of its
  window labels. -/
  rect : ∀ e (he : e ∈ C) (r : Rest e), mon C v (v e)⁻¹ r.val =
    ∏ i ∈ (board e he).ends r, mon C v (v e)⁻¹ i.val

/-- The window value w_e of the crossing box e with board B: ∏_{i ∈ 𝒲} (1 + x(m_i(1/v_e))),
where 𝒲 is the window of B. In §2 of the note `bdd_route_walls.md` this is P_j Q_i at the
crossing box (i, j). -/
def windowValue (C : Finset E) (η : K) (v : E → K) (e : E) (B : Board (Rest e)) :=
  ∏ i ∈ B.window, (1 + series η (mon C v (v e)⁻¹ i.val) 1)

/-- The crossing sum as a sum of window products, equation (4) of Theorem 2 in §2 of the note
`bdd_route_walls.md` (unpushed branch `codex/bdd-circular-lattice`, commit `b0e09dd`). Given
the data `Data A C f η v`, suppose v_e ≠ 0 for every box, the values on C are pairwise
distinct, v_e ≠ 1 for e ∉ C and t v_e ≠ 1 for e ∈ C. Then Σ_C(t) = η ∑_{e ∈ C} x(t v_e) w_e,
where w_e is the window value at e. The proof applies `interpolation` and evaluates each wall
value by `atWall_eq_product`. -/
theorem crossingSum_eq {A : Finset (Finset E)} {C : Finset E} {f : Finset E → K}
    {η : K} {v : E → K} (data : Data A C f η v)
    (hv : ∀ e, v e ≠ 0) (hinj : Set.InjOn v ↑C) (hd : ∀ e ∉ C, v e ≠ 1)
    (t : K) (ht : ∀ e ∈ C, t * v e ≠ 1) :
    crossingSum A C f η v t = η *
      ∑ e ∈ C.attach, series η (v e.val) t * windowValue C η v e.val (data.board e e.property) := by
  rw [interpolation _ _ _ _ _ _ (fun e _ => hv e) hinj ht, ← sum_attach C, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have hn (i : Rest e.val) : mon C v (v e.val)⁻¹ i.val ≠ 0 := by
    unfold mon
    split
    · exact mul_ne_zero (inv_ne_zero (hv _)) (hv _)
    · exact hv _
  have hne (r : Rest e.val) : mon C v (v e.val)⁻¹ r.val ≠ 1 := by
    unfold mon
    split
    next hr =>
      intro heq
      apply r.property
      apply hinj hr e.property
      calc
        v r.val = v e.val * ((v e.val)⁻¹ * v r.val) := by rw [← mul_assoc, mul_inv_cancel₀ (hv _), one_mul]
        _ = v e.val := by rw [heq, mul_one]
    next hr => exact hd _ hr
  rw [atWall_eq_product A C f η v e.val (data.board e e.property) (data.tiling e e.property)
    (data.coeff e e.property) (data.rect e e.property) (fun i _ => hn i) hne, mul_left_comm]
  rfl

end Crossing

end MacdonaldFlow.Wall
