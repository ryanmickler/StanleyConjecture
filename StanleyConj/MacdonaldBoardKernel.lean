import StanleyConj.MacdonaldWallInterpolation

/-!
# The crossing sum from window products

*Wall factorization on a single route triangulation*,
`b0e09dd:notes/bdd_route_walls.md`, §2, Theorem 2, (4).
Each choice of pivot gives splitting coordinates on the same set of faces.
This file joins the geometric evaluation of each star to interpolation.
The hypotheses describe the integer tiling, forest coefficients and the
rectangle rule in each coordinate system.
-/

noncomputable section

open Finset

namespace MacdonaldFlow.Wall

namespace Crossing

open Cone

variable {E K : Type} [Fintype E] [DecidableEq E] [Field K]

/-- All labels other than the pivot. -/
abbrev Rest (e : E) := {r : E // r ≠ e}

/-- Restore the label of the distinguished box. -/
def restore (e : E) : Option (Rest e) → E
  | none => e
  | some r => r.val

/-- Express the same family of faces with the pivot labelled by none. -/
def pointed (A : Finset (Finset E)) (e : E) : Finset (Finset (Option (Rest e))) :=
  univ.filter fun S => S.image (restore e) ∈ A

/-- Reinsert the pivot in a projected face. -/
def includePivot (e : E) (S : Finset (Rest e)) : Finset E :=
  insert e (S.image Subtype.val)

/-- Projected faces are indexed by the faces containing the pivot. -/
theorem mem_pointed_star (A : Finset (Finset E)) (e : E) (S : Finset (Rest e)) :
    S ∈ Cone.star (pointed A e) ↔ includePivot e S ∈ A := by
  simp [pointed, includePivot, image_image, Function.comp_def, restore]

omit [Fintype E] in
/-- Erasing the pivot gives the original image of the projected face. -/
theorem erase_pivot (e : E) (S : Finset (Rest e)) :
    (includePivot e S).erase e = S.image Subtype.val := by
  have h : e ∉ S.image Subtype.val := by
    intro he
    obtain ⟨r, _, hr⟩ := mem_image.mp he
    exact r.property hr
  exact erase_insert h

/-- Evaluate the star at a crossing box of a globally labelled board.
The coefficient counts components by the forest identity. The rectangle
rule gives the projected monomial of each box at the wall. -/
theorem atWall_eq_product (A : Finset (Finset E)) (C : Finset E) (f : Finset E → K)
    (η : K) (v : E → K) (e : E) (B : Board (Rest e))
    (hA : Tiling (liftMap B.margins B.off) (pointed A e))
    (hf : ∀ S ∈ Cone.star (pointed A e),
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


/-- A common crossing board, expressed in splitting coordinates at
each crossing pivot. The input records incidence, integral coordinates,
the number of components and the rank-one rectangle identities. -/
structure Data (A : Finset (Finset E)) (C : Finset E) (f : Finset E → K)
    (η : K) (v : E → K) where
  /-- Nonpivot incidence for each crossing. -/
  board : ∀ e ∈ C, Board (Rest e)
  /-- Integral triangulation in the splitting coordinates of each pivot. -/
  tiling : ∀ e (he : e ∈ C), Tiling (liftMap (board e he).margins (board e he).off)
    (pointed A e)
  /-- Forest component exponent, including the pivot. -/
  coeff : ∀ e (he : e ∈ C) S, S ∈ Cone.star (pointed A e) →
    f (includePivot e S) = η ^ ((S.biUnion (board e he).ends).card + 1 - S.card)
  /-- On the wall each monomial is the product of its projected endpoints. -/
  rect : ∀ e (he : e ∈ C) (r : Rest e), mon C v (v e)⁻¹ r.val =
    ∏ i ∈ (board e he).ends r, mon C v (v e)⁻¹ i.val

/-- Product of 1+x on the pivot window. -/
def windowValue (C : Finset E) (η : K) (v : E → K) (e : E) (B : Board (Rest e)) :=
  ∏ i ∈ B.window, (1 + series η (mon C v (v e)⁻¹ i.val) 1)

/-- Theorem 2, equation (4), with the crossing coefficient displayed as
the product on the window. Both the crossing sum and the window are
computed from the same integral triangulation. -/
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
