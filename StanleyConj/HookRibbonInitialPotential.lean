import StanleyConj.HookRibbonToursOverlay
import StanleyConj.HookRibbonInitialShear

/-!
# Potentials and independent rescalings on a compatible overlay

Codex, `bdd_circular_loops.md` §5 (7) and the final change of signs, at
52e4bc7. The union-find test used by `compatible` permits arbitrary
increments in an abelian group. We use integer increments for the orders
and multiplicative complex units for the coefficients.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo

variable {p : ℕ} {G : Type} [AddCommGroup G]

/-- While scanning the edges one may assign any prescribed difference
across a new edge by translating one component. Earlier differences
within each old component remain unchanged. -/
theorem potential_of_scan {α : Type} (edge : α → ℕ × ℕ) (w : α → G)
    (L : List α) (c : ℕ → ℕ) (g : ℕ → G)
    (h : ((L.map edge).foldl Tours.merge (some c)).isSome = true) :
    ∃ f : ℕ → G, (∀ x y, c x = c y → f y - f x = g y - g x) ∧
      ∀ e ∈ L, f (edge e).2 - f (edge e).1 = w e := by
  induction L generalizing c g with
  | nil => exact ⟨g,fun _ _ _ => rfl,by simp⟩
  | cons e L ih =>
    let x := (edge e).1
    let y := (edge e).2
    have hn : c x ≠ c y := by
      intro he
      rw [List.map_cons,List.foldl_cons,show Tours.merge (some c) (edge e) = none by
        simp [Tours.merge,show c (edge e).1 = c (edge e).2 from he],Tours.merge_none] at h
      contradiction
    let c' := fun i => if c i = c y then c x else c i
    let g' := fun i => if c i = c y then g i + (w e + g x - g y) else g i
    obtain ⟨f,hf,hl⟩ := ih c' g' (by
      simpa only [List.map_cons,List.foldl_cons,Tours.merge,Option.bind_some,
        ite_eq_right hn,c',x,y] using h)
    refine ⟨f,?_,?_⟩
    · intro i j he
      rw [hf i j (by simp [c',he])]
      by_cases hi : c j = c y <;> simp [g',he,hi]
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · change f y - f x = _
        rw [hf x y (by simp [c'])]
        simp [g',hn]
      · exact hl a ha

/-- Arbitrary edge increments on both sides of an acyclic overlay.
The second list here already uses physical positions in increasing order. -/
theorem overlay_potential {L R : List (ℕ × ℕ)} (h : acyclic (L ++ R) = true)
    (u v : ℕ × ℕ → G) :
    ∃ f : ℕ → G, (∀ e ∈ L, f e.2 - f e.1 = u e) ∧
      ∀ e ∈ R, f e.2 - f e.1 = v e := by
  let D := L.map (Prod.mk true) ++ R.map (Prod.mk false)
  have hs : ((D.map Prod.snd).foldl Tours.merge (some id)).isSome = true := by
    have he : D.map Prod.snd = L ++ R := by simp [D,List.map_map,Function.comp_def]
    rw [he]
    exact h
  obtain ⟨f,_,hf⟩ := potential_of_scan Prod.snd (fun e => if e.1 then u e.2 else v e.2)
    D id (fun _ => 0) hs
  exact ⟨f,fun e he => hf (true,e) (by simp [D,he]),fun e he => hf (false,e) (by simp [D,he])⟩

/-- The physical endpoints of a coordinate, in directed order.
X occupies the even positions and Y the odd positions. -/
def arrowEnds : NCoord p → ℕ × ℕ
  | .A r s => (2*s.val,2*r.val+1)
  | .B r s => (2*s.val+1,2*r.val)

/-- Ordered endpoints of a coordinate as recorded by the forest test. -/
def arrowEdge (c : NCoord p) : ℕ × ℕ :=
  if sitePos (coordSite c) then arrowEnds c else (arrowEnds c).swap

/-- Second-line labels expressed in the original physical ordering. -/
def reflectedEdges (p : ℕ) (R : List (ℕ × ℕ)) :=
  R.map fun e => (2*p-1-e.2,2*p-1-e.1)

/-- The signed physical difference realizes the sign convention of the chain order. -/
theorem arrowEnds_sub (c : NCoord p) :
    ((arrowEnds c).2 : ℤ) - (arrowEnds c).1 = signedStep true c := by
  cases c with
  | A r s => rw [(signedStep_blocks r s).1]; simp [arrowEnds]
  | B r s => rw [(signedStep_blocks r s).2]; simp [arrowEnds]; omega

/-- A coordinate belongs to the matched arrows of the specified overlay. -/
def MatchedArrow (L R : List (ℕ × ℕ)) (c : NCoord p) : Prop :=
  arrowEdge c ∈ (if sitePos (coordSite c) then L else reflectedEdges p R)

/-- **Equation (7).** The compatible labels in the facet definition
admit an integer potential whose increase on every directed matched
arrow is exactly its absolute distance. -/
theorem compatible_height {L R : List (ℕ × ℕ)} (h : compatible p L R = true) :
    ∃ f : ℕ → ℤ, ∀ c : NCoord p, MatchedArrow L R c →
      f (arrowEnds c).2 - f (arrowEnds c).1 = arrowLength c := by
  obtain ⟨f,hl,hr⟩ := overlay_potential (L := L) (R := reflectedEdges p R) h
    (fun e => (e.2 : ℤ) - e.1) (fun e => (e.1 : ℤ) - e.2)
  refine ⟨f,fun c hc => ?_⟩
  have he := arrowEnds_sub c
  cases hs : sitePos (coordSite c) <;>
    simp only [MatchedArrow,arrowEdge,signedStep,hs,Bool.false_eq_true,↓reduceIte] at hc he
  · have hu := hr _ hc
    simp only [Prod.fst_swap,Prod.snd_swap] at hu
    omega
  · exact (hl _ hc).trans he

/-- Arbitrary nonzero coefficients on the two matchings arise from
a single diagonal conjugation. The ratio on the reflected side is inverted. -/
theorem compatible_units {L R : List (ℕ × ℕ)} (h : compatible p L R = true)
    (u v : ℕ × ℕ → ℂˣ) :
    ∃ f : ℕ → ℂˣ, ∀ c : NCoord p, MatchedArrow L R c →
      f (arrowEnds c).2 / f (arrowEnds c).1 =
        if sitePos (coordSite c) then u (arrowEdge c) else v (arrowEdge c) := by
  obtain ⟨f,hl,hr⟩ := overlay_potential (L := L) (R := reflectedEdges p R) h
    (fun e => Additive.ofMul (u e)) (fun e => Additive.ofMul ((v e)⁻¹))
  refine ⟨fun i => (f i).toMul,fun c hc => ?_⟩
  cases hs : sitePos (coordSite c) <;>
    simp only [MatchedArrow,arrowEdge,hs,Bool.false_eq_true,↓reduceIte] at hc ⊢
  · have he := congrArg Additive.toMul (hr _ hc)
    simpa using congrArg Inv.inv he
  · exact congrArg Additive.toMul (hl _ hc)

end SymFun.HookRibbon.Circular
