import StanleyConj.MacdonaldRouteSeries
import StanleyConj.MacdonaldDiagonalWall

/-!
# Projecting a triangulation of the forward flow cone along a route

This module proves that the star of a route in an integral triangulation of the forward flow
cone is a tiling of the projected cone of that route,
`MacdonaldFlow.Wall.Route.Presentation.star_tiling`. The data needed for this are recorded in
`MacdonaldFlow.Wall.Route.Presentation`.

**Objects.** Use the forward graph `MacdonaldFlow.Forward n R 0`, its integer flows and a route
P with its projected cone, least lift b_f, translates f_ℓ and unit flow 1_P
(`MacdonaldRouteFibre`, `MacdonaldRouteSeries`). The map π_P (`MacdonaldFlow.Wall.Route.forget P`)
sets the amounts on the route edges to zero. Let E be a finite set of labels of other paths and
let D : (Option E → ℕ) → Flow n R 0 be an additive map, sending amounts of paths to flows, with
the label `none` for the route P. A route presentation (`MacdonaldFlow.Wall.Route.Presentation
P D`) consists of four conditions:

* the ray of `none` is the unit flow 1_P;
* the image of D is exactly the set of nonnegative conserved integer flows;
* every other path uses the first edge of P at most once;
* every other path uses some edge outside P.

For an amount vector a on E and ℓ ∈ ℕ, write (a, ℓ) for the amount vector on Option E with
pivot amount ℓ (`MacdonaldFlow.Wall.Route.insertAmount a ℓ`). The projected map D_P
(`MacdonaldFlow.Wall.Route.project P D`) sends a to π_P(D(a, 0)).

**Main results.**

* `MacdonaldFlow.Wall.Route.Presentation.project_range`: under a route presentation, the image
  of D_P is the projected cone of P.
* `MacdonaldFlow.Wall.Route.Presentation.generated`: every generated flow D b is a translate in
  the fibre over its projection π_P(D b).
* `MacdonaldFlow.Wall.Route.Presentation.star_tiling`: for a route presentation and a tiling A
  of D (`MacdonaldFlow.Wall.OpenCone.Tiling`), the star of `none` in A is a tiling of D_P.

**Proof of coverage.** Without the pivot, the amount on the first route edge is at most the
total amount off the route (`bound_without`), because every other path adds at most one to the
former and at least one to the latter. A lift whose first amount exceeds the total off-route
amount therefore uses the pivot in every representation. This replaces the limit argument of
the source.

**Scope.** The existence of a route presentation and of an integral triangulation for a given
graph are hypotheses. They are not constructed in Lean.

**Sources.** The last paragraph of the proof of Theorem 3 in §3 of the note *Wall factorization
on a single route triangulation*, `bdd_route_walls.md`, on the unpushed branch
`codex/bdd-circular-lattice` (commit `b0e09dd`). On this branch the subsection "The signed star
on the forward graph" of §3, "Wall restrictions", in
`notes/inprogress/macdonald_flow_polytope/construction_record.md` records the Lean results.
-/

noncomputable section

open Finset YoungDiagram SymFun MacCongruence UnionCorr.Windowing

namespace MacdonaldFlow.Wall

namespace Route

open Classical OpenCone

variable {n R d : ℕ} (P : Route n R d) {E : Type} [Fintype E] [DecidableEq E]

/-- The additive map π_P on integer flows that sets every route edge to zero and keeps the other
amounts. -/
def forget : Flow n R 0 →+ Flow n R 0 where
  toFun f e := if e ∈ Set.range P.edge then 0 else f e
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; split <;> simp

/-- Forgetting the route after restoring amounts b gives the same flow as forgetting the route in
f. -/
theorem forget_restore (f : Flow n R 0) (b : Fin (d+1) → ℤ) :
    P.forget (P.restore f b) = P.forget f := by
  ext e
  change (if e ∈ Set.range P.edge then 0 else _) = if e ∈ Set.range P.edge then 0 else _
  split
  · rfl
  · next he => exact P.restore_off _ _ _ he

/-- Restoring to π_P(g) the amounts of g on the route edges gives g back. -/
theorem restore_forget (g : Flow n R 0) :
    P.restore (P.forget g) (g ∘ P.edge) = g := by
  ext e
  by_cases he : e ∈ Set.range P.edge
  · obtain ⟨h,rfl⟩ := he
    rw [P.restore_on]
    simp [forget]
  · rw [P.restore_off _ _ _ he]
    simp only [forget, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ite_eq_right he]

/-- A route presentation of the monoid of conserved nonnegative integer flows by paths. The
additive map D sends path amounts to flows, and the label `none` is the route P. The ray of
`none` is the unit flow of P. The image of D is exactly the set of nonnegative conserved
integer flows. Every other path uses the first edge of P at most once and uses some edge
outside P. The last two conditions concern single paths and do not depend on a
triangulation. -/
structure Presentation (D : (Option E → ℕ) →+ Flow n R 0) : Prop where
  /-- The ray of the label `none` is the unit flow of the route. -/
  pivot : ray D none = P.unitFlow
  /-- The image of D is exactly the set of nonnegative conserved integer flows. -/
  image : ∀ g, g ∈ Set.range D ↔ (∀ e, 0 ≤ g e) ∧ Conserved (fun e => (g e : ℝ))
  /-- Every other path has amount at most one on the first route edge. -/
  bound : ∀ e, ray D (some e) (P.edge 0) ≤ 1
  /-- Every other path has a positive amount on some edge outside the route. -/
  outside : ∀ e, ∃ i, i ∉ Set.range P.edge ∧ 0 < ray D (some e) i

/-- The amount vector (a, ℓ) on Option E with pivot amount ℓ and amounts a on the other labels. -/
def insertAmount (a : E → ℕ) (t : ℕ) : Option E → ℕ
  | none => t
  | some e => a e

/-- The projected map D_P on amounts of the other paths: a is sent to π_P(D(a, 0)), where (a, 0)
has pivot amount zero. -/
def project (D : (Option E → ℕ) →+ Flow n R 0) : (E → ℕ) →+ Flow n R 0 where
  toFun a := P.forget (D (insertAmount a 0))
  map_zero' := by
    rw [show insertAmount (0 : E → ℕ) 0 = 0 by ext i; cases i <;> rfl, map_zero, map_zero]
  map_add' a b := by
    rw [show insertAmount (a+b) 0 = insertAmount a 0 + insertAmount b 0 by
      ext i; cases i <;> rfl, map_add, map_add]

variable {P} {D : (Option E → ℕ) →+ Flow n R 0}

namespace Presentation

variable (H : P.Presentation D)

include H

omit [Fintype E] in
/-- Under a route presentation, the projection of the flow generated by b depends only on the
amounts of b on the other paths: π_P(D b) = D_P(b|_E), where b|_E is the restriction of b to E.
The pivot ray lies on the route and is forgotten. -/
theorem project_eq (b : Option E → ℕ) :
    P.project D (fun i => b (some i)) = P.forget (D b) := by
  let a := fun i => b (some i)
  have he : b = insertAmount a 0 + b none • (Pi.single none 1 : Option E → ℕ) := by
    ext i
    cases i <;> simp [insertAmount, a]
  change P.forget (D (insertAmount a 0)) = _
  conv_rhs => rw [he, map_add, map_nsmul, map_add, map_nsmul]
  have hz : P.forget (ray D none) = 0 := by
    rw [H.pivot, unitFlow, P.forget_restore, map_zero]
  unfold ray at hz
  rw [hz, smul_zero, add_zero]

omit [Fintype E] in
/-- Under a route presentation, for every amount vector b the projection f := π_P(D b) lies in
the projected cone of P, and D b = f_ℓ is the ℓ-th translate in the fibre over f for some
ℓ ≥ 0. -/
theorem generated (b : Option E → ℕ) :
    let f := P.forget (D b)
    P.Projected f ∧ ∃ t : ℕ, D b = P.translate f t := by
  let f := P.forget (D b)
  obtain ⟨hn,hc⟩ := (H.image _).mp ⟨b,rfl⟩
  have h0 : ∀ e, 0 ≤ f e := by
    intro e
    simp only [f,forget,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    split
    · exact le_rfl
    · exact hn e
  have hz (i) : f (P.edge i) = 0 := by simp [f,forget]
  have hf : P.FeasibleLift f (D b ∘ P.edge) :=
    ⟨fun i => hn _, by dsimp only [f]; rw [P.restore_forget]; exact hc⟩
  have hp := (P.projection_iff f h0 hz).mpr ⟨_,hf⟩
  obtain ⟨t,⟨ht,he⟩,_⟩ := (P.fibre_iff hp _).mp hf
  refine ⟨hp,t.toNat,?_⟩
  unfold translate
  rw [Int.toNat_of_nonneg ht, ← funext he, P.restore_forget]

omit [Fintype E] in
/-- Under a route presentation, a flow lies in the image of the projected map if and only if it
lies in the projected cone of P. -/
theorem project_range (f : Flow n R 0) : f ∈ Set.range (P.project D) ↔ P.Projected f := by
  constructor
  · rintro ⟨a,rfl⟩
    exact (H.generated (insertAmount a 0)).1
  · intro hf
    have hc := (P.translate_lift hf 0 le_rfl).2
    obtain ⟨b,hb⟩ := (H.image (P.translate f 0)).mpr
      ⟨P.translate_nonneg hf 0, by simpa [translate] using hc⟩
    refine ⟨fun i => b (some i), ?_⟩
    rw [H.project_eq b, hb, translate, P.forget_restore]
    ext e
    by_cases he : e ∈ Set.range P.edge
    · obtain ⟨i,rfl⟩ := he
      simp [forget,hf.2.1]
    · simp only [forget, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ite_eq_right he]

/-- Under a route presentation, if b has pivot amount zero, the amount of D b on the first route
edge is at most the total of π_P(D b) over all edges. Each other path contributes at
most one to the former and at least one to the latter. -/
theorem bound_without (b : Option E → ℕ) (hb : b none = 0) :
    D b (P.edge 0) ≤ ∑ i, P.forget (D b) i := by
  have hn (e : E) : ray D (some e) (P.edge 0) ≤ ∑ i, P.forget (ray D (some e)) i := by
    obtain ⟨i, hi, hp⟩ := H.outside e
    refine (H.bound e).trans (le_trans ?_ (single_le_sum
      (f := fun j => P.forget (ray D (some e)) j) ?_ (mem_univ i)))
    · simp only [forget, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ite_eq_right hi]; omega
    · intro j _
      have h := ((H.image _).mp ⟨Pi.single (some e) 1,rfl⟩).1 j
      unfold ray
      simp [forget]
      split <;> omega
  rw [Diagonal.expand D b, Finset.sum_apply, map_sum]
  simp only [Finset.sum_apply, map_nsmul, Pi.smul_apply]
  simp only [nsmul_eq_mul]
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  cases e with
  | none => simp [hb]
  | some e =>
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hn e) (by positivity)

omit [Fintype E] in
/-- Under a route presentation, if D(a, 0) = f_ℓ is the ℓ-th translate over f, then
D(a, k) = f_{ℓ+k} for every k ≥ 0. -/
theorem insert_translate (a : E → ℕ) (f : Flow n R 0) (s : ℕ)
    (he : D (insertAmount a 0) = P.translate f s) (t : ℕ) :
    D (insertAmount a t) = P.translate f (s+t) := by
  induction t with
  | zero => exact he
  | succ t ih =>
    have h : insertAmount a (t+1) = insertAmount a t + Pi.single none 1 := by
      ext i
      cases i <;> simp [insertAmount]
    rw [h, map_add, ih, ← Nat.add_assoc, P.translate_succ]
    exact congrArg (_ + ·) H.pivot

/-- The star of a route tiles the projected cone. Under a route presentation, if A is a tiling of D,
then the star of `none` in A is a tiling of the projected map. For coverage, take the
translate whose first route amount exceeds the total off-route amount. Its representative in
A has a positive pivot amount by `bound_without`. For uniqueness, add pivot amounts to two
representatives until they generate the same flow, and apply the uniqueness of A. -/
theorem star_tiling {A : Finset (Finset (Option E))} (hA : Tiling D A) :
    Tiling (P.project D) (OpenCone.star A) where
  down := by
    intro S T hST hT
    exact mem_star.mpr (hA.down (insert_subset_insert none (image_mono some hST)) (mem_star.mp hT))
  cover := by
    intro a
    let f := P.project D a
    have hf := (H.project_range f).mp ⟨a,rfl⟩
    let t := (∑ i, f i).toNat + 1
    obtain ⟨c,hc⟩ := (H.image (P.translate f t)).mpr
      ⟨P.translate_nonneg hf t, (P.translate_lift hf t (by positivity)).2⟩
    obtain ⟨b,hb,he⟩ := hA.cover c
    have hD := he.trans hc
    have hproj : P.forget (D b) = f := by
      rw [hD, translate, P.forget_restore]
      ext i
      by_cases hi : i ∈ Set.range P.edge
      · obtain ⟨j,rfl⟩ := hi
        simp [forget,hf.2.1]
      · exact ite_eq_right hi
    have hn : b none ≠ 0 := by
      intro hz
      have h := H.bound_without b hz
      rw [hproj, hD, translate, P.restore_on, hf.2.1] at h
      have h0 := P.base_nonneg f 0
      unfold t at h
      omega
    rw [live_pivot hn] at hb
    exact ⟨fun i => b (some i),mem_star.mpr hb,(H.project_eq b).trans hproj⟩
  unique := by
    intro a b ha hb he
    obtain ⟨s,hs⟩ := (H.generated (insertAmount a 0)).2
    obtain ⟨t,ht⟩ := (H.generated (insertAmount b 0)).2
    change D (insertAmount a 0) = P.translate (P.project D a) s at hs
    change D (insertAmount b 0) = P.translate (P.project D b) t at ht
    rw [he] at hs
    have hm (c : E → ℕ) (hc : live c ∈ OpenCone.star A) (k : ℕ) :
        live (insertAmount c (k+1)) ∈ A := by
      rw [live_pivot (show insertAmount c (k+1) none ≠ 0 from Nat.succ_ne_zero k)]
      exact mem_star.mp hc
    have eq := hA.unique _ _ (hm a ha t) (hm b hb s) (by
      rw [H.insert_translate _ _ _ hs, H.insert_translate _ _ _ ht, Nat.add_left_comm])
    exact funext fun e => congrFun eq (some e)

end Presentation

end Route

end MacdonaldFlow.Wall
