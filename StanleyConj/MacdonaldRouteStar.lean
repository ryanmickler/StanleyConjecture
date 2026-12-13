import StanleyConj.MacdonaldRouteSeries
import StanleyConj.MacdonaldDiagonalWall

/-!
# Projecting a triangulation of the forward flow cone along one route

*Wall factorization on a single route triangulation*,
`b0e09dd:notes/bdd_route_walls.md`, §3, Theorem 3, last paragraph of
the proof. We use the integral form of a unimodular triangulation.
The pivot route is labelled by `none`. Each other route uses at most
one unit on the first pivot edge and has an edge outside the pivot.
Thus a lift whose first amount exceeds the entire off-route flow must
use the pivot in any decomposition. This gives an integral proof of
coverage without a limiting argument.
-/

noncomputable section

open Finset YoungDiagram SymFun MacCongruence UnionCorr.Windowing

namespace MacdonaldFlow.Wall

namespace Route

open Classical Cone

variable {n R d : ℕ} (P : Route n R d) {E : Type} [Fintype E] [DecidableEq E]

/-- Set every edge on P to zero, keeping all other amounts. -/
def forget : Flow n R 0 →+ Flow n R 0 where
  toFun f e := if e ∈ Set.range P.edge then 0 else f e
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; split <;> simp

/-- Deleting the path after restoration leaves every off-path amount unchanged. -/
theorem forget_restore (f : Flow n R 0) (b : Fin (d+1) → ℤ) :
    P.forget (P.restore f b) = P.forget f := by
  ext e
  change (if e ∈ Set.range P.edge then 0 else _) = if e ∈ Set.range P.edge then 0 else _
  split
  · rfl
  · next he => exact P.restore_off _ _ _ he

/-- Restoring the forgotten amounts gives the original flow. -/
theorem restore_forget (g : Flow n R 0) :
    P.restore (P.forget g) (g ∘ P.edge) = g := by
  ext e
  by_cases he : e ∈ Set.range P.edge
  · obtain ⟨h,rfl⟩ := he
    rw [P.restore_on]
    simp [forget]
  · rw [P.restore_off _ _ _ he]
    simp only [forget, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ite_eq_right he]

/-- A route presentation of the forward flow monoid. The range hypothesis
requires an integral path decomposition. The last two fields concern
single paths, independently of the choice of triangulation. -/
structure Presentation (D : (Option E → ℕ) →+ Flow n R 0) : Prop where
  /-- The designated label gives the specified path. -/
  pivot : ray D none = P.unitFlow
  /-- The rays generate exactly the integral forward flows. -/
  image : ∀ g, g ∈ Set.range D ↔ (∀ e, 0 ≤ g e) ∧ Conserved (fun e => (g e : ℝ))
  /-- Each other path uses the first path edge at most once. -/
  bound : ∀ e, ray D (some e) (P.edge 0) ≤ 1
  /-- There is an edge of that path which is outside the pivot. -/
  outside : ∀ e, ∃ i, i ∉ Set.range P.edge ∧ 0 < ray D (some e) i

/-- Insert the pivot amount t before the other path multiplicities. -/
def insertAmount (a : E → ℕ) (t : ℕ) : Option E → ℕ
  | none => t
  | some e => a e

/-- The projected generating map on all remaining labels. -/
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
/-- Projecting the generated flow depends only on the other amounts. -/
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
/-- Each generated vector is a translate in the fibre of its projection. -/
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
/-- Every nonnegative vector balanced at the unvisited positions occurs
in the projected monoid. -/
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

/-- Without the pivot, the first path amount is bounded by the total
off-path amount. Each other path adds at least one to the latter. -/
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
/-- Increasing the pivot coordinate translates a lift by the same amount. -/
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

/-- The star of a single integral triangulation tiles exactly the route
projection. Coverage uses a high lift. Uniqueness follows by adding pivot
amounts to two lifts until the full flows coincide. -/
theorem star_tiling {A : Finset (Finset (Option E))} (hA : Tiling D A) :
    Tiling (P.project D) (Cone.star A) where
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
    have hm (c : E → ℕ) (hc : live c ∈ Cone.star A) (k : ℕ) :
        live (insertAmount c (k+1)) ∈ A := by
      rw [live_pivot (show insertAmount c (k+1) none ≠ 0 from Nat.succ_ne_zero k)]
      exact mem_star.mp hc
    have eq := hA.unique _ _ (hm a ha t) (hm b hb s) (by
      rw [H.insert_translate _ _ _ hs, H.insert_translate _ _ _ ht, Nat.add_left_comm])
    exact funext fun e => congrFun eq (some e)

end Presentation

end Route

end MacdonaldFlow.Wall
