import StanleyConj.HookRibbonInitialStaircase

/-!
# Combining the row cuts of the antichains

For the one-rectangle test of Codex, `bdd_circular_facets.md` §2,
Lemma 3 at 52e4bc7 (unpublished). The upper bounds are in the specified
monomial order. Equality on each prescribed cell is equality of actual
exponent vectors, so the resulting substitution works with an arbitrary
final tie order.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset
open scoped MonomialOrder

variable {E : Type} {p n r : ℕ} {m : MonomialOrder E}

/-- Sum the inequalities of all the cuts. The extra column cost
accounts for the row multiset in `sum_cutRow`. -/
theorem DiagMonge.separate {X : Fin (n+1) → Fin (n+1) → E →₀ ℕ}
    (hm : DiagMonge m X) {A : Fin (n+1) → Fin (n+1) → Prop} (ha : GridAntichain A) :
    ∃ (B : E →₀ ℕ) (u v : Fin (n+1) → E →₀ ℕ), ∀ i j,
      (u i + v j ≼[m] B + X i j) ∧ (A i j → u i + v j = B + X i j) := by
  obtain ⟨k,hk⟩ := ha.cuts
  let c (j : Fin (n+1)) := ∑ h : Fin n, X h.castSucc j
  let d (h : Fin n) := X h.castSucc (k h) + X h.succ (k h)
  let U (i : Fin (n+1)) (h : Fin n) := X (cutRow h i) (k h)
  let V (j : Fin (n+1)) (h : Fin n) := cutCol X h (k h) j
  let b := (∑ h, d h) + ∑ j, c j
  let u (i : Fin (n+1)) := ∑ h, U i h
  let v (j : Fin (n+1)) := (∑ h, V j h) + X 0 j + ∑ a ∈ univ.erase j, c a
  refine ⟨b,u,v,fun i j => ?_⟩
  let t := X 0 j + ∑ a ∈ univ.erase j, c a
  have hu : u i + v j = (∑ h, (U i h + V j h)) + t := by
    rw [sum_add_distrib]
    unfold u v t
    ac_rfl
  have hb : b + X i j = (∑ h, (d h + X (cutRow h i) j)) + t := by
    unfold b t
    conv_rhs => lhs; rw [sum_add_distrib]
    rw [← add_sum_erase _ c (mem_univ j),
      show (∑ h, d h) + (∑ h, X (cutRow h i) j) +
        (X 0 j + ∑ a ∈ univ.erase j, c a) =
        (∑ h, d h) + (X 0 j + ∑ h, X (cutRow h i) j) + ∑ a ∈ univ.erase j, c a by ac_rfl,
      sum_cutRow (fun i => X i j) i]
    unfold c
    ac_rfl
  rw [hu,hb]
  constructor
  · rw [map_add _ _ t,map_add _ _ t,map_sum,map_sum]
    exact add_le_add_left (sum_le_sum fun h _ => hm.cut h i (k h) j) _
  · intro h
    exact congrArg (· + t) (sum_congr rfl fun a _ => cut_eq X _ _ _ _ (hk a i j h))

/-- All r rank-one substitutions can use a common translation B.
The input may include empty antichains. -/
theorem DiagMonge.layers {X : Fin p → Fin p → E →₀ ℕ}
    (hm : DiagMonge m X) {A : Fin r → Fin p → Fin p → Prop} (ha : ∀ k, GridAntichain (A k)) :
    ∃ (B : E →₀ ℕ) (u v : Fin r → Fin p → E →₀ ℕ), ∀ k i j,
      (u k i + v k j ≼[m] B + X i j) ∧ (A k i j → u k i + v k j = B + X i j) := by
  cases p with
  | zero => exact ⟨0,0,0,fun _ i => Fin.elim0 i⟩
  | succ n =>
    choose b u v h using fun k => hm.separate (ha k)
    refine ⟨∑ k, b k,fun k i => u k i + ∑ a ∈ univ.erase k, b a,v,fun k i j => ?_⟩
    rw [← add_sum_erase _ b (mem_univ k),add_right_comm (u k i),add_right_comm (b k)]
    refine ⟨?_,fun he => by rw [(h k i j).2 he]⟩
    simp only [map_add]
    have he := (h k i j).1
    rw [map_add,map_add] at he
    exact add_le_add_left he _

end SymFun.HookRibbon.Circular
