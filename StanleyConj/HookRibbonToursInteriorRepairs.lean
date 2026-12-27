import StanleyConj.HookRibbonToursInteriorSites
import StanleyConj.HookRibbonToursTriangle

/-!
# The single-line repair theorem

For positive residual ranks, the switches of Lemma 3 of GPT Astra 6.3,
*A Boolean interval partition of the residual circular complex*,
unpublished `residual_tour.md` at `8709e14`, §3, all give largest
supports. In ordinary ranks we test whether the proposed switch
would join the two extras. No opposite-side compatibility is assumed
for either of the new supports.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Equiv Finset

variable {p a b : ℕ} {F : Finset (Site p)} {x : Site p}

/-- The entries before a contact are the same in its ridge word. -/
theorem erase_entry (F : Finset (Site p)) (x : Site p) (c : Bool) :
    entry (F.erase x) x c = entry F x c := by
  unfold entry port
  rw [pos_before F x le_rfl]

/-- **The single-line triangle in both rank conventions.**
If a nonfixed comparison has no same-label repair, choose a third
nonfixed path. Each of the other two transpositions can be realized
by a crossing of the ridge. For ordinary ranks the resulting support
is asserted only when the transposition does not pair the extras. -/
theorem nonfixed_switches (hp : p ≤ a+b+1)
    (hf : lineSupport F (side x) ∈ supports p a b) (hx : x ∈ F)
    (non : ∀ c, onLine p a (entry F x c)) (no : ¬ LineRepair a b F x) :
    let R := F.erase x
    let s := side x
    let i := entry R x false
    let j := entry R x true
    ∃ k, onLine p a k ∧ k ≠ i ∧ k ≠ j ∧
      ∀ c, ∃ y, side y = s ∧ y ∉ R ∧ changeAt R y = swap (entry R x c) k ∧
        ((p = a+b+1 → pos R s (length p) (swap (entry R x c) k a) ≠ p+a) →
          lineSupport (insert y R) s ∈ supports p a b) := by
  let R := F.erase x
  have line (c : Bool) : onLine p a (entry R x c) := by
    unfold R; rw [erase_entry]; exact non c
  obtain ⟨ord,k,lk,ki,kj,c,d⟩ := crossing_triangle hf hx rfl rfl rfl rfl
    (line false) (line true) no
  refine ⟨k,lk,ki,kj,?_⟩
  intro e
  cases e
  · exact switch_of_interleaving hp hf hx rfl rfl ord (line false) lk ki.symm c
  · exact switch_of_interleaving hp hf hx rfl rfl ord (line true) lk kj.symm d

/-- **All three repairs for residual ranks.** Every comparison of
two nonfixed paths has a same-label repair or the triangle of
switches. Both additional switches give supports of the required
ranks. The proof applies whenever `p ≤ a+b`. -/
theorem nonfixedRepairs_holds (hp : p ≤ a+b) : NonfixedRepairs p a b := by
  intro F hf x hx non
  let u := if side x then b else a
  let v := if side x then a else b
  have le : p ≤ u+v := by unfold u v; split <;> omega
  by_cases h : LineRepair u v F x
  · exact .inl h
  obtain ⟨k,lk,ki,kj,sw⟩ := nonfixed_switches (Nat.le_succ_of_le le)
    (paired_line hf (side x)) hx non h
  let R := F.erase x
  have av (c : Bool) : AvailableSwitch u v R (side x) (entry R x c) k := by
    obtain ⟨y,sy,absent,e,valid⟩ := sw c
    exact ⟨y,sy,absent,valid (fun eq => (Nat.not_succ_le_self _ (eq ▸ le)).elim),e⟩
  exact .inr ⟨_,_,k,entry_bound R x false,entry_bound R x true,lk.1,entries_ne R x,
    ki.symm,kj.symm,rfl,av false,av true⟩

end SymFun.HookRibbon.Circular.Tours
