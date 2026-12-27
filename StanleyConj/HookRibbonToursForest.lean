import StanleyConj.HookRibbonToursOverlay

/-!
# Detecting a forest by descending paths

For the converse in Lemma 2 of `residual_tour.md` at `3424741` we
orient each physical arc from its local X endpoint. No vertex starts
two arcs. A strictly decreasing height along the arcs implies that
the component scan used by `acyclic` succeeds. In particular the
edge list need not be sorted in order of height.
-/

namespace SymFun.HookRibbon.Circular.Tours

/-- Merging two distinct component names preserves distinctions
between all components except those two. The scan may use either
orientation of the edge. -/
theorem merge_equal {u v x y r s : ℕ} (h : (u = r ∧ v = s) ∨ (u = s ∧ v = r))
    (hx : x ≠ r)
    (he : (if x = v then u else x) = if y = v then u else y) :
    x = y ∨ (x = s ∧ y = r) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> split_ifs at he <;> omega

/-- Component scan with two invariants. Unprocessed sources have
distinct component names and each has smallest height in its component.
Merging a source into the component of its lower target preserves both. -/
theorem scan_descending {α : Type*} (edge : α → ℕ × ℕ) (src : α → ℕ)
    (height : ℕ → ℕ) (L : List α) (c : ℕ → ℕ)
    (hd : ∀ a ∈ L, ∃ y, ((edge a = (src a,y)) ∨ (edge a = (y,src a))) ∧
      height y < height (src a))
    (hn : (L.map (c ∘ src)).Nodup)
    (hm : ∀ a ∈ L, ∀ z, c (src a) = c z → height (src a) ≤ height z) :
    ((L.map edge).foldl merge (some c)).isSome = true := by
  induction L generalizing c with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨y,hy,lt⟩ := hd a List.mem_cons_self
    have ord : (c (edge a).1 = c (src a) ∧ c (edge a).2 = c y) ∨
        (c (edge a).1 = c y ∧ c (edge a).2 = c (src a)) := by
      rcases hy with h | h <;> simp [h]
    have ne : c (src a) ≠ c y := fun he => lt.not_ge (hm a List.mem_cons_self y he)
    have neq : c (edge a).1 ≠ c (edge a).2 := by rcases ord with h | h <;> omega
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hn
    let r := fun k => if k = c (edge a).2 then c (edge a).1 else k
    have fresh (x) (hx : x ∈ L.map (c ∘ src)) : x ≠ c (src a) := by
      rintro rfl
      exact ha hx
    have inj : ((L.map (c ∘ src)).map r).Nodup := by
      refine hn.map_on ?_
      intro x hx z hz eq
      exact (merge_equal ord (fresh x hx) eq).resolve_right fun h => fresh z hz h.2
    rw [List.map_cons,List.foldl_cons,show merge (some c) (edge a) = some (r ∘ c) by
      simp [merge, neq, r, Function.comp_def]]
    refine ih (r ∘ c) (fun b hb => hd _ (List.mem_cons_of_mem a hb)) ?_ ?_
    · rw [List.map_map] at inj
      exact inj
    intro b hb z eq
    have low := hm b (List.mem_cons_of_mem a hb)
    rcases merge_equal ord (fresh _ (List.mem_map_of_mem hb)) eq with he | ⟨h₁,h₂⟩
    · exact low _ he
    · exact (low y h₁).trans (lt.le.trans (hm a List.mem_cons_self z h₂.symm))

/-- A list of edges with distinct sources is acyclic if every edge
descends in a common height function, regardless of the order of the
endpoints in the list. -/
theorem acyclic_of_descending {α : Type*} (edge : α → ℕ × ℕ) (src : α → ℕ)
    (height : ℕ → ℕ) (L : List α) (hn : (L.map src).Nodup)
    (hd : ∀ a ∈ L, ∃ y, ((edge a = (src a,y)) ∨ (edge a = (y,src a))) ∧
      height y < height (src a)) : acyclic (L.map edge) = true :=
  scan_descending edge src height L id hd hn (fun _ _ _ e => le_of_eq (congrArg height e))

end SymFun.HookRibbon.Circular.Tours
