import StanleyConj.HookRibbonToursGrid

/-!
# Compatible labels exclude closed paths of physical entries

We use the matching criterion of `bdd_circular_facets.md`, §1, Theorem 2 and
the orientation in `bdd_circular_loops.md`, §4 (Codex's notes at `52e4bc7`,
unpublished). The proof works directly with `acyclic`. Each internal edge
merges two distinct classes of the chosen vertices. A closed system of
oriented paths would require at least one internal edge per vertex.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset

/-- One step of the component calculation in `acyclic`. -/
def merge (st : Option (ℕ → ℕ)) (e : ℕ × ℕ) : Option (ℕ → ℕ) :=
  st.bind fun c => if c e.1 = c e.2 then none else
    some fun z => if c z = c e.2 then c e.1 else c z

/-- A failed merge cannot be repaired by later edges. -/
theorem merge_none (L : List (ℕ × ℕ)) : L.foldl merge none = none := by
  induction L with
  | nil => rfl
  | cons e L ih => exact ih

/-- An edge internal to `V` removes at least one component value visible in `V`. -/
theorem merge_drop (V : Finset ℕ) (c : ℕ → ℕ) {x y : ℕ}
    (hx : x ∈ V) (hy : y ∈ V) (hne : c x ≠ c y) :
    (V.image (fun z => if c z = c y then c x else c z)).card < (V.image c).card := by
  apply card_lt_card
  have he : c y ∈ V.image c := mem_image_of_mem c hy
  constructor
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    split
    · exact mem_image_of_mem c hx
    · exact mem_image_of_mem c hw
  · intro h
    obtain ⟨w,_,hw⟩ := mem_image.mp (h he)
    split at hw <;> contradiction

/-- **Forest bound for any subset of vertices.** A successful scan has
strictly fewer internal edges than initially visible components on any
nonempty vertex set. Edges may have arbitrary auxiliary labels. -/
theorem forest_bound {α : Type*} (edge : α → ℕ × ℕ) (L : List α)
    (V : Finset ℕ) (hv : V.Nonempty) (c : ℕ → ℕ)
    (hs : ((L.map edge).foldl merge (some c)).isSome = true) :
    (L.filter (fun a => decide ((edge a).1 ∈ V ∧ (edge a).2 ∈ V))).length <
      (V.image c).card := by
  induction L generalizing c with
  | nil => exact card_pos.mpr (hv.image c)
  | cons a L ih =>
    have ne : c (edge a).1 ≠ c (edge a).2 := by
      intro e
      simp only [List.map_cons,List.foldl_cons] at hs
      rw [show merge (some c) (edge a) = none by simp [merge,e],merge_none] at hs
      contradiction
    let r := fun k => if k = c (edge a).2 then c (edge a).1 else k
    have h := ih (r ∘ c) (by
      simpa only [List.map_cons,List.foldl_cons,merge,Option.bind_some,ite_eq_right ne,
        Function.comp_def,r] using hs)
    by_cases he : (edge a).1 ∈ V ∧ (edge a).2 ∈ V
    · rw [List.filter_cons_of_pos (by simpa only [decide_eq_true_eq] using he),
        List.length_cons]
      exact lt_of_le_of_lt (Nat.succ_le_of_lt h) (merge_drop V c he.1 he.2 ne)
    · rw [List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using he)]
      refine lt_of_lt_of_le h ?_
      rw [← image_image]
      exact card_image_le

/-- Every orientation of a forest has a vertex with no outgoing internal
edge on any nonempty set of vertices. -/
theorem no_closed_orientation {α : Type*} (edge : α → ℕ × ℕ) (src : α → ℕ) (L : List α)
    (hs : acyclic (L.map edge) = true) (V : Finset ℕ) (hv : V.Nonempty)
    (hout : ∀ i ∈ V, ∃ a ∈ L, (edge a).1 ∈ V ∧ (edge a).2 ∈ V ∧ src a = i) : False := by
  let K := L.filter fun a => decide ((edge a).1 ∈ V ∧ (edge a).2 ∈ V)
  have hlt : K.length < V.card := by
    simpa [K] using forest_bound edge L V hv id hs
  have sub : V ⊆ (K.map src).toFinset := by
    intro i hi
    obtain ⟨a,ha,h₁,h₂,rfl⟩ := hout i hi
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨a,List.mem_filter.mpr ⟨ha,decide_eq_true ⟨h₁,h₂⟩⟩,rfl⟩)
  have hle := (card_le_card sub).trans (List.toFinset_card_le (K.map src))
  rw [List.length_map] at hle
  omega

/-- Return the endpoints of an arc to the original physical line. -/
def physicalEdge (p : ℕ) (q : Bool × ℕ × ℕ) : ℕ × ℕ :=
  if q.1 then (2*p-1-q.2.2,2*p-1-q.2.1) else q.2

/-- The X input of a path on line `s`, in the coordinates of the first
physical line. -/
def physicalX (p : ℕ) (s : Bool) (i : ℕ) : ℕ :=
  if s then 2*p-1-2*i else 2*i

/-- The orientation follows the X position of each local line, independently
of which end was selected by the stack. -/
def physicalSource (p : ℕ) (q : Bool × ℕ × ℕ) : ℕ :=
  physicalX p q.1 ((if q.2.1 % 2 = 0 then q.2.1 else q.2.2) / 2)

/-- The joined path from local X input `i` to final position `j`
corresponds to this unordered physical arc on its own line. -/
def arcAt (p : ℕ) (L : List (ℕ × ℕ)) (i j : ℕ) : Prop :=
  (2*i,2*p-1-2*j) ∈ L ∨ (2*p-1-2*j,2*i) ∈ L

/-- **No closed physical paths.** If the left and reflected right labels
are compatible, any nonempty set of physical inputs contains an input
with no arc to another member. No condition on the number of blanks is
required here. -/
theorem no_closed_physical {p : ℕ} {L R : List (ℕ × ℕ)}
    (hc : compatible p L R = true) (U : Finset (Bool × ℕ)) (hu : U.Nonempty)
    (hb : ∀ w ∈ U, w.2 < p)
    (h : ∀ w ∈ U, ∃ j, (!w.1,j) ∈ U ∧ arcAt p (if w.1 then R else L) w.2 j) :
    False := by
  let D := L.map (Prod.mk false) ++ R.map (Prod.mk true)
  let f := fun w : Bool × ℕ => physicalX p w.1 w.2
  have hd : acyclic (D.map (physicalEdge p)) = true := by
    simpa [compatible,D,List.map_map,Function.comp_def,physicalEdge] using hc
  apply no_closed_orientation (physicalEdge p) (physicalSource p) D hd (U.image f) (hu.image f)
  intro i hi
  obtain ⟨⟨s,k⟩,hw,rfl⟩ := mem_image.mp hi
  obtain ⟨j,hj,he⟩ := h (s,k) hw
  have hk := hb _ hw
  have h₁ := hb _ hj
  change k < p at hk
  change j < p at h₁
  have hf := mem_image_of_mem f hw
  have hg := mem_image_of_mem f hj
  have odd : (2*p-1-2*j) % 2 ≠ 0 := by omega
  have mirror : 2*p-1-(2*p-1-2*j) = 2*j := by omega
  have tagged (e : ℕ × ℕ) (hm : e ∈ if s then R else L) : (s,e) ∈ D := by
    cases s <;> simp [D] <;> exact hm
  rcases he with hm | hm
  · refine ⟨_,tagged _ hm,?_⟩
    cases s <;> simp [physicalEdge,physicalSource,f,physicalX,mirror] at hf hg ⊢ <;> tauto
  · refine ⟨_,tagged _ hm,?_⟩
    cases s <;> simp [physicalEdge,physicalSource,f,physicalX,mirror,odd] at hf hg ⊢ <;> tauto

end SymFun.HookRibbon.Circular.Tours
