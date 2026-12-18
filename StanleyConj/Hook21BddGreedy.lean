import StanleyConj.Hook21BddCosts
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# A minimum edge cover of a path with integer demands

We implement the greedy construction in §3 of our
`notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026) on a list of distinct
vertices. The edge list may repeat an edge. Its length is exactly the
maximum weight of an independent set. Demands may be negative.
-/

namespace UnionCorr.Zeta.HookFan.Path

variable {I : Type*} [DecidableEq I]

/-- Incidence of one oriented edge at a specified vertex. -/
def incident (e : I × I) (i : I) : ℤ :=
  (if i = e.1 then 1 else 0) + (if i = e.2 then 1 else 0)

/-- The total incidence vector of a list of edges with repetitions. -/
def incidence (s : List (I × I)) (i : I) : ℤ := (s.map fun e => incident e i).sum

/-- Incidence multiplicities are always nonnegative. -/
theorem incidence_nonneg (s : List (I × I)) (i : I) : 0 ≤ incidence s i := by
  induction s with
  | nil => simp [incidence]
  | cons e s ih =>
    change 0 ≤ incident e i + incidence s i
    unfold incident
    split_ifs <;> omega

/-- Prefixing `k` copies of an edge adds `k` times its incidence vector. -/
theorem incidence_add (s : List (I × I)) (e : I × I) (k : ℕ) (i : I) :
    incidence (List.replicate k e ++ s) i = k * incident e i + incidence s i := by
  simp [incidence, List.sum_replicate]

/-- Omitting the first vertex cannot increase the independent maximum. -/
theorem optimum_tail_le (l : List ℤ) : optimum l.tail ≤ optimum l := by
  cases l with
  | nil => exact le_rfl
  | cons x l => rw [optimum, List.tail_cons]; exact le_max_left _ _

/-- A list of nonpositive demands has independent maximum zero. -/
theorem optimum_nonpositive {l : List ℤ} (h : ∀ i ∈ l, i ≤ 0) : optimum l = 0 := by
  induction l using optimum.induct with
  | case1 => rw [optimum]
  | case2 x l ih it =>
    rw [optimum, ih (fun i hi => h i (List.mem_cons_of_mem _ hi)),
      it (fun i hi => h i (List.mem_cons_of_mem _ (List.mem_of_mem_tail hi)))]
    have := h x (by simp)
    omega

/-- A prefix of zero demands has no effect on the independent maximum. -/
theorem optimum_prefix_zero (l r : List ℤ) (h : ∀ a ∈ l, a = 0) :
    optimum (l ++ r) = optimum r := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨rfl, ht⟩ := List.forall_mem_cons.mp h
    rw [List.cons_append, optimum, zero_add, max_eq_left (optimum_tail_le _), ih ht]

/-- A single edge has independent maximum one. Its two vertices are
consecutive, so an independent set cannot include both. -/
theorem edge_height (l : List I) (hl : l.Nodup) :
    l.IsChain (fun i j => optimum (l.map (incident (i,j))) = 1) := by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro i j a b he
  subst l
  obtain ⟨_, h, hd⟩ := List.nodup_append'.mp hl
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  obtain ⟨⟨hij, hi⟩, hj, _⟩ := h
  have ha : ∀ x ∈ a.map (incident (i,j)), x = 0 := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    have hd' : u ∉ i :: j :: b := hd hu
    simp only [List.mem_cons, not_or] at hd'
    simp [incident, hd'.1, hd'.2.1]
  have hb : optimum (b.map (incident (i,j))) = 0 := by
    apply optimum_nonpositive
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    have h₁ : u ≠ i := by rintro rfl; exact hi hu
    have h₂ : u ≠ j := by rintro rfl; exact hj hu
    simp [incident, h₁, h₂]
  rw [List.map_append, optimum_prefix_zero _ _ ha, List.map_cons, List.map_cons,
    optimum, optimum, List.tail_cons, hb]
  have ht := optimum_tail_le (b.map (incident (i,j)))
  rw [hb] at ht
  simp [incident, hij, Ne.symm hij]
  omega

/-- Covering the first demand with its positive part leaves a shorter
path, with exactly that much subtracted from the second demand. -/
theorem first_cost (x y : ℤ) (r : List ℤ) :
    optimum (x :: y :: r) = max x 0 + optimum ((y - max x 0) :: r) := by
  rw [optimum, optimum, List.tail_cons, optimum.eq_2 (y - max x 0)]
  omega

/-- A path of at least two distinct vertices admits a list of adjacent
edges whose incidences dominate the demands and whose length is the
independent maximum. Any relation valid on consecutive vertices holds
on each edge in the list. -/
theorem greedy {R : I → I → Prop} (l : List I) (hl : l.Nodup) (hR : l.IsChain R)
    (hlen : 2 ≤ l.length) (p : I → ℤ) :
    ∃ s : List (I × I), (∀ e ∈ s, R e.1 e.2) ∧
      (s.length : ℤ) = optimum (l.map p) ∧ ∀ i ∈ l, p i ≤ incidence s i := by
  induction l generalizing p with
  | nil => simp at hlen
  | cons x l ih =>
    cases l with
    | nil => simp at hlen
    | cons y r =>
      obtain ⟨hxy, hr⟩ := List.isChain_cons_cons.mp hR
      obtain ⟨hx, ht⟩ := List.nodup_cons.mp hl
      have hne : x ≠ y := fun h => hx (by simp [h])
      by_cases he : r = []
      · subst r
        let a := max (max 0 (p x)) (p y)
        refine ⟨List.replicate a.toNat (x,y), ?_, ?_, ?_⟩
        · intro e h
          obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
          exact hxy
        · simp only [List.length_replicate, List.map_cons, List.map_nil, optimum,
            List.tail_cons, List.tail_nil]
          unfold a
          omega
        · intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;>
            simp [incidence, incident, hne, Ne.symm hne, List.sum_replicate, a]
      let k := (p x).toNat
      let q := fun i => p i - if i = y then (k : ℤ) else 0
      have hlen' : 2 ≤ (y :: r).length := by
        have := List.length_pos_of_ne_nil he
        simp; omega
      obtain ⟨s, hs, hc, hp⟩ := ih ht hr hlen' q
      refine ⟨List.replicate k (x,y) ++ s, ?_, ?_, ?_⟩
      · intro e h
        rcases List.mem_append.mp h with h | h
        · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
          exact hxy
        · exact hs e h
      · have hm : r.map q = r.map p := by
          apply List.map_congr_left
          intro i hi
          have hiy : i ≠ y := by rintro rfl; exact (List.nodup_cons.mp ht).1 hi
          simp [q, hiy]
        rw [List.length_append, List.length_replicate, Nat.cast_add, hc, List.map_cons, hm,
          List.map_cons, List.map_cons, first_cost]
        simp [q, k]
      · intro i hi
        rw [incidence_add]
        rcases List.mem_cons.mp hi with rfl | hi
        · have := incidence_nonneg s i
          simp [incident, hne, k]
          omega
        · have := hp i hi
          simp only [q] at this
          have hix : i ≠ x := fun h => hx (h ▸ hi)
          simp only [incident, if_neg hix]
          split_ifs at * <;> simp_all only [zero_add, mul_one, mul_zero] <;> omega

end UnionCorr.Zeta.HookFan.Path
