import StanleyConj.HookRibbonLargeLinkHexagon
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range

/-!
# First returns to the six directed triangle inputs

For the two disks in GPT Astra 6.3, *Integral mixed differences for every hook
by a shelling of the circular complex*, `mixed_hook_tours.md` at `6a9e64d`,
Theorem 7, §6, and *A Boolean interval partition of the residual circular
complex*, `residual_tour.md` at `559f43b`, §5 (unpublished), discard every
whole-word traversal outside the six input slots. A common projection to
the next named slot suffices for all completions and all possible cuts.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink.Hexagon

variable {α : Type*} {e : Input → α} {f : α → α} {π : α → Input}
  {r : Input → Input} {p : Choice}

/-- A visit from any start reaches any specified slot in finitely many steps. -/
def Transitive (f : α → α) : Prop := ∀ x y, ∃ n : ℕ, f^[n] x = y

/-- The next named input, counting the current input if named.
Away from the six names the projection does not change along the orbit. -/
structure Projection (e : Input → α) (f : α → α) (π : α → Input) : Prop where
  named : ∀ u, π (e u) = u
  skip : ∀ z, (∀ u, z ≠ e u) → π (f z) = π z

/-- Take the first hit of the six names in one completed tour.
No bound on the number of intervening slots is needed. -/
theorem projection_exists (inj : Function.Injective e) (cy : Transitive f) :
    ∃ π, Projection e f π := by
  classical
  have hit (z : α) : ∃ n : ℕ, ∃ u, f^[n] z = e u := by
    obtain ⟨n, h⟩ := cy z (e (false,0))
    exact ⟨n, _, h⟩
  let m := fun z => Nat.find (hit z)
  choose π hπ using fun z => Nat.find_spec (hit z)
  change ∀ z, f^[m z] z = e (π z) at hπ
  refine ⟨π, ?_, ?_⟩
  · intro u
    have zero : m (e u) = 0 :=
      Nat.eq_zero_of_le_zero (Nat.find_min' (hit _) ⟨u, rfl⟩)
    apply inj
    rw [← hπ, zero, Function.iterate_zero_apply]
  · intro z out
    have le : m z ≤ m (f z) + 1 := Nat.find_min' (hit z)
      ⟨π (f z), by rw [Function.iterate_succ_apply, hπ]⟩
    have ge : m (f z) + 1 ≤ m z := by
      have hz := hπ z
      cases he : m z with
      | zero => rw [he, Function.iterate_zero_apply] at hz; exact (out _ hz).elim
      | succ n =>
        rw [he, Function.iterate_succ_apply] at hz
        exact Nat.succ_le_succ (Nat.find_min' (hit (f z)) ⟨_,hz⟩)
    apply inj
    rw [← hπ, ← hπ, le.antisymm ge, Function.iterate_succ_apply]

/-- Changing the outgoing edges of named slots does not change the
first-hit rule at any slot, including the initial cut. -/
theorem Projection.transfer {g : α → α} (h : Projection e f π)
    (eq : ∀ z, (∀ u, z ≠ e u) → g z = f z) : Projection e g π :=
  ⟨h.named, fun z out => by rw [eq z out, h.skip z out]⟩

/-- In a completed tour, one named input leads to the next by the two
switches followed by the common exterior. -/
structure Compression (e : Input → α) (f : α → α) (π : α → Input)
    (r : Input → Input) (p : Choice) : Prop extends Projection e f π where
  advance : ∀ u, π (f (e u)) = step r p u

/-- For any prefix of the full tour, the projected endpoint is obtained
by some number of compressed steps. Each earlier compressed step was
actually taken at a slot strictly before the endpoint. -/
theorem Compression.prefix (h : Compression e f π r p) (z : α) (n : ℕ) :
    ∃ k : ℕ, π (f^[n] z) = (step r p)^[k] (π z) ∧
      ∀ i < k, ∃ j < n, f^[j] z = e ((step r p)^[i] (π z)) := by
  induction n with
  | zero => exact ⟨0, rfl, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  | succ n ih =>
    obtain ⟨k, eq, old⟩ := ih
    rw [Function.iterate_succ_apply']
    by_cases m : ∃ u, f^[n] z = e u
    · obtain ⟨u, hu⟩ := m
      rw [hu, h.named] at eq
      refine ⟨k+1, by rw [hu, h.advance, Function.iterate_succ_apply', ← eq], ?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · obtain ⟨j,hj,hj'⟩ := old i lt
        exact ⟨j, by omega, hj'⟩
      · exact ⟨n, by omega, by rw [← eq, hu]⟩
    · refine ⟨k, (h.skip _ (not_exists.mp m)).trans eq, ?_⟩
      intro i hi
      obtain ⟨j,hj,hj'⟩ := old i hi
      exact ⟨j, by omega, hj'⟩

/-- Compressing a full orbit still gives a single circuit. -/
theorem Compression.circuit (h : Compression e f π r p) (cy : Transitive f) :
    Circuit r p := by
  intro u v
  obtain ⟨n, hn⟩ := cy (e u) (e v)
  obtain ⟨k, hk, _⟩ := h.prefix (e u) n
  rw [hn, h.named, h.named] at hk
  exact ⟨k, hk.symm⟩

/-- The least hitting time on the six names is strictly below six.
A repeated input before it would shorten the path. -/
theorem Circuit.mem (cy : Circuit r p) (root u : Input) : u ∈ visits r root p := by
  classical
  let g := step r p
  let n := Nat.find (cy root u)
  have hit : g^[n] root = u := Nat.find_spec (cy root u)
  have ne (i j : ℕ) (lt : i < j) (hj : j ≤ n) (eq : g^[i] root = g^[j] root) :
      False := by
    apply Nat.find_min (cy root u) (show n-j+i < n by omega)
    change g^[n-j+i] root = u
    rw [Function.iterate_add_apply, eq, ← Function.iterate_add_apply, Nat.sub_add_cancel hj, hit]
  have inj : Function.Injective (fun i : Fin (n+1) => g^[i.val] root) := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with lt | e | gt
    · exact (ne _ _ lt (by omega) eq).elim
    · exact Fin.ext e
    · exact (ne _ _ gt (by omega) eq.symm).elim
  have bound := Fintype.card_le_of_injective _ inj
  simp [Input] at bound
  exact List.mem_map.mpr ⟨n, List.mem_range.mpr (by omega), hit⟩

/-- The first index in the six-entry visit list gives the named input. -/
theorem Circuit.at_index (cy : Circuit r p) (root u : Input) :
    (step r p)^[(visits r root p).idxOf u] root = u := by
  have h := List.getElem_idxOf (List.idxOf_lt_length_of_mem (cy.mem root u))
  simp only [visits, List.getElem_map, List.getElem_range] at h
  exact h

/-- The first index of a name is at most any hitting time. -/
theorem Circuit.index_le (cy : Circuit r p) (root : Input) (k : ℕ) :
    (visits r root p).idxOf ((step r p)^[k] root) ≤ k := by
  have mem := cy.mem root ((step r p)^[k] root)
  by_cases h : k < 6
  · apply Nat.le_of_lt_succ
    rw [← List.mem_take_iff_idxOf_lt mem]
    simp only [visits, ← List.map_take, List.take_range]
    exact List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩
  · have lt := List.idxOf_lt_length_of_mem mem
    exact lt.le.trans (by simp [visits]; omega)

/-- Each visit to a later name in the compressed order has an earlier
visit to the other name in the full traversal. This compares the two
contact inputs even if the cut itself is a named input. -/
theorem Compression.earlier (h : Compression e f π r p) (cy : Transitive f)
    {z : α} {u v : Input} (lt : (visits r (π z) p).idxOf u < (visits r (π z) p).idxOf v)
    {n : ℕ} (hn : f^[n] z = e v) : ∃ j < n, f^[j] z = e u := by
  obtain ⟨k, eq, old⟩ := h.prefix z n
  rw [hn, h.named] at eq
  have le := (h.circuit cy).index_le (π z) k
  rw [← eq] at le
  obtain ⟨j,hj,he⟩ := old _ (lt.trans_le le)
  rw [(h.circuit cy).at_index] at he
  exact ⟨j,hj,he⟩

end SymFun.HookRibbon.Circular.Tours.LargeLink.Hexagon
