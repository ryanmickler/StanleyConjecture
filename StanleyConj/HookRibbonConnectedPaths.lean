import StanleyConj.HookRibbonConnectedSubwords
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Shortest paths and their intermediate orders

GPT Astra 6.3, *Connectivity for a fixed matching in the hook degeneration*, unpublished,
`bdd_circular_subwords.md` at `52e4bc7`, §§3–4, equations (2) and (3). Number the objects
by their positions in the initial order, so that the final order is `d`. At intermediate
order `u`, the order relative to the final list is `d⁻¹ * u`. We distinguish reversing
the time of a word (`List.reverse`) from reversing both the letters and positions
(`mirror`). The latter converts a right block to the common direction of the two lists.
Neither available word has to be reduced.
-/

namespace SymFun.HookRibbon.Words

variable {m : ℕ} {U V : List (Fin m)} {L R : List (Fin m × Bool)}
  {u d : Equiv.Perm (Fin (m + 1))}

/-- A particular flagged realization of a prescribed reduced output. -/
def Realizes (U : List (Fin m)) (u : Equiv.Perm (Fin (m + 1))) (L : List (Fin m × Bool)) :
    Prop := L.map Prod.fst = U ∧ out L = u ∧ inv (out L) = flags L

/-- Existence of a reduced realization tests attainability. -/
theorem exists_realizes : (∃ L, Realizes U u L) ↔ Attains U u := reducedAttains_iff

/-- Reading both positions and letters backward converts the right block to the
same orientation as the top block. -/
def mirror (u : Equiv.Perm (Fin (m + 1))) := Fin.revPerm * u * Fin.revPerm

/-- The mirrored order at a position uses the reversed letter at the opposite position. -/
@[simp] theorem mirror_apply (u : Equiv.Perm (Fin (m + 1))) (x : Fin (m + 1)) :
    mirror u x = (u x.rev).rev := rfl

/-- Reading the list backward twice restores the order. -/
@[simp] theorem mirror_mirror (u : Equiv.Perm (Fin (m + 1))) : mirror (mirror u) = u := by
  ext x
  simp

/-- Reversing positions and names preserves inversion count. -/
@[simp] theorem inv_mirror (u : Equiv.Perm (Fin (m + 1))) : inv (mirror u) = inv u := by
  refine Finset.card_equiv ((Equiv.prodComm _ _).trans (Equiv.prodCongr Fin.revPerm Fin.revPerm)) ?_
  intro q
  rw [mem_invSet, mem_invSet]
  simp [Fin.rev_lt_rev]

/-- Reversing the numbering changes the index of each adjacent swap by `Fin.rev`. -/
theorem mirror_adj_mul (i : Fin m) (u : Equiv.Perm (Fin (m + 1))) :
    mirror (adj i * u) = adj i.rev * mirror u := by
  rw [mirror, mirror, adj, ← mul_assoc Fin.revPerm, Equiv.mul_swap_eq_swap_mul]
  simp only [Fin.revPerm_apply, Fin.rev_castSucc, Fin.rev_succ, mul_assoc, adj]
  rw [Equiv.swap_comm]

/-- Reversing the numbering of all available swaps mirrors the attainable outputs. -/
theorem attains_mirror_iff : Attains (U.map Fin.rev) u ↔ Attains U (mirror u) := by
  induction U generalizing u with
  | nil =>
    rw [List.map_nil, attains_nil, attains_nil]
    have h : mirror (1 : Equiv.Perm (Fin (m + 1))) = 1 := by ext; simp
    exact ⟨fun e => by rw [e, h], fun e => by rw [← mirror_mirror u, e, h]⟩
  | cons i U ih =>
    rw [List.map_cons, attains_cons, attains_cons, ih, ih, mirror_adj_mul, Fin.rev_rev]

/-- Reversing the steps in time inverts their output. -/
@[simp] theorem out_reverse (L : List (Fin m × Bool)) : out L.reverse = (out L)⁻¹ := by
  induction L with
  | nil => simp
  | cons e L ih =>
    rcases e with ⟨i, _ | _⟩ <;> simp [ih, mul_inv_rev, step, adj]

/-- Reversing the steps preserves their number of set flags. -/
@[simp] theorem flags_reverse (L : List (Fin m × Bool)) : flags L.reverse = flags L := by
  simp [flags]

/-- From any intermediate order the shortest lengths to the two ends sum to the
endpoint distance exactly when the order lies on a shortest path, equation (2). -/
def Shortest (d u : Equiv.Perm (Fin (m + 1))) : Prop :=
  inv u + inv (d⁻¹ * u) = inv d

/-- With initial, intermediate and final lists `D`, `W`, `F`, normalization gives
the distance equality of equation (2), using inversion count for relative orders. -/
theorem shortest_iff_dist (D W F : Equiv.Perm (Fin (m + 1))) :
    Shortest (D⁻¹ * F) (D⁻¹ * W) ↔
      inv (D⁻¹ * W) + inv (W⁻¹ * F) = inv (D⁻¹ * F) := by
  rw [Shortest, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left,
    ← inv_inverse (W⁻¹ * F), mul_inv_rev, inv_inv]

/-- A possible intermediate order using the two available words directed toward the cut.
The second word is already in the same numbering as the first. -/
def Middle (U V : List (Fin m)) (d u : Equiv.Perm (Fin (m + 1))) : Prop :=
  Attains U u ∧ Attains V (d⁻¹ * u) ∧ Shortest d u

/-- The first part of a reduced concatenation and the reverse of its second part
give a shortest path through the cut. Reducedness of the reversed part follows
by reversing the entire concatenation. -/
theorem shortest_of_append (ho : out (L ++ R) = d)
    (hr : inv (out (L ++ R)) = flags (L ++ R)) :
    out R.reverse = d⁻¹ * out L ∧ Shortest d (out L) := by
  have h₁ : RedFrom 1 (L ++ R) := by simpa [RedFrom] using hr
  have h₂ : RedFrom 1 (R.reverse ++ L.reverse) := by
    rw [← List.reverse_append]
    simpa only [RedFrom, one_mul, out_reverse, inv_inverse, inv_one, Nat.zero_add,
      flags_reverse] using hr
  have hl : inv (out L) = flags L := by simpa [RedFrom] using h₁.append.1
  have ht : inv (out R.reverse) = flags R := by
    simpa only [RedFrom, one_mul, inv_one, Nat.zero_add, flags_reverse] using h₂.append.1
  have he : out R.reverse = d⁻¹ * out L := by
    rw [← ho, out_append, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, out_reverse]
  refine ⟨he, ?_⟩
  rw [Shortest, ← he, hl, ht, ← ho, hr, flags_append]

/-- Proposition 5 for one colour at a fixed cut order. Two attainable relative orders
satisfy (2) exactly when a reduced subword of the joined word reaches the fixed end
with the given order at the cut. -/
theorem middle_iff_cut :
    Middle U V d u ↔ ∃ L, Realizes (U ++ V.reverse) d L ∧ out (L.take U.length) = u := by
  constructor
  · rintro ⟨hu, hv, hs⟩
    obtain ⟨A, ha, hao, har⟩ := exists_realizes.mpr hu
    obtain ⟨B, hb, hbo, hbr⟩ := exists_realizes.mpr hv
    have ho : out (A ++ B.reverse) = d := by
      rw [out_append, out_reverse, hao, hbo, mul_inv_rev, inv_inv, mul_inv_cancel_left]
    refine ⟨A ++ B.reverse, ⟨by simp [ha, hb], ho, ?_⟩, ?_⟩
    · rw [ho, flags_append, flags_reverse, ← har, ← hbr, hao, hbo]
      exact hs.symm
    · rwa [← ha, List.length_map, List.take_left]
  · rintro ⟨L, ⟨hw, ho, hr⟩, rfl⟩
    let A := L.take U.length
    let B := L.drop U.length
    have he : A ++ B = L := List.take_append_drop _ _
    obtain ⟨hb, hs⟩ := shortest_of_append (L := A) (R := B) (d := d)
      (by rwa [he]) (by rwa [he])
    refine ⟨⟨A, ?_, rfl⟩, ⟨B.reverse, ?_, hb⟩, hs⟩
    · simp only [A, List.map_take, hw, List.take_left]
    · simp only [B, List.map_reverse, List.map_drop, hw, List.drop_left, List.reverse_reverse]

/-- Equation (3) for one colour, with the intermediate order existentially quantified. -/
theorem exists_middle_iff : (∃ u, Middle U V d u) ↔ ReducedAttains (U ++ V.reverse) d := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨L, hl, _⟩ := middle_iff_cut.mp hu
    exact ⟨L, hl⟩
  · rintro ⟨L, hl⟩
    exact ⟨_, middle_iff_cut.mpr ⟨L, hl, rfl⟩⟩

end SymFun.HookRibbon.Words
