import StanleyConj.HookRibbonLargeLinkRanks

/-!
# Compression to alternating ranks

For the connected case of GPT Astra 6.3, *Integral mixed differences
for every hook by a shelling of the circular complex*,
`mixed_hook_tours.md` at `6a9e64d`, §6 (unpublished), use `h = 0` for an
X-first line and `h = 1` for a Y-first line. The two numberings are
bijections and preserve the order of all endpoints together.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Classical

variable {V : Finset ℕ} {X Y : ℕ → ℕ} {i j : ℕ}

/-- Equal interior counts imply that the two cross-colour counts
sum to the two ranks plus one, in either order of the endpoints. -/
theorem balanced_below (hx : Set.InjOn X ↑V) (hy : Set.InjOn Y ↑V)
    (ne : ∀ i ∈ V, ∀ j ∈ V, X i ≠ Y j) (hi : i ∈ V) (hj : j ∈ V)
    (eq : (V.filter fun k => insideArc (X i) (Y j) (X k)).card =
      (V.filter fun k => insideArc (X i) (Y j) (Y k)).card) :
    below V Y (X i) + below V X (Y j) = number V X i + number V Y j + 1 := by
  rcases lt_or_gt_of_ne (ne i hi j hj) with lt|lt
  · have h := below_from hx hi lt
    have g := below_other (X := Y) (fun k hk => (ne i hi k hk).symm) lt
    rw [eq] at h
    unfold number at *
    omega
  · have h := below_from hy hj lt
    have g := below_other (X := X) (fun k hk => ne k hk j hj) lt
    have sym : insideArc (X i) (Y j) = insideArc (Y j) (X i) := by
      funext z
      exact propext or_comm
    rw [sym] at eq
    rw [eq] at g
    unfold number at *
    omega

/-- An alternating compression enumerates each colour in order
and preserves the cross-colour comparisons. -/
structure Alternating (V : Finset ℕ) (X Y : ℕ → ℕ) (h : ℕ) : Prop where
  flag : h ≤ 1
  x : Set.BijOn (number V X) ↑V ↑(range V.card)
  y : Set.BijOn (number V Y) ↑V ↑(range V.card)
  xx : ∀ i ∈ V, ∀ j ∈ V, X i < X j ↔ number V X i < number V X j
  yy : ∀ i ∈ V, ∀ j ∈ V, Y i < Y j ↔ number V Y i < number V Y j
  xy : ∀ i ∈ V, ∀ j ∈ V, X i < Y j ↔ 2 * number V X i + h < 2 * number V Y j + 1 - h
  yx : ∀ i ∈ V, ∀ j ∈ V, Y i < X j ↔ 2 * number V Y i + 1 - h < 2 * number V X j + h


/-- Determine the common offset using the X and Y of least rank.
The other comparisons follow by fixing one of these two positions. -/
theorem alternating_of_balance (hx : Set.InjOn X ↑V) (hy : Set.InjOn Y ↑V)
    (nv : V.Nonempty)
    (bal : ∀ i ∈ V, ∀ j ∈ V,
      below V Y (X i) + below V X (Y j) = number V X i + number V Y j + 1) :
    ∃ h, Alternating V X Y h := by
  have mem : 0 ∈ (↑(range V.card) : Set ℕ) := mem_range.mpr (card_pos.mpr nv)
  obtain ⟨i,hi,ei⟩ := (number_bij hx).2.2 mem
  obtain ⟨j,hj,ej⟩ := (number_bij hy).2.2 mem
  have eq := bal _ hi _ hj
  refine ⟨below V Y (X i),by omega,number_bij hx,number_bij hy,
    fun _ m _ _ => (number_lt m).symm,fun _ m _ _ => (number_lt m).symm,?_,?_⟩
  · intro u hu v hv
    rw [← number_lt hu]
    have := bal _ hi _ hv
    omega
  · intro u hu v hv
    rw [← number_lt hu]
    have := bal _ hv _ hj
    omega

/-- The actual positions of a connected active set have the
alternating order of the local calculation. -/
theorem ShortGrid.alternating {p a b : ℕ} {s : Bool} {T : Finset (Site p)}
    {U : Finset (Finset (Site p))} (H : ShortGrid U T s a b)
    (conn : OneComponent (chordGraph T s a) (active T s a)) :
    ∃ h, Alternating (active T s a) (Xcoord p) (yEnd T s) h := by
  have sub : active T s a ⊆ extendedInputs p a :=
    fun _ m => mem_extendedInputs.mpr (active_line m)
  have hx := (inj_Xcoord p a).mono (coe_subset.mpr sub)
  have hy := (inj_yEnd H.ordered).mono (coe_subset.mpr sub)
  exact alternating_of_balance hx hy (card_pos.mp (by have := H.bounds; omega))
    fun _ hi _ hj => balanced_below hx hy (fun _ _ _ _ => xy_ne) hi hj
      (active_interval H.ordered conn hi hj)

end SymFun.HookRibbon.Circular.Tours.LargeLink
