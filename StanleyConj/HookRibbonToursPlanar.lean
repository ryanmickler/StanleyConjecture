import StanleyConj.HookRibbonToursExtended

/-!
# Noncrossing on the extended line

We prove the planarity of the extended pairing used in Codex's unpublished
`bdd_circular_ridges.md`, §3 at `52e4bc7`. Physical arcs come from the
stack. The two exposed positions must occur in X, Y order, since otherwise
the prefix before the exposed Y has too few Y positions to accommodate the
X positions there. This permits rotating the extra X to the front as in
`mixed_hook_tours.md`, §3 at `6a9e64d` (unpublished).
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset

variable {p a b i j k l : ℕ} {S : Finset (LSite p)}

/-- An extended X before an exposed Y must be paired to an earlier Y
if it corresponds to a physical arc. Here `j` is the reversed Y index. -/
theorem before_exposed (h : S ∈ supports p a b)
    (hi : i < p) (hj : j < p) (hij : i < p-j)
    (he : exitPos S (p+i) < p) (free : ¬ Paired (label S) (2*p-1-2*j)) :
    j < exitPos S (p+i) := by
  rcases (exitPos_iff_arcAt_general h hi he).mp rfl with arc | arc
  · by_contra! bad
    rcases bad.eq_or_lt with eq | lt
    · exact free ⟨_,arc,.inr (by simp [eq])⟩
    · exact free ((label_matching S).inside _ arc _ (by dsimp; omega) (by dsimp; omega))
  · have lt : 2*p-1-2*exitPos S (p+i) < 2*i := ((label_matching S).arc _ arc).1
    omega

/-- An exposed X lies before an exposed Y. This treats the two
nonphysical arcs without any connectivity hypothesis. -/
theorem exposed_order (h : S ∈ supports p a b)
    (hi : i < p) (hk : k < p) (hj : j < p) (e : exitPos S k = j)
    (hb : p ≤ exitPos S (p+i)) : i < p-j := by
  by_contra! bad
  have free := exposed_y h hk hj e
  have inj : (range (p-j)).card ≤ (Ico (j+1) p).card := by
    apply card_le_card_of_injOn (fun x => exitPos S (p+x))
    · intro x hx
      have hx' := mem_range.mp hx
      have hx : x < p := by omega
      have he : exitPos S (p+x) < p := by
        by_contra! ge
        have eq := (exitPos S).injective
          ((exitPos_extra_general h hx ge).trans (exitPos_extra_general h hi hb).symm)
        omega
      exact mem_Ico.mpr ⟨before_exposed h hx hj hx' he free,he⟩
    · intro x _ y _ eq
      exact Nat.add_left_cancel ((exitPos S).injective eq)
  rw [card_range,Nat.card_Ico] at inj
  omega

/-- Strict betweenness, independent of endpoint order. -/
def insideArc (x y z : ℕ) := (x < z ∧ z < y) ∨ (y < z ∧ z < x)

/-- Both endpoints of the second arc are on the same side of the first. -/
def uncrossed (x y u v : ℕ) := insideArc x y u ↔ insideArc x y v

/-- For four distinct endpoints, interchanging the two arcs preserves
the noncrossing test. -/
theorem uncrossed_symm {x y u v : ℕ} (a : x ≠ u) (b : x ≠ v) (c : y ≠ u) (d : y ≠ v)
    (h : uncrossed x y u v) : uncrossed u v x y := by
  unfold uncrossed insideArc at *
  omega

/-- A physical arc separates neither endpoint of a second distinct
physical arc from its partner. -/
theorem stack_uncrossed {x y u v : ℕ} (h : (x,y) ∈ label S) (g : (u,v) ∈ label S)
    (a : x ≠ u) (b : x ≠ v) (c : y ≠ u) (d : y ≠ v) : uncrossed x y u v := by
  have m := label_matching S
  have l : x < y := (m.arc _ h).1
  have r : u < v := (m.arc _ g).1
  have e : x < u → u < y → v < y := m.planar _ h _ g
  have e' : u < x → x < v → y < v := m.planar _ g _ h
  unfold uncrossed insideArc
  omega

/-- A physical arc cannot separate the ends of any other extended
path, including a path using an extra blank. -/
theorem physical_uncrossed (h : S ∈ supports p a b)
    (hi : i < p) (hk : k < 2*p) (ne : p+i ≠ k) (hj : exitPos S (p+i) < p) :
    uncrossed (Xcoord p (p+i)) (Ycoord p (exitPos S (p+i)))
      (Xcoord p k) (Ycoord p (exitPos S k)) := by
  have arc := (exitPos_iff_arcAt_general h hi hj).mp rfl
  have inj := (exitPos S).injective.ne ne
  have forbid (z : ℕ) (free : ¬ Paired (label S) z) :
      ¬ insideArc (2*i) (2*p-1-2*exitPos S (p+i)) z := by
    intro he
    apply free
    unfold insideArc at he
    rcases arc with e | e
    · have lt : 2*i < 2*p-1-2*exitPos S (p+i) := ((label_matching S).arc _ e).1
      exact (label_matching S).inside _ e z (by dsimp; omega) (by dsimp; omega)
    · have lt : 2*p-1-2*exitPos S (p+i) < 2*i := ((label_matching S).arc _ e).1
      exact (label_matching S).inside _ e z (by dsimp; omega) (by dsimp; omega)
  by_cases low : k < p
  · by_cases ly : exitPos S k < p
    · have := forbid _ (exposed_y h low ly rfl)
      unfold uncrossed Xcoord Ycoord insideArc at *
      omega
    · unfold uncrossed Xcoord Ycoord insideArc
      omega
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt low)
  by_cases ly : exitPos S (p+l) < p
  · have arc' := (exitPos_iff_arcAt_general h (show l < p by omega) ly).mp rfl
    have u : uncrossed (2*i) (2*p-1-2*exitPos S (p+i)) (2*l) (2*p-1-2*exitPos S (p+l)) := by
      rcases arc with e | e <;> rcases arc' with f | f <;>
        have g := stack_uncrossed e f (by omega) (by omega) (by omega) (by omega) <;>
        unfold uncrossed insideArc at * <;> omega
    unfold uncrossed Xcoord Ycoord insideArc at *
    omega
  · have := forbid _ (exposed_x h (le_of_not_gt ly))
    unfold uncrossed Xcoord Ycoord insideArc at *
    omega

/-- The extended matching is noncrossing after rotating the extra
X to the first position. -/
theorem extended_uncrossed (h : S ∈ supports p a b)
    (hi : onLine p a i) (hk : onLine p a k) (ne : i ≠ k) :
    uncrossed (Xcoord p i) (Ycoord p (exitPos S i)) (Xcoord p k) (Ycoord p (exitPos S k)) := by
  have nx := x_ne hi hk ne
  have ny := y_ne h hi hk ne
  by_cases left : p ≤ i ∧ exitPos S i < p
  · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le left.1
    exact physical_uncrossed h (by have := hi.1; omega) hk.1 ne left.2
  by_cases right : p ≤ k ∧ exitPos S k < p
  · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le right.1
    exact uncrossed_symm nx.symm xy_ne xy_ne.symm ny.symm
      (physical_uncrossed h (by have := hk.1; omega) hi.1 ne.symm right.2)
  have aux (u v : ℕ) (hu : onLine p a u) (hv : v < p)
      (hj : exitPos S v < p) (hb : p ≤ exitPos S u) (ge : p ≤ u) :
      Xcoord p u < Ycoord p (exitPos S v) := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le ge
    have e := exposed_order h (i := x) (by have := hu.1; omega) hv hj rfl hb
    unfold Xcoord Ycoord
    omega
  by_cases li : i < p
  · have e := aux k i hk li (by unfold Xcoord at nx; unfold Ycoord at ny; omega)
      (by unfold Xcoord at nx; omega) (by unfold Xcoord at nx; omega)
    unfold uncrossed Xcoord Ycoord insideArc at *
    omega
  · have e := aux i k hi (by unfold Xcoord at nx; unfold Ycoord at ny; omega)
      (by unfold Ycoord at ny; omega) (by omega) (by omega)
    unfold uncrossed Xcoord Ycoord insideArc at *
    omega

end SymFun.HookRibbon.Circular.Tours
