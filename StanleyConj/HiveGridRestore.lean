import StanleyConj.HiveGridIncidence

/-!
# Restoration of marked diagonals

Sections 2–3 of `notes/inprogress/hive_library/incidence.md` at 7cf1bf54.
The reconstruction allows a nonzero slack on each marked pair, provided
the two opposite-side equations have opposite right-hand sides.
-/

noncomputable section
open TriGrid Finset
open scoped Classical
namespace Hive.Grid

variable {n : ℕ} {f g : Vtx → ℚ} {p : Vtx} {d t : Fin 3}

/-- The first remaining direction is distinct from the marked direction. -/
theorem next_ne (t : Fin 3) : t + 1 ≠ t := by revert t; decide

/-- The second remaining direction is distinct from the marked direction. -/
theorem prev_ne (t : Fin 3) : t + 2 ≠ t := by revert t; decide

/-- The node whose balance measures the slack of the marked rhombus. -/
def plus (ht : Mark n f p t) : Node n f := .pair p t (t+1) ht (next_ne t)

/-- The node whose balance measures minus the slack of the marked rhombus. -/
def minus (ht : Mark n f p t) : Node n f := .pair p t (t+2) ht (prev_ne t)

/-- The cyclic order starting at any side enumerates the three directions. -/
theorem sum_cycle (a : Fin 3 → ℚ) (t : Fin 3) :
    ∑ d, a d = a t + a (t+1) + a (t+2) := by
  rw [Fin.sum_univ_three]
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl|rfl|rfl <;>
    simp [show (1 : Fin 3) + 1 = 2 by decide, show (2 : Fin 3) + 1 = 0 by decide,
      show (1 : Fin 3) + 2 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide] <;> ring

/-- The sum of the two balances for a marked pair measures the difference
between its two triangle sums. The shared side cancels. -/
theorem pair_sum (ht : Mark n f p t) (x : Field) :
    matrix n f x (plus ht) + matrix n f x (minus ht) =
      (∑ d, x p d) - ∑ d, x (adj (across p t) d) d := by
  rw [sum_cycle _ t, sum_cycle (fun d => x (adj (across p t) d) d) t, adj_across]
  simp [matrix, balance, plus, minus]
  ring

/-- Restore a deleted diagonal by completing the up triangle equation. -/
def restore (n : ℕ) (f : Vtx → ℚ) (x : Field) : Field := fun p t =>
  if Mark n f p t then -(x p (t+1) + x p (t+2)) else x p t

/-- The two other sides of a marked up triangle are unchanged. -/
theorem restore_other (hf : SmallFlatspaces n f) (ht : Mark n f p t) (hd : d ≠ t) (x : Field) :
    restore n f x p d = x p d := by
  simp [restore, show ¬ Mark n f p d from fun h => hd (unique_up hf h ht)]

/-- Restoration leaves both sides of a perimeter equation unchanged. -/
theorem restore_pair (hf : SmallFlatspaces n f) (ht : Mark n f p t) (hd : d ≠ t) (x : Field) :
    matrix n f (restore n f x) (.pair p t d ht hd) = matrix n f x (.pair p t d ht hd) := by
  have h : Mark n f (adj (across p t) t) t := by simpa
  have hn : ¬ Mark n f (adj (across p t) d) d := fun h' => hd (unique_down hf h' h)
  change restore n f x p d - restore n f x _ d = x p d - _
  rw [restore_other hf ht hd]
  simp [restore, hn]

/-- Conditions on prescribed balances for restoring both triangle equations. -/
structure Compatible (y : Node n f → ℚ) : Prop where
  up : ∀ p hp, y (.up p hp) = 0
  down : ∀ q hq, y (.down q hq) = 0
  pair : ∀ p t (ht : Mark n f p t), y (plus ht) + y (minus ht) = 0

/-- Interior coordinates together with compatible node balances reconstruct
a zero-boundary height variation. Its slack on each marked pair is exactly
the balance at the first node. -/
theorem reconstruct (hf : SmallFlatspaces n f) (z : Free n f → ℚ)
    (hc : Compatible (matrix n f (extend n f z))) :
    ∃ g : Vtx → ℚ, (∀ v, v ∉ TriGrid.Inner n → g v = 0) ∧
      (∀ e : Free n f, grad g e.val.1 e.val.2 = z e) ∧
      ∀ p t (ht : Mark n f p t),
        slack g (base p t) (dirZMod t) = matrix n f (extend n f z) (plus ht) := by
  let x := extend n f z
  let y := restore n f x
  have hu (p : Vtx) (hp : Up n p) : ∑ d, y p d = 0 := by
    by_cases h : ∃ t, Mark n f p t
    · obtain ⟨t,ht⟩ := h
      rw [sum_cycle _ t, show y p (t+1) = _ from restore_other hf ht (next_ne t) x,
        show y p (t+2) = _ from restore_other hf ht (prev_ne t) x]
      simp [y, restore, ht]
    · push Not at h
      have h1 : ∑ d, x p d = 0 := hc.up p ⟨hp,h⟩
      simpa [y,restore,h] using h1
  have hd (q : Vtx) (hq : Down n q) : ∑ d, y (adj q d) d = 0 := by
    by_cases h : ∃ t, Mark n f (adj q t) t
    · obtain ⟨t,ht⟩ := h
      have he := pair_sum ht y
      rw [across_adj, hu _ ht.inside.1] at he
      unfold plus minus at he
      rw [restore_pair hf, restore_pair hf] at he
      exact neg_eq_zero.mp (by rw [← zero_sub, ← he]; exact hc.pair _ _ ht)
    · push Not at h
      have h1 : -(∑ d, x (adj q d) d) = 0 := hc.down q ⟨hq,h⟩
      simpa [y,restore,h] using neg_eq_zero.mp h1
  have hb (p : Vtx) (d : Fin 3) (_ : Up n p) (h : ¬Down n (across p d)) : y p d = 0 := by
    have hm : ¬Mark n f p d := fun ht => h ht.inside.2
    simp [y,restore,hm,x,extend,h]
  obtain ⟨hg,he⟩ := integrate y hb hu hd
  refine ⟨primitive n y,hg,fun e => ?_, fun p t ht => ?_⟩
  · rw [he _ e.property.1]
    simpa [y, restore, e.property.2.2, x] using extend_apply z e
  · rw [← grad_slack, he _ ht.inside.1, he _ (ht.inside.2.adj_up _)]
    exact restore_pair hf ht (next_ne t) x

/-- A marked pattern fixes the height function if every zero-boundary
variation with zero slack on the pattern vanishes. -/
def Determines (n : ℕ) (f : Vtx → ℚ) : Prop :=
  ∀ g : Vtx → ℚ, (∀ v, v ∉ TriGrid.Inner n → g v = 0) →
    (∀ p t, Mark n f p t → slack g (base p t) (dirZMod t) = 0) → g = 0

/-- The incidence matrix is injective when a small pattern fixes the heights. -/
theorem injective (hf : SmallFlatspaces n f) (hfix : Determines n f) :
    Function.Injective ((matrix n f).comp (extend n f)) := by
  apply LinearMap.ker_eq_bot.mp
  rw [eq_bot_iff]
  intro z hz
  have h : matrix n f (extend n f z) = 0 := hz
  have hc : Compatible (matrix n f (extend n f z)) := by
    rw [h]; constructor <;> intros <;> simp
  obtain ⟨g,hg,he,hs⟩ := reconstruct hf z hc
  have h0 := hfix g hg (fun p t ht => by rw [hs p t ht, h]; rfl)
  show z = 0
  funext e
  rw [← he, h0]
  generalize e.val.2 = d
  fin_cases d <;> simp [grad]

/-- A height function flat on every marked pair has zero balance. -/
theorem balance_zero (hg : ∀ p t, Mark n f p t → slack g (base p t) (dirZMod t) = 0) :
    matrix n f (grad g) = 0 := by
  funext v
  cases v with
  | up p hp => exact grad_up g p
  | down q hq => exact neg_eq_zero.mpr (grad_down g q)
  | pair p t d ht hd =>
    have h : matrix n f (grad g) (plus ht) = 0 :=
      (grad_slack g p t).trans (hg p t ht)
    have e : d = t+1 ∨ d = t+2 := by
      revert hd
      exact (by decide : ∀ i j : Fin 3, i ≠ j → i = j+1 ∨ i = j+2) d t
    rcases e with rfl | rfl
    · exact h
    · have a := pair_sum ht (grad g)
      rw [h, zero_add, grad_up, grad_down, sub_zero] at a
      exact a

/-- A rational number in the image of the integers. -/
def Whole (r : ℚ) : Prop := ∃ z : ℤ, r = z

/-- Zero is integral. -/
theorem whole_zero : Whole 0 := ⟨0, by simp⟩

/-- Sums preserve integrality. -/
theorem Whole.add {a b : ℚ} (ha : Whole a) (hb : Whole b) : Whole (a+b) := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  exact ⟨a+b, by simp⟩

/-- Differences preserve integrality. -/
theorem Whole.sub {a b : ℚ} (ha : Whole a) (hb : Whole b) : Whole (a-b) := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  exact ⟨a-b, by simp⟩

/-- Negatives preserve integrality. -/
theorem Whole.neg {a : ℚ} (ha : Whole a) : Whole (-a) := by
  simpa using whole_zero.sub ha

/-- Integral boundary heights give integral exterior increments. -/
theorem whole_boundary (hg : ∀ v, v ∉ TriGrid.Inner n → Whole (g v))
    (hp : Up n p) (hd : ¬Down n (across p d)) : Whole (grad g p d) := by
  fin_cases d <;> simp [grad, Up, Down, across] at hp hd ⊢ <;>
    apply Whole.sub <;> apply hg <;> simp [TriGrid.Inner] <;> omega

/-- Every balance uses only retained sides. -/
theorem whole_balance (hf : SmallFlatspaces n f) {x : Field}
    (hx : ∀ p d, Up n p → ¬ Mark n f p d → Whole (x p d)) (v : Node n f) :
    Whole (matrix n f x v) := by
  change Whole (balance x v)
  cases v with
  | up p h =>
    have a := fun d => hx p d h.1 (h.2 d)
    rw [balance, Fin.sum_univ_three]
    exact ((a 0).add (a 1)).add (a 2)
  | down q h =>
    have a := fun d => hx _ d (h.1.adj_up d) (h.2 d)
    rw [balance, Fin.sum_univ_three]
    exact (((a 0).add (a 1)).add (a 2)).neg
  | pair p t d h hd =>
    have h' : Mark n f (adj (across p t) t) t := by simpa
    exact (hx p d h.inside.1 (fun a => hd (unique_up hf a h))).sub
      (hx _ _ (h.inside.2.adj_up d) (fun a => hd (unique_down hf a h')))

/-- The cut lemma recovers all retained increments of any solution with
integral exterior heights and zero slack on the fixed pattern. -/
theorem whole_free (hf : SmallFlatspaces n f) (hfix : Determines n f)
    (hg : ∀ v, v ∉ TriGrid.Inner n → Whole (g v))
    (hs : ∀ p t, Mark n f p t → slack g (base p t) (dirZMod t) = 0)
    (hp : Up n p) (hd : ¬Mark n f p d) : Whole (grad g p d) := by
  by_cases hq : Down n (across p d)
  · let z : Free n f → ℚ := fun e => grad g e.val.1 e.val.2
    choose a b h using column hf
    have hi : ∀ v, Whole (matrix n f (extend n f z) v) := by
      intro v
      have eq : matrix n f (extend n f z) = matrix n f (extend n f z - grad g) := by
        rw [map_sub, balance_zero hs, sub_zero]
      rw [eq]
      apply whole_balance hf
      intro w i hw hi
      by_cases hq' : Down n (across w i)
      · have e := extend_apply z ⟨(w,i),hw,hq',hi⟩
        change extend n f z w i = grad g w i at e
        simp only [Pi.sub_apply, e, sub_self]
        exact whole_zero
      · have hz : extend n f z w i = 0 := by simp [extend,hq']
        simp only [Pi.sub_apply, hz, zero_sub]
        exact (whole_boundary hg hw hq').neg
    exact integral_of_injective_incidence a b ((matrix n f).comp (extend n f))
      (fun e => (h e).2.2) (injective hf hfix) z hi ⟨(p,d),hp,hq,hd⟩
  · exact whole_boundary hg hp hq

/-- A determining small pattern forces integral heights for every solution
with integral boundary, even when further slacks vanish or are negative. -/
theorem whole_of_determines (hf : SmallFlatspaces n f) (hfix : Determines n f)
    (hg : ∀ v, v ∉ TriGrid.Inner n → Whole (g v))
    (hs : ∀ p t, Mark n f p t → slack g (base p t) (dirZMod t) = 0)
    (v : Vtx) : Whole (g v) := by
  have he (p : Vtx) (hp : Up n p) (d : Fin 3) : Whole (grad g p d) := by
    by_cases h : Mark n f p d
    · have a (i : Fin 3) (hi : i ≠ d) := whole_free hf hfix hg hs hp
        (show ¬ Mark n f p i from fun h' => hi (unique_up hf h' h))
      have b := grad_up g p
      rw [sum_cycle _ d] at b
      rw [show grad g p d = -(grad g p (d+1) + grad g p (d+2)) by linarith]
      exact ((a _ (next_ne d)).add (a _ (prev_ne d))).neg
    · exact whole_free hf hfix hg hs hp h
  obtain ⟨j,i⟩ := v
  by_cases h : (j,i) ∈ TriGrid.Inner n
  · simp [TriGrid.Inner] at h
    suffices ∀ k : ℤ, 0 ≤ k → k ≤ j → Whole (g (k,i)) from this j h.1.le le_rfl
    intro k hk
    induction k, hk using Int.leInduction with
    | base => exact fun _ => hg _ (by simp [TriGrid.Inner])
    | succ k hk ih =>
      intro hj
      have b := he (k,i-1) (by simp [Up]; omega) 2
      simp [grad] at b
      simpa using b.add (ih (by omega))
  · exact hg _ h

end Hive.Grid
