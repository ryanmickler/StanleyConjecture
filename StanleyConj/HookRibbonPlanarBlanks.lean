import StanleyConj.HookRibbonToursConnections
import StanleyConj.HookRibbonResidualPermutation

/-!
# Skipping the fixed blanks of the tour

In GPT Astra 6.3, *Integral mixed differences for every hook by a
shelling of the circular complex*, `mixed_hook_tours.md` at `6a9e64d`,
§§3 and 6, the two extra outputs close on their own sides after
omitting fixed paths. In *A Boolean interval partition of the residual
circular complex*, `residual_tour.md` at `559f43b`, §2, they enter the
opposite side. Both sources are unpublished. We prove the two rules
for any function constant across the fixed blank steps.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv

variable {a b p : ℕ}

/-- When a permutation advances y to x and a function stays constant
on all steps except those from x and y, the step from x recovers the
value at y. Compare the sum over the permutation after swapping x and y. -/
theorem skip_two {α : Type*} [Fintype α] [DecidableEq α] (τ : Perm α) (q : α → ℕ)
    {x y : α} (yx : τ y = x) (keep : ∀ u, u ≠ x → u ≠ y → q (τ u) = q u) :
    q (τ x) = q y := by
  let g := (Equiv.swap x y).trans τ
  have same (u : α) (ne : u ≠ y) : q (g u) = q u := by
    by_cases e : u = x
    · simp [g,e,yx]
    simp [g,Equiv.swap_apply_of_ne_of_ne e ne,keep u e ne]
  have rest : ∑ u ∈ ({y} : Finset α)ᶜ, q (g u) = ∑ u ∈ ({y} : Finset α)ᶜ, q u :=
    sum_congr rfl fun u hu => same u (by simpa using hu)
  have total := g.sum_comp q
  rw [Fintype.sum_eq_add_sum_compl y,Fintype.sum_eq_add_sum_compl y q,rest] at total
  simpa [g] using Nat.add_right_cancel total

/-- The cyclic list of blanks sends the second extra to the first.
Skipping fixed blanks therefore takes each extra to the other one.
The actual connection rule may transpose the two extras before this
advance. -/
theorem blank_advance (ha : a < p) (hb : b < p) (τ : Perm (Blank p))
    (next : Bool → ℕ → Bool × ℕ)
    (read : ∀ z, ((τ z).1,(τ z).2.val) = next z.1 z.2)
    (yx : next true b = (false,a)) (q : Bool × ℕ → ℕ)
    (keep : ∀ (t : Bool) l, l < p → l ≠ (if t then b else a) → q (next t l) = q (t,l)) :
    ∀ t : Bool, q (next t (if t then b else a)) = q (!t,if t then a else b) := by
  let x : Blank p := (false,⟨a,ha⟩)
  let y : Blank p := (true,⟨b,hb⟩)
  have e : τ y = x := by
    have u := (read y).trans yx
    exact Prod.ext (Prod.mk.inj u).1 (Fin.ext (Prod.mk.inj u).2)
  have step : q ((τ x).1,(τ x).2.val) = q (true,b) := by
    apply skip_two τ (fun z => q (z.1,z.2.val)) e
    rintro ⟨t,l⟩ nx ny
    rw [read]
    apply keep t l.val l.isLt
    cases t
    · exact fun h => nx (Prod.ext rfl (Fin.ext h))
    exact fun h => ny (Prod.ext rfl (Fin.ext h))
  rw [read] at step
  rintro (_ | _)
  · exact step
  exact congrArg q yx

/-- For any function unchanged on all fixed blank paths, the extra
output has the value of the indicated extra input. The flag is true
for ordinary ranks and false for residual ranks. -/
def BlankRoute (p a b : ℕ) (o : Bool) (d : Bool → ℕ → Bool × ℕ) : Prop :=
  ∀ q : Bool × ℕ → ℕ,
    (∀ (t : Bool) l, l < p → l ≠ (if t then b else a) → q (d t (p+l)) = q (t,l)) →
    ∀ t : Bool, q (d t (p+(if t then b else a))) =
      if o then q (t,if t then b else a) else q (!t,if t then a else b)

/-- Ordinary extra outputs close on their own line, including the
two cases with an empty initial block. -/
theorem ordinary_blank_route (a b : ℕ) : BlankRoute (a+b+1) a b true (connect a b) := by
  intro q keep t
  have step := blank_advance (by omega : a < a+b+1) (by omega : b < a+b+1)
    (advance a b) (nextBlank a b) (advance_eq a b) (by simp [nextBlank]) q (by
      intro s l hl ne
      simpa only [connect,ite_eq_right (by omega : ¬ a+b+1+l < a+b+1),
        Nat.add_sub_cancel_left,ite_eq_right ne] using keep s l hl ne)
  have := step (!t)
  simp only [connect,ite_eq_right (by omega : ¬ a+b+1+(if t then b else a) < a+b+1),
    Nat.add_sub_cancel_left,ite_true]
  cases t <;> simpa using this

/-- In positive residual ranks the extra outputs change line,
just like the physical ones. -/
theorem residual_blank_route (ha : 0 < a) (hb : 0 < b) :
    BlankRoute (a+b) a b false (residualConnect a b) := by
  intro q keep t
  have step := blank_advance (by omega : a < a+b) (by omega : b < a+b)
    (Residual.advance ha hb) (residualNextBlank a b) (Residual.advance_eq ha hb)
    (by simp [residualNextBlank]) q (by
      intro s l hl ne
      simpa only [residualConnect,ite_eq_right (by omega : ¬ a+b+l < a+b),
        Nat.add_sub_cancel_left] using keep s l hl ne)
  simpa [residualConnect] using step t

end SymFun.HookRibbon.Circular.Tours.LargeLink
