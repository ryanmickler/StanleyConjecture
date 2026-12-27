import StanleyConj.HookRibbonLargeLinkCharges

/-!
# Gluing the outer boundaries of the two disks

A finite proof of the annulus step in GPT Astra 6.3, *Integral mixed
differences for every hook by a shelling of the circular complex*,
`mixed_hook_tours.md` at `6a9e64d`, §6, and *A Boolean interval partition
of the residual circular complex*, `residual_tour.md` at `559f43b`, §5
(unpublished). Physical ends have equal weights in the two lists since
both the side and the input/output convention change. Equality of total
charges identifies the remaining extra weight once one extra connection
is known.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.Tours.LargeLink.SplitReturn

open Finset Boundary Hexagon

variable {p a b : ℕ} {T : Finset (Site p)} {X : Finset (Finset (Site p))}
  {d : Bool → ℕ → Bool × ℕ} (A : SplitReturn X T d)

/-- Index physical ends first by inputs on the false side and then by
inputs on the true side. The opposite side sees each as an output. -/
def physical (p : ℕ) (s : Bool) (i : ℕ) :=
  if i < p then (if s then Ycoord p i else Xcoord p (p+i))
  else (if s then Xcoord p i else Ycoord p (i-p))

/-- Each pair of physical coordinates adds to the same constant.
Both are strictly above the two extra positions. -/
theorem physical_pair {i : ℕ} (hi : i ∈ range (p+p)) :
    physical p true i + physical p false i = 2*p+3 ∧
      1 < physical p false i ∧ 1 < physical p true i := by
  rw [mem_range] at hi
  simp only [physical, Bool.false_eq_true, ite_false, ite_true, Xcoord,Ycoord]
  split <;> omega

/-- The two linear orders of the physical positions are opposite. -/
theorem opposite {i j : ℕ} (hi : i ∈ range (p+p)) (hj : j ∈ range (p+p)) :
    Boundary.cmp (physical p true i) (physical p true j) =
      -Boundary.cmp (physical p false i) (physical p false j) := by
  have := (physical_pair hi).1
  have := (physical_pair hj).1
  unfold Boundary.cmp
  split_ifs <;> omega

/-- Each physical exit has the same weight as the input glued to it. -/
theorem physical_leave (rule : ∀ s j, j < p → d s j = (!s,p+j))
    (s : Bool) (w : Input → ℤ) (i : ℕ) (hi : i < p) :
    A.leave s w i = A.enter (!s) w (p+i) := by
  rw [leave,enter,rule s i hi]
  generalize A.fromPair _ = u
  unfold signed
  cases s <;> cases h : u.1 <;> simp

/-- The physical coefficients are indexed by the input side in both
lists. The extra positions are at the beginning of each list. -/
def line (s : Bool) (a : ℕ) : Line where
  positions := range (p+p)
  coord := physical p s
  physical i hi := by
    cases s
    · exact (physical_pair hi).2.1
    · exact (physical_pair hi).2.2
  m w i := if i < p then A.enter false w (p+i) else A.enter true w i
  a w := A.enter s w a
  b w := A.leave s w (p+a)

/-- The signed rim sum equals evaluation on the physical list plus
the two extra terms. This uses only the physical part of the rule. -/
theorem eval_eq {s : Bool} (H : Triple T s a b) (al : A.Aligned H) (ha : a < p)
    (rule : ∀ s j, j < p → d s j = (!s,p+j)) (w : Input → ℤ) (f : ℕ → ℤ) :
    (A.rim H).total w f = (A.line s a).eval w f := by
  rw [A.outside_eq H al ha]
  simp only [Line.eval,line,sum_range_add]
  congr 1
  cases s
  · apply congrArg₂ (· + ·) <;> apply sum_congr rfl <;> intro i hi <;> rw [mem_range] at hi
    · simp [physical,hi]
    · rw [A.physical_leave rule _ _ i hi]
      simp [physical]
  · rw [add_comm]
    apply congrArg₂ (· + ·) <;> apply sum_congr rfl <;> intro i hi <;> rw [mem_range] at hi
    · rw [A.physical_leave rule _ _ i hi]
      simp [physical,hi]
    · simp [physical]

/-- The ordinary connection closes the false extra pair on its own
side. The residual connection joins the true extra output to the
false extra input. -/
def Extra (p a b : ℕ) (d : Bool → ℕ → Bool × ℕ) : Prop :=
  d false (p+a) = (false,a) ∨ d true (p+b) = (false,a)

/-- Either allowed extra connection determines the second one at the
level of signed sums, since the total and the physical terms agree. -/
theorem extras (extra : Extra p a b d)
    (bal : ∀ w, A.enter false w a + A.leave false w (p+a) =
      A.enter true w b + A.leave true w (p+b)) :
    (∀ w, A.leave false w (p+a) = -A.enter false w a ∧
      A.leave true w (p+b) = -A.enter true w b) ∨
    (∀ w, A.enter true w b = A.leave false w (p+a) ∧
      A.leave true w (p+b) = A.enter false w a) := by
  rcases extra with h|h
  · left
    intro w
    have e : A.leave false w (p+a) = -A.enter false w a := by rw [leave,h,enter]
    exact ⟨e,by have := bal w; omega⟩
  · right
    intro w
    have e : A.leave true w (p+b) = A.enter false w a := by
      rw [leave,h,enter]
      generalize A.fromPair _ = u
      unfold signed
      cases u.1 <;> simp
    exact ⟨by have := bal w; omega,e⟩

/-- Actual boundary gluing for either connection rule, with the two
line orders read in the same orientation. -/
def glued (L : Triple T false a b) (R : Triple T true b a)
    (l : A.Aligned L) (r : A.Aligned R) (ha : a < p) (hb : b < p)
    (rule : ∀ s j, j < p → d s j = (!s,p+j)) (extra : Extra p a b d) :
    Glued (A.rim L) (A.rim R) where
  left := A.line false a
  right := A.line true b
  first := A.eval_eq L l ha rule
  second := A.eval_eq R r hb rule
  same := rfl
  opposite _ hi _ hj := opposite hi hj
  weight _ _ _ := rfl
  extras := by
    apply A.extras extra
    intro w
    have x := A.eval_eq L l ha rule w (fun _ => 1)
    have y := A.eval_eq R r hb rule w (fun _ => 1)
    simp only [Rim.total,Line.eval,line,mul_one,sub_self,mul_zero,sum_const_zero,add_zero] at x y
    exact add_right_cancel (x.symm.trans y)

end SymFun.HookRibbon.Circular.Tours.LargeLink.SplitReturn
