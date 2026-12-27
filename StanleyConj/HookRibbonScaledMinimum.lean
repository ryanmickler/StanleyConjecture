import StanleyConj.HookRibbonPhysicalNormalization

/-!
# The plane restriction of a family of Euler products

Sections “Why the scaled differences are positive” and “A common minimum
for every choice of spans and gaps” of `notes/hook_family/scaled_dilation.md`
at `da87d9f`, (3)–(7). We keep the shifts for every interval. Polynomiality
on the physical plane rules out negative exponents before summing, and
the positive value at the origin counts simultaneous minima.
-/

noncomputable section
namespace SymFun.HookRibbon.Scaled

open MvPolynomial MacZero Characters Finset

variable {I E : Type} [Fintype I]

/-- Exponents on the two physical axes of a character. -/
abbrev Plane := Fin 2 → ℤ

/-- The indices at which both exponents vanish. -/
def atOrigin (z : I → Plane) : Finset I := by
  classical
  exact univ.filter (fun k => z k = 0)

/-- The plane constant term fixes the sign and counts the intervals with zero
shift. Each oriented factor has positive degree on the plane. The shifts
themselves can a priori be Laurent exponents. -/
theorem plane_minimum {G : QQt} {c : ℚ} (s : ℕ) (z : I → Plane)
    (w : E → Fin 2 →₀ ℕ) (B : I → Finset E)
    (hw : ∀ e, w e ≠ 0)
    (hG : G = (-1) ^ s * ∑ k, laurent (z k) * ∏ e ∈ B k, (1 - character (w e)))
    (hpoly : ∃ Q : MvPolynomial (Fin 2) ℚ, algebraMap _ QQt Q = G)
    (hres : HasRes G c) (hc : 0 < c) :
    (∀ k, 0 ≤ z k) ∧ Even s ∧ ((atOrigin z).card : ℚ) = c := by
  classical
  cases isEmpty_or_nonempty I with
  | inl he =>
    have hz : G = 0 := by simp [hG]
    rw [hz] at hres
    exact False.elim (hc.ne' (hres.unique hasRes_zero))
  | inr hn =>
    obtain ⟨m, r, hz, hmin⟩ := exists_minimum z
    let P : MvPolynomial (Fin 2) ℚ :=
      ∑ k, monomial (r k) 1 * ∏ e ∈ B k, (1 - monomial (w e) 1)
    have hp : algebraMap (MvPolynomial (Fin 2) ℚ) QQt P =
        ∑ k, character (r k) * ∏ e ∈ B k, (1 - character (w e)) := by
      simp only [P, map_sum, map_mul, map_prod, map_sub, map_one, character]
    have hnz (i : Fin 2) : 0 < eval (axisPoint i) P := by
      simp only [P, map_sum, map_mul, map_prod]
      have hf : ∀ k, 0 < ∏ e ∈ B k, eval (axisPoint i) (1 - monomial (w e) 1) :=
        fun _ => prod_pos fun e _ => axis_factor_pos i (hw e)
      obtain ⟨k, hk⟩ := hmin i
      exact sum_pos' (fun l _ => mul_nonneg (axis_monomial_nonneg i _) (hf l).le)
        ⟨k, mem_univ _, mul_pos (axis_monomial_pos i hk) (hf k)⟩
    obtain ⟨Q, hQ⟩ := hpoly
    have he : algebraMap (MvPolynomial (Fin 2) ℚ) QQt Q =
        (-1) ^ s * laurent m * algebraMap (MvPolynomial (Fin 2) ℚ) QQt P := by
      rw [hQ, hG, hp, mul_assoc]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [hz k, laurent_add, laurent_nat, mul_assoc]
    rw [← hQ] at hres
    have hq := (hasRes_algebraMap Q).unique hres
    have hzero := laurent_shift_zero he hnz (hq.trans_ne hc.ne')
    subst m
    simp only [zero_add] at hz
    refine ⟨fun k i => by rw [hz k]; exact Int.natCast_nonneg _, ?_⟩
    have hr (k : I) : r k = 0 ↔ z k = 0 := by
      rw [hz k]
      simp [Finsupp.ext_iff, _root_.funext_iff]
    have he0 : constantCoeff P = ((atOrigin z).card : ℚ) := by
      simp [P, map_sum, map_prod, constantCoeff_monomial, hw, hr, atOrigin]
    rw [show laurent (0 : Plane) = 1 by simp [laurent], mul_one] at he
    have eq : Q = (-1) ^ s * P := by
      apply algebraMap_pol_injective
      rw [he, map_mul, map_pow, map_neg, map_one]
    rw [eq, map_mul, map_pow, map_neg, map_one, he0] at hq
    rcases Nat.even_or_odd s with h | h
    · rw [h.neg_one_pow, one_mul] at hq
      exact ⟨h, hq⟩
    · rw [h.neg_one_pow, neg_one_mul] at hq
      exact False.elim (hc.not_ge (hq.symm.le.trans (neg_nonpos.mpr (by positivity))))

end SymFun.HookRibbon.Scaled

namespace SymFun.HookRibbon.Scaled

open Finset

variable {I V : Type} [Fintype V]

/-- Exponent of a matrix interval on a physical axis when the spans and
gaps on that axis have exponents `x`. -/
def axis (R : I → ℤ) (d : I → V → ℤ) (x : V → ℕ) (k : I) : ℤ :=
  R k + ∑ v, (x v : ℤ) * d k v

/-- Increasing one span or gap by `n` changes an axis by the corresponding
slope times `n`. -/
theorem axis_step [DecidableEq V] (R : I → ℤ) (d : I → V → ℤ)
    (x : V → ℕ) (v : V) (n : ℕ) (k : I) :
    axis R d (x + Pi.single v n) k = axis R d x k + n * d k v := by
  simp [axis, Pi.single_apply, add_mul, ite_mul, sum_add_distrib, add_assoc]

/-- An integer step large enough to exceed the initial separation cannot
produce a tie between lines with unequal slopes. -/
private theorem no_tie {A B r t : ℤ} {n : ℕ} (hn : (A - B).natAbs < n)
    (he : A + n * r = B + n * t) : r = t := by
  by_contra h
  have hb : 1 ≤ (t-r).natAbs := by omega
  have eq : A - B = n * (t-r) := by rw [mul_sub]; omega
  rw [eq, Int.natAbs_mul, Int.natAbs_natCast] at hn
  exact (Nat.le_mul_of_pos_right n hb).not_gt hn

/-- Choose nonnegative integral exponents that separate distinct slope
vectors. The two constants indexed by `Bool` allow simultaneous use on
both physical axes. -/
theorem separate (C : Bool → I → ℤ) (d : I → V → ℤ)
    (s : Finset (Bool × I × I)) :
    ∃ w : V → ℕ, ∀ p ∈ s,
      axis (C p.1) d w p.2.1 = axis (C p.1) d w p.2.2 → d p.2.1 = d p.2.2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert p s _ ih =>
    obtain ⟨x,hx⟩ := ih
    by_cases hp : d p.2.1 = d p.2.2
    · exact ⟨x, fun i hi => (mem_insert.mp hi).elim (fun e _ => e.symm ▸ hp) (hx i)⟩
    obtain ⟨v,hv⟩ := Function.ne_iff.mp hp
    let dist := fun i : Bool × I × I =>
      (axis (C i.1) d x i.2.1 - axis (C i.1) d x i.2.2).natAbs
    let n := (insert p s).sup dist + 1
    refine ⟨x + Pi.single v n, ?_⟩
    intro i hi he
    rw [axis_step, axis_step] at he
    have hdist : dist i < n := Nat.lt_succ_of_le (le_sup hi)
    have eq := no_tie hdist he
    rw [eq] at he
    rcases mem_insert.mp hi with rfl | hi
    · exact False.elim (hv eq)
    · exact hx i hi (add_right_cancel he)

/-- Minimizers for the physical exponent on a single axis. -/
def Minimizes (f : I → ℤ) (k : I) : Prop := ∀ i, f k ≤ f i

/-- If every pair of specializations admits a simultaneous minimizer,
there is one interval minimizing the two intercepts and every slope.
This is the simultaneous minimization argument after (7). -/
theorem common_minimum [Fintype I] (R T : I → ℤ) (d : I → V → ℤ)
    (h : ∀ x y, ∃ k, Minimizes (axis R d x) k ∧ Minimizes (axis T d y) k) :
    ∃ k, Minimizes R k ∧ Minimizes T k ∧ ∀ i, d k ≤ d i := by
  classical
  obtain ⟨w,hw⟩ := separate (fun b => if b then R else T) d univ
  obtain ⟨k,hk,hl⟩ := h w w
  have hx (x : V → ℕ) : Minimizes (axis R d x) k := by
    obtain ⟨j,hj,ht⟩ := h x w
    have he : d j = d k := hw (false,j,k) (mem_univ _) (le_antisymm (ht k) (hl j))
    have he' := hk j
    simp only [axis, he, add_le_add_iff_right] at he'
    intro i
    apply le_trans _ (hj i)
    simp only [axis, he, add_le_add_iff_right]
    exact he'
  have hy (y : V → ℕ) : Minimizes (axis T d y) k := by
    obtain ⟨j,ht,hj⟩ := h w y
    have he : d j = d k := hw (true,j,k) (mem_univ _) (le_antisymm (ht k) (hk j))
    have he' := hl j
    simp only [axis, he, add_le_add_iff_right] at he'
    intro i
    apply le_trans _ (hj i)
    simp only [axis, he, add_le_add_iff_right]
    exact he'
  refine ⟨k, fun i => by simpa [axis] using hx 0 i,
    fun i => by simpa [axis] using hy 0 i, ?_⟩
  intro i v
  apply le_of_not_gt
  intro hlt
  let n := (R i - R k).natAbs + 1
  have hh := hx (0 + Pi.single v n) i
  rw [axis_step, axis_step] at hh
  simp only [axis, Pi.zero_apply, Nat.cast_zero, zero_mul, sum_const_zero, add_zero] at hh
  have hg := mul_le_mul_of_nonneg_left (show d i v + 1 ≤ d k v from hlt)
    (show (0 : ℤ) ≤ n by omega)
  rw [mul_add, mul_one] at hg
  omega

end SymFun.HookRibbon.Scaled
