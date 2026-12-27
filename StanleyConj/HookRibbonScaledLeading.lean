import StanleyConj.HookRibbonScaledIntervals
import StanleyConj.HookRibbonScaledRealization

/-!
# The same intervals minimize every scaled character

Equations (7) and (9) of `notes/hook_family/scaled_dilation.md` at
`da87d9f`. The set of zero plane shifts is contained in the corresponding
set on the staircase. Equality follows because both have cardinality
`choose (a+b) b`. Varying one span or gap then determines every slope.
-/

noncomputable section
namespace SymFun.HookRibbon.Scaled.Partition

open Finset Characters

variable {a b : ℕ} (P : Partition a b) (T : Diagram a b)

/-- An interval contributes to the plane constant term precisely when its
shift vanishes on both axes. -/
theorem mem_origin (k : Fin P.n) :
    k ∈ atOrigin (P.physicalPower T) ↔ P.physicalPower T k = 0 := by
  simp [atOrigin]

/-- On support at least one interval gives a nonzero constant term. -/
theorem origin_nonempty : (atOrigin (P.physicalPower T)).Nonempty := by
  rw [← card_pos, (P.plane_bounds T).2.2]
  exact Nat.choose_pos (by omega)

/-- Intercepts of the two matrix exponents before specialization. -/
def intercept (v : HookVar (a+b+1)) (k : Fin P.n) := P.unit k v

/-- Joint vector of exponents on the extra variables. -/
def slope (k : Fin P.n) := slopes (P.unit k)

/-- The plane contribution of an interval is minimal in both coordinates
at the origin. -/
theorem origin_minimizes {k : Fin P.n} (hk : k ∈ atOrigin (P.physicalPower T)) :
    Minimizes (axis (P.intercept .q) P.slope T.x) k ∧
    Minimizes (axis (P.intercept .t) P.slope T.y) k := by
  rw [mem_origin] at hk
  have hp (i : Fin P.n) (j : Fin 2) :
      P.physicalPower T k j ≤ P.physicalPower T i j := by
    rw [hk]; exact (P.plane_bounds T).1 i j
  constructor
  · exact fun i => le_of_add_le_add_left (hp i 0)
  · exact fun i => le_of_add_le_add_left (hp i 1)

/-- A universal minimizer has least exponents in both plane variables
and in every independent span and gap. -/
def Least (k : Fin P.n) : Prop :=
  Minimizes (P.intercept .q) k ∧ Minimizes (P.intercept .t) k ∧
  ∀ i, P.slope k ≤ P.slope i

/-- Any pair of profiles has a common minimizing index. -/
theorem joint (x y : Profile (a+b+1)) :
    ∃ k, Minimizes (axis (P.intercept .q) P.slope x) k ∧
      Minimizes (axis (P.intercept .t) P.slope y) k := by
  let T := realize a b x y
  have hx : T.x = x := rfl
  have hy : T.y = y := rfl
  obtain ⟨k,hk⟩ := P.origin_nonempty T
  exact ⟨k, by rw [← hx, ← hy]; exact P.origin_minimizes T hk⟩

/-- A universal minimizer exists for every circular interval partition.
The key input is the realization of arbitrary pairs of profiles. -/
theorem least_exists : ∃ k, P.Least k := by
  exact common_minimum (P.intercept .q) (P.intercept .t) P.slope P.joint

/-- A universal minimizer is least on every retained axis, including
dilation and any independent ratio. -/
theorem least_power {k : Fin P.n} (hk : P.Least k) (i : Fin P.n) :
    P.power T k ≤ P.power T i := by
  have h (v : HookVar (a+b+1)) (hv : P.unit k v ≤ P.unit i v) (z : Profile (a+b+1)) :
      valAt (P.unit k) v z ≤ valAt (P.unit i) v z :=
    add_le_add hv (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (hk.2.2 i j) (Int.natCast_nonneg _))
  intro j
  apply add_le_add_right
  cases j with
  | q => exact h .q (hk.1 i) T.x
  | s => exact h .t (hk.2.1 i) T.y
  | u => exact h .q (hk.1 i) T.y
  | ratio v => exact hk.2.2 i v

/-- Universal minima give the plane constant term for every physical diagram. -/
theorem least_origin {k : Fin P.n} (hk : P.Least k) :
    k ∈ atOrigin (P.physicalPower T) := by
  obtain ⟨i,hi⟩ := P.origin_nonempty T
  rw [mem_origin] at hi ⊢
  apply le_antisymm _ ((P.plane_bounds T).1 k)
  rw [← hi]
  exact fun j => P.least_power T hk i ((plane _).dir j)

/-- Every interval at the origin has the same two intercepts as a
universal minimum. Extra span and gap powers can only increase them. -/
theorem origin_intercepts {k i : Fin P.n} (hk : P.Least k)
    (hi : i ∈ atOrigin (P.physicalPower T)) :
    P.unit i .q = P.unit k .q ∧ P.unit i .t = P.unit k .t := by
  obtain ⟨hx,hy⟩ := P.origin_minimizes T hi
  have h (z : Profile (a+b+1)) :
      ∑ v, (z v : ℤ) * P.slope k v ≤ ∑ v, (z v : ℤ) * P.slope i v :=
    sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hk.2.2 i v) (Int.natCast_nonneg _)
  constructor
  · exact le_antisymm (le_of_add_le_add_right ((add_le_add_right (h T.x) _).trans (hx k))) (hk.1 i)
  · exact le_antisymm (le_of_add_le_add_right ((add_le_add_right (h T.y) _).trans (hy k))) (hk.2.1 i)

/-- The origin intervals are the same for every profile. First compare
with the two zero profiles, then use the common LR multiplicity. -/
theorem origin_eq :
    atOrigin (P.physicalPower T) =
      atOrigin (P.physicalPower (realize a b 0 0)) := by
  let S := realize a b 0 0
  obtain ⟨k,hk⟩ := P.least_exists
  refine eq_of_subset_of_card_le ?_ (by rw [(P.plane_bounds T).2.2, (P.plane_bounds _).2.2])
  intro i hi
  obtain ⟨hq,ht⟩ := P.origin_intercepts T hk hi
  rw [mem_origin, ← (P.mem_origin S k).mp (P.least_origin S hk)]
  funext j
  have hx : S.x = 0 := rfl
  have hy : S.y = 0 := rfl
  change P.power S i ((plane _).dir j) = _
  fin_cases j <;> simp [physicalPower, power, plane, matrixDegree, valAt, hx, hy, hq, ht]

/-- Every interval contributing at the origin minimizes all independent
characters, not only the two specialized exponents. -/
theorem origin_least {i : Fin P.n} (hi : i ∈ atOrigin (P.physicalPower T)) :
    P.Least i := by
  obtain ⟨k,hk⟩ := P.least_exists
  obtain ⟨hq,ht⟩ := P.origin_intercepts T hk hi
  refine ⟨fun j => hq.le.trans (hk.1 j), fun j => ht.le.trans (hk.2.1 j), ?_⟩
  intro j v
  let x : Profile (a+b+1) := Pi.single v (1 : ℕ)
  have hei : i ∈ atOrigin (P.physicalPower (realize a b x 0)) := by
    rw [P.origin_eq, ← P.origin_eq T]; exact hi
  have he := (P.origin_minimizes _ hei).1 k
  change axis (P.intercept .q) P.slope x i ≤ axis (P.intercept .q) P.slope x k at he
  have hs : P.slope i v ≤ P.slope k v := by
    simpa [axis, x, Pi.single_apply, ite_mul, intercept, hq] using he
  exact hs.trans (hk.2.2 j v)

/-- Full multigraded minimum, including the precise Laurent character in
the span and gap ratios. -/
def minimum (k : Fin P.n) (j : Dir (a+b+1)) : ℤ :=
  match j with
  | .q | .s => 0
  | .u => (lower T.normals : ℤ) + P.unit k .q - P.unit k .t
  | .ratio v => P.slope k v

/-- Evaluating an origin interval determines the common unit. The extra
powers of `t` cancel because its plane shift is zero. -/
theorem power_eq_minimum {k : Fin P.n} (hk : P.Least k) :
    P.power T k = P.minimum T k := by
  have he := (P.mem_origin T k).mp (P.least_origin T hk)
  have hq : P.power T k .q = 0 := congrFun he 0
  have hs : P.power T k .s = 0 := congrFun he 1
  funext j
  cases j with
  | q => exact hq
  | s => exact hs
  | ratio v => simp [minimum, power, outside_ratio, matrixDegree, slope]
  | u =>
    simp only [power, minimum, outside_u, matrixDegree, valAt] at hs ⊢
    omega

end SymFun.HookRibbon.Scaled.Partition
