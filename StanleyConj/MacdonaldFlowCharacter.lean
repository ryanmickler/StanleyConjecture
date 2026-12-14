import StanleyConj.MacdonaldFlowEndpointTransfer

/-!
# The character calculation for one pair of columns

We prove the cancellation in `879bab1:notes/macdonald_flow_tangent_cone.md`,
§4, (9)–(11), before specialization. A function F on the two integer exponents
with values in any additive commutative group records a single weight.
Taking finite differences of a primitive of F handles both signs of the
height difference. In particular this calculation does not divide by a
binomial at a trivial character.
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing

namespace MacdonaldFlow.Cone.Character

variable {G : Type*} [AddCommGroup G] (F : ℤ → ℤ → G)

/-- A primitive in the second exponent, with constant term fixed at zero. -/
def primitive (x y : ℤ) : G :=
  (∑ r ∈ range y.toNat, F x r) - ∑ r ∈ range (-y).toNat, F x (-1 - r)

/-- The forward difference recovers the given weight at every integer,
including the step from minus one to zero. -/
theorem primitive_succ (x y : ℤ) :
    primitive F x (y + 1) = primitive F x y + F x y := by
  unfold primitive
  by_cases h : 0 ≤ y
  · rw [show (y+1).toNat = y.toNat + 1 by omega, sum_range_succ,
      show (-(y+1)).toNat = (-y).toNat by omega, Int.toNat_of_nonneg h]
    abel
  · rw [show (-y).toNat = (-(y+1)).toNat + 1 by omega, sum_range_succ,
      show (y+1).toNat = y.toNat by omega,
      show (-1 : ℤ) - (-(y+1)).toNat = y by omega]
    abel

/-- Consecutive ascending exponents give a difference of endpoint values. -/
theorem ascending (x y : ℤ) {v l : ℕ} (h : v ≤ l) :
    ∑ r ∈ Ico v l, F x (y + r) =
      primitive F x (y + l) - primitive F x (y + v) := by
  rw [← sum_Ico_sub (fun r : ℕ => primitive F x (y + r)) h]
  simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, primitive_succ, add_sub_cancel_left]

/-- Consecutive descending exponents give the difference in reverse order. -/
theorem descending (x y : ℤ) {v l : ℕ} (h : v ≤ l) :
    ∑ r ∈ Ico v l, F x (y - r) =
      primitive F x (y - v + 1) - primitive F x (y - l + 1) := by
  rw [← neg_sub, ← sum_Ico_sub (fun r : ℕ => primitive F x (y - r + 1)) h,
    ← sum_neg_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [show y - ↑(r + 1) + 1 = y - r by omega, primitive_succ]
  abel

/-- The change from a mixed hook to a reversed hook in a growing column
of initial and final heights v and l, for arm d and row r. -/
def hook (v l : ℕ) (d : ℤ) (r : ℕ) : G :=
  F d (-(l : ℤ) + r) - F (d + 1) (1 - v + r)

/-- An arm increase by one at a column d steps to the right changes the
two hook contributions by this difference. -/
def increase (v l : ℕ) (d : ℤ) (r : ℕ) : G :=
  hook F v l d r - hook F v l (d - 1) r

/-- Binomials of the interaction at column distance d and height difference n. -/
def interaction (d : ℤ) (n : ℕ) : G :=
  ∑ p ∈ range n, (F (d + 1) (0 - p) - F d (-1 - p))

/-- The contribution R of the ordered pair to the difference between
the full column correction and the twisted endomorphism character.
Here d is target column minus source column in the chain map. -/
def remainder (v l w m : ℕ) (d : ℤ) : G :=
  ∑ r ∈ Ico w m, (F (1 - d) (l - (r : ℤ)) - F (-d) (v - 1 - (r : ℤ)))

/-- Invert every plane weight, leaving its multiplicity unchanged. -/
def dual (x y : ℤ) : G := F (-x) (-y)

/-- The full column correction with levels below the target height. -/
def full (v w m : ℕ) (d : ℤ) : G :=
  ∑ p ∈ range (m - w),
    (F (1 - d) ((v : ℤ) - m + 1 + p) - F (-d) ((v : ℤ) - m + p))

/-- The contribution of a pair of chains to qD minus βD. -/
def twistedEnd (v l w m : ℕ) (d : ℤ) : G :=
  ∑ z ∈ Ico v l, ∑ r ∈ Ico w m,
    (F (1 - d) ((z : ℤ) - r) - F (1 - d) ((z : ℤ) - r + 1))

/-- Multiplication by 1 − u leaves only the endpoints of the first
chain in the endomorphism term. -/
theorem full_sub_twistedEnd {v l w m : ℕ} (h : v ≤ l) (k : w ≤ m) (d : ℤ) :
    full F v w m d - twistedEnd F v l w m d = remainder F v l w m d := by
  have hr (x y : ℤ) :
      ∑ p ∈ range (m - w), F x (y - m + 1 + p) = ∑ r ∈ Ico w m, F x (y - r) := by
    rw [range_eq_Ico, ascending F _ _ (Nat.zero_le _), descending F _ _ k,
      show y - m + 1 + ↑(m - w) = y - w + 1 by omega, Nat.cast_zero, add_zero]
  unfold full twistedEnd remainder
  rw [sum_sub_distrib, hr, show (v : ℤ) - m = v - 1 - (m : ℤ) + 1 by omega,
    hr, sum_comm (s := Ico v l), ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  have he := sum_Ico_sub (fun z : ℕ => F (1-d) ((z : ℤ) - r)) h
  have hstep (z : ℕ) : (↑(z+1) : ℤ) - r = (z : ℤ) - r + 1 := by omega
  simp only [hstep] at he
  rw [sum_sub_distrib] at he ⊢
  rw [← neg_sub (∑ z ∈ Ico v l, F (1-d) ((z : ℤ) - r + 1)) _, he]
  abel

/-- On the diagonal the hook contribution and the two chain endpoints
cancel exactly. -/
theorem diagonal {v l : ℕ} (h : v ≤ l) :
    (∑ r ∈ Ico v l, hook F v l 0 r) + remainder F v l v l 0 = 0 := by
  unfold hook remainder
  rw [sum_sub_distrib, sum_sub_distrib, ascending F _ _ h, ascending F _ _ h,
    descending F _ _ h, descending F _ _ h]
  simp only [sub_zero, neg_zero, zero_add, neg_add_cancel, sub_self,
    show 1 - (v : ℤ) + v = 1 by omega, show (v : ℤ) - 1 - v + 1 = 0 by omega,
    show 1 - (v : ℤ) + l = l - (v : ℤ) + 1 by omega,
    show -(l : ℤ) + v = v - 1 - (l : ℤ) + 1 by omega]
  abel

/-- For ordered columns the hook term and the reverse chain give the
interaction. Only the two partition inequalities on heights are needed
besides containment, so either chain may be the longer one. -/
theorem hook_add_reverse {v l w m : ℕ} (h : v ≤ l) (k : w ≤ m)
    (hw : w ≤ v) (hm : m ≤ l) (d : ℤ) :
    (∑ r ∈ Ico w m, hook F v l d r) + remainder F w m v l (-d) =
      interaction F d (l-m) - interaction F d (v-w) := by
  unfold hook remainder interaction
  simp only [sum_sub_distrib, range_eq_Ico, ascending F _ _ k, descending F _ _ h,
    descending F _ _ (Nat.zero_le _), neg_neg, Nat.cast_zero, sub_zero]
  rw [show 1 - -d = d + 1 by omega, show (w : ℤ) - 1 - v + 1 = -1 - ↑(v-w) + 1 by omega,
    show (w : ℤ) - 1 - l + 1 = -(l : ℤ) + w by omega,
    show (m : ℤ) - v + 1 = 1 - (v : ℤ) + m by omega,
    show (m : ℤ) - l + 1 = 0 - (↑(l-m) : ℤ) + 1 by omega,
    show -(l : ℤ) + m = -1 - (↑(l-m) : ℤ) + 1 by omega,
    show 1 - (v : ℤ) + w = 0 - (↑(v-w) : ℤ) + 1 by omega]
  abel

/-- The character difference for two distinct growing columns is the
antisymmetric term in (11). The inverse weight enters through the previous
arm length in the increment. -/
theorem pair {v l w m : ℕ} (h : v ≤ l) (k : w ≤ m)
    (hw : w ≤ v) (hm : m ≤ l) (d : ℤ) :
    (∑ r ∈ Ico w m, increase F v l d r) +
        (remainder F v l w m d + remainder F w m v l (-d)) =
      (interaction F d (l-m) - interaction F d (v-w)) +
        (remainder F v l w m d - remainder (dual F) v l w m d) := by
  have hd : remainder (dual F) v l w m d = ∑ r ∈ Ico w m, hook F v l (d-1) r := by
    unfold remainder dual hook
    refine sum_congr rfl fun r _ => ?_
    rw [show -(1 - d) = d - 1 by omega, neg_neg, sub_add_cancel,
      show -((l : ℤ) - r) = -(l : ℤ) + r by omega,
      show -((v : ℤ) - 1 - r) = 1 - (v : ℤ) + r by omega]
  unfold increase
  rw [hd, sum_sub_distrib, ← hook_add_reverse F h k hw hm d]
  abel

/-- Split an ordered double sum into the diagonal and both orientations
of each strict pair. -/
theorem split_pairs {ι : Type*} [LinearOrder ι] [Fintype ι] (f : ι → ι → G) :
    ∑ i, ∑ j, f i j = (∑ i, f i i) + ∑ i, ∑ j with i < j, (f i j + f j i) := by
  have step (i : ι) : ∑ j, f i j =
      f i i + ((∑ j with i < j, f i j) + (∑ j with j < i, f i j)) := by
    have he : (∑ j, if j = i then f i j else 0) = f i i := by simp
    rw [← he]
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne', h.not_gt]
    · simp [h]
    · simp [h, h.ne, h.not_gt]
  rw [sum_congr rfl (fun i _ => step i)]
  simp only [sum_add_distrib]
  congr 2
  simp only [sum_filter]
  rw [sum_comm]
end MacdonaldFlow.Cone.Character
