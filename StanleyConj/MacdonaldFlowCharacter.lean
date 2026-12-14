import StanleyConj.MacdonaldFlowEndpointTransfer

/-!
# Character identities for one pair of growing columns

This module proves the identities for one column and for one pair of
columns behind the comparison of (9) and (10) in
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §4, which
leads to (11). They are local steps in the proof of the endpoint identity
(8) of that note, which writes the endpoint factor E_s = (B/A) C_{h,s} as a
signed monomial times a quotient of Euler classes of torus
representations.

The identities are stated for virtual characters, finite signed sums of
plane weights q^x u^y with u := t⁻¹. Such a sum is recorded through an
arbitrary function F : ℤ → ℤ → G with values in an additive commutative
group G: the weight q^x u^y is sent to F(x, y), and a virtual character
χ = Σ c_{x,y} q^x u^y to F(χ) := Σ c_{x,y} F(x, y). An identity that holds
for every F is an identity of virtual characters, and the identities
below are stated in this form. They are proved before any specialization
of q and u, so no factor 1 − w with w = 1 is inverted. Sums over
consecutive exponents are evaluated with a primitive Φ of F in the second
exponent (`MacdonaldFlow.Cone.Character.primitive`), which handles both
signs of a difference of heights.

The main results are `MacdonaldFlow.Cone.Character.diagonal` (one column),
`MacdonaldFlow.Cone.Character.pair` (two distinct columns) and
`MacdonaldFlow.Cone.Character.full_sub_twistedEnd` (the endomorphism term
for one pair). `MacdonaldFlowHookCharacter` sums them over all growing
columns in `MacdonaldFlow.Cone.Character.character_identity`.

## Notation

For two growing columns i and j, (v, l) are the lengths of column i in ν and
in λ, (w, m) those of column j, b_i and b_j are their column indices and
d := b_j − b_i. In the note these lengths are V_i, L_i, V_j, L_j, and
h_j := m − w. Further β := qu. The definitions below are the images under
F of the following virtual characters of §4 of the note:

* η_{v,l}(a, r) := (u^{−l} − βu^{−v}) q^a u^r, the contribution to ℬ − M° of
  a cell in row r with arm a of a growing column (`hook`), where ℬ is the
  multiset of the monomials w in the factors w − 1 of the reversed hook
  product B, and M° is the mixed hook character M with every weight of its
  second sum inverted;
* 𝒜_d(n) := (β − 1) q^d Σ_{1 ≤ r ≤ n} u^{−r}, the interaction term of 𝒜 at
  column difference d and height difference n (`interaction`);
* the remainder R_ij := Σ_{w ≤ r < m} q^{−d} (q u^{l−r} − u^{v−1−r})
  (`remainder`) and its dual R_ij^*, with every weight inverted (`dual`);
* (T_0 − T_0/β)_{ij}, the contribution of the pair to T_0 − T_0/β, where T_0
  consists of the weights m_{ijp} := q^{1−d} u^{v−m+1+p} of the direct
  slots for 0 ≤ p < h_j (`full`);
* (qD − βD)_{ij}, the contribution to qD − βD of the ordered pairs of cells
  of λ/ν in columns i and j, where D is the character of End_ℂ(W) for the
  skew module W := I_ν/I_λ and qD, βD are its twists by q and β
  (`twistedEnd`).

## Sources

`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §4, paragraph
"Comparing (9) and (10)"; `notes/inprogress/macdonald_flow_polytope/lean_formalization.md`,
section "Proof of the endpoint identity".
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing

namespace MacdonaldFlow.Cone.Character

variable {G : Type*} [AddCommGroup G] (F : ℤ → ℤ → G)

/-- The primitive Φ(x, y) of F in the second exponent with Φ(x, 0) = 0: for
y ≥ 0 it is Σ_{0 ≤ r < y} F(x, r), and for y < 0 it is
−Σ_{y ≤ r < 0} F(x, r). -/
def primitive (x y : ℤ) : G :=
  (∑ r ∈ range y.toNat, F x r) - ∑ r ∈ range (-y).toNat, F x (-1 - r)

/-- The forward difference of Φ in the second exponent is F:
Φ(x, y + 1) = Φ(x, y) + F(x, y) for every integer y, including y = −1. -/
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

/-- For v ≤ l, Σ_{v ≤ r < l} F(x, y + r) = Φ(x, y + l) − Φ(x, y + v). -/
theorem ascending (x y : ℤ) {v l : ℕ} (h : v ≤ l) :
    ∑ r ∈ Ico v l, F x (y + r) =
      primitive F x (y + l) - primitive F x (y + v) := by
  rw [← sum_Ico_sub (fun r : ℕ => primitive F x (y + r)) h]
  simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, primitive_succ, add_sub_cancel_left]

/-- For v ≤ l, Σ_{v ≤ r < l} F(x, y − r) = Φ(x, y − v + 1) − Φ(x, y − l + 1). -/
theorem descending (x y : ℤ) {v l : ℕ} (h : v ≤ l) :
    ∑ r ∈ Ico v l, F x (y - r) =
      primitive F x (y - v + 1) - primitive F x (y - l + 1) := by
  rw [← neg_sub, ← sum_Ico_sub (fun r : ℕ => primitive F x (y - r + 1)) h,
    ← sum_neg_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [show y - ↑(r + 1) + 1 = y - r by omega, primitive_succ]
  abel

/-- The image under F of
η_{v,l}(d, r) := (u^{−l} − βu^{−v}) q^d u^r = q^d u^{r−l} − q^{d+1} u^{r+1−v},
the contribution to ℬ − M° of a cell in row r with arm d, in a growing
column of lengths v in ν and l in λ (`ambient_theorem.md`, §4). -/
def hook (v l : ℕ) (d : ℤ) (r : ℕ) : G :=
  F d (-(l : ℤ) + r) - F (d + 1) (1 - v + r)

/-- The image under F of η_{v,l}(d, r) − η_{v,l}(d − 1, r), the change of the
hook term when the arm increases from d − 1 to d, caused by one more cell
d columns to the right in the same row. -/
def increase (v l : ℕ) (d : ℤ) (r : ℕ) : G :=
  hook F v l d r - hook F v l (d - 1) r

/-- The image under F of 𝒜_d(n) := (β − 1) q^d Σ_{1 ≤ r ≤ n} u^{−r}, the
interaction term of 𝒜 at column difference d and height difference n. -/
def interaction (d : ℤ) (n : ℕ) : G :=
  ∑ p ∈ range n, (F (d + 1) (0 - p) - F d (-1 - p))

/-- The image under F of R_ij := Σ_{w ≤ r < m} q^{−d} (q u^{l−r} − u^{v−1−r}), the
contribution of the ordered pair of columns (i, j) to T_0 − T_0/β − q(1 − u)D
in `ambient_theorem.md`, §4. Here (v, l) are the lengths of column i,
(w, m) those of column j, and d = b_j − b_i. -/
def remainder (v l w m : ℕ) (d : ℤ) : G :=
  ∑ r ∈ Ico w m, (F (1 - d) (l - (r : ℤ)) - F (-d) (v - 1 - (r : ℤ)))

/-- The function (x, y) ↦ F(−x, −y), which is F composed with the inversion of
weights. Its image of a virtual character χ is F(χ^*). -/
def dual (x y : ℤ) : G := F (-x) (-y)

/-- The image under F of (T_0 − T_0/β)_{ij} := Σ_{0 ≤ p < m − w} (m_p − m_p/β),
with m_p := q^{1−d} u^{v−m+1+p}. For a sink column i of length v in ν and a
source column j of lengths w in ν and m in λ, with d = b_j − b_i, m_p is the
weight m_{ijp} of the direct slot at level p, and the sum is the contribution
of the pair to T_0 − T_0/β. -/
def full (v w m : ℕ) (d : ℤ) : G :=
  ∑ p ∈ range (m - w),
    (F (1 - d) ((v : ℤ) - m + 1 + p) - F (-d) ((v : ℤ) - m + p))

/-- The image under F of (qD − βD)_{ij} := Σ q^{1−d} (u^{z−r} − u^{z−r+1}), over
the rows v ≤ z < l of column i and w ≤ r < m of column j: the contribution
to qD − βD = q(1 − u)D of the ordered pairs (a, b) of cells of λ/ν with a
in column i and b in column j. -/
def twistedEnd (v l w m : ℕ) (d : ℤ) : G :=
  ∑ z ∈ Ico v l, ∑ r ∈ Ico w m,
    (F (1 - d) ((z : ℤ) - r) - F (1 - d) ((z : ℤ) - r + 1))

/-- For v ≤ l and w ≤ m, (T_0 − T_0/β)_{ij} − (qD − βD)_{ij} = R_ij:
multiplying the endomorphism term by 1 − u leaves only the two ends of the
chain of column i. -/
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

/-- For one column with v ≤ l, the hook terms of arm 0 of its cells of λ/ν
cancel its own remainder R_ii:
Σ_{v ≤ r < l} η_{v,l}(0, r) + R_ii = 0. -/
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

/-- For v ≤ l, w ≤ m, w ≤ v and m ≤ l (the inequalities between the lengths of
a column i and a column j to its right), the hook terms of column i at the
rows of the cells of λ/ν in column j, plus the remainder R_ji of the
reversed pair, give the change of interaction:
Σ_{w ≤ r < m} η_{v,l}(d, r) + R_ji = 𝒜_d(l − m) − 𝒜_d(v − w).
No inequality between the added heights l − v and m − w is assumed. -/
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

/-- The identity for a pair of distinct growing columns, under the hypotheses
of `hook_add_reverse`: the arm increments of the cells of λ/ν in column j,
for the hook terms of column i, plus R_ij and R_ji, equal the change of
interaction plus R_ij − R_ij^*:

  Σ_{w ≤ r < m} (η_{v,l}(d, r) − η_{v,l}(d − 1, r)) + R_ij + R_ji
    = 𝒜_d(l − m) − 𝒜_d(v − w) + R_ij − R_ij^*.

This is the pair term of (11) in `ambient_theorem.md`, §4. The proof uses
R_ij^* = Σ_{w ≤ r < m} η_{v,l}(d − 1, r), the hook terms at the previous
arm d − 1. -/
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

/-- For a finite linearly ordered index set, Σ_i Σ_j f(i, j) equals
Σ_i f(i, i) plus the sum over i < j of f(i, j) + f(j, i). -/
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
