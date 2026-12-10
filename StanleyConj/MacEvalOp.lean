import StanleyConj.MacEigen

/-!
# Macdonald's operators `D_n^r` at the points `q^β t^δ`

Gives the value of `D_n^r f` at the points `u_β`, as in Macdonald VI §6, (6.1)–(6.2), p. 331, and
the product formula for the coefficients `A_I` (VI (3.4)_r, p. 315). For `β ∈ ℤ^n` let `u_β` be the
point `(q^{β_1} t^{n-1}, …, q^{β_n})` (`MacPieri.uPt β`; for a partition `μ` it is the point of
the book's homomorphism `u_μ`). For a symmetric polynomial `f`,
`(D_n^r f)(u_β) = Σ_{|I| = r} A_I(u_β) f(u_{β + ε_I})` (`MacPieri.eval_uPt_macD`), where
`A_I(x) = a_δ(T_{t,x_I} x) / a_δ(x)` (`MacPieri.Aco`), and
`A_I(x) = t^{r(r-1)/2} Π_{i ∈ I, j ∉ I} (t x_i - x_j) / (x_i - x_j)` (VI (3.4)_r;
`MacPieri.macdonald1995_vi_eq_3_5_r_vandermonde_shift_ratio`).
-/

open Finset MvPolynomial SymFun YoungDiagram

noncomputable section

namespace MacPieri

variable {n : ℕ}

/-- The point `x` with the coordinates in `I` multiplied by `u`. -/
def scl (u : QQt) (I : Finset (Fin n)) (x : Fin n → QQt) : Fin n → QQt :=
  fun i => if i ∈ I then u * x i else x i

theorem eval_shiftOp (u : QQt) (I : Finset (Fin n)) (x : Fin n → QQt)
    (p : MvPolynomial (Fin n) QQt) : eval x (shiftOp u I p) = eval (scl u I x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [shiftOp]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, shiftOp_X, eval_X]
    unfold scl
    split_ifs <;> simp

/-- The value of `a_δ` at `x`. -/
def vand (x : Fin n → QQt) : QQt := ∏ i : Fin n, ∏ j ∈ Ioi i, (x i - x j)

theorem eval_vandermondeProd (x : Fin n → QQt) : eval x (vandermondeProd n QQt) = vand x := by
  simp [vandermondeProd, vand, map_prod]

theorem vand_ne_zero {x : Fin n → QQt} (hx : Function.Injective x) : vand x ≠ 0 :=
  prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j hj =>
    sub_ne_zero.2 fun h => (ne_of_gt (mem_Ioi.1 hj)) (hx h).symm

/-- Macdonald VI (3.4)_r at a point: `a_δ(x) (D_n^r f)(x) = Σ_I a_δ(T_{t,I} x) f(T_{q,I} x)`. -/
theorem vand_mul_eval_macD {r : ℕ} {q t : QQt} {f : MvPolynomial (Fin n) QQt}
    (hf : f.IsSymmetric) (x : Fin n → QQt) :
    vand x * eval x (macD n r q t f) =
      ∑ I ∈ (univ : Finset (Fin n)).powersetCard r, vand (scl t I x) * eval (scl q I x) f := by
  rw [← eval_vandermondeProd, ← map_mul, macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd hf, macDNum, map_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [map_mul, eval_shiftOp, eval_shiftOp, eval_vandermondeProd]

/-! ### The points `u_β` -/

/-- The point `u_β = (q^{β_1} t^{n-1}, …, q^{β_n})`. -/
def uPt (β : Fin n → ℤ) : Fin n → QQt := fun j => macQ ^ β j * macT ^ (n - 1 - (j : ℕ))

/-- Every coordinate of `u_β` is nonzero. -/
theorem uPt_ne_zero (β : Fin n → ℤ) (j : Fin n) : uPt β j ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ macQ_ne_zero) (pow_ne_zero _ macT_ne_zero)

/-- Multiplying the coordinates of `u_β` in `I` by `q` gives `u_{β + ε_I}`, where `ε_I` is the
indicator vector of `I` (`PairForm.indInt I`). -/
theorem scl_macQ_uPt (I : Finset (Fin n)) (β : Fin n → ℤ) :
    scl macQ I (uPt β) = uPt (β + PairForm.indInt I) := by
  funext j
  unfold scl uPt PairForm.indInt
  simp only [Pi.add_apply]
  split_ifs
  · rw [zpow_add_one₀ macQ_ne_zero]; ring
  · rw [add_zero]

/-- `q^A t^B ≠ 1` unless `A = B = 0`. -/
theorem qt_zpow_ne_one {A B : ℤ} (h : A ≠ 0 ∨ B ≠ 0) : (macQ : QQt) ^ A * macT ^ B ≠ 1 := by
  intro h1
  obtain ⟨m, rfl | rfl⟩ := B.eq_nat_or_neg
  · apply one_sub_macQ_zpow_mul_macT_pow_ne_zero (A := A) (n := m)
      (h.imp id fun h => by exact_mod_cast h)
    rw [← zpow_natCast macT, h1, sub_self]
  · apply one_sub_macQ_zpow_mul_macT_pow_ne_zero (A := -A) (n := m)
      (h.imp (fun h => by omega) fun h => by
        intro h0; apply h; rw [h0]; rfl)
    have h2 : (macQ : QQt) ^ (-A) * macT ^ (m : ℤ) = 1 := by
      have := congrArg (·⁻¹) h1
      simp only [mul_inv, inv_one, ← zpow_neg, neg_neg] at this
      exact this
    rw [← zpow_natCast macT, h2, sub_self]

/-- For coordinates `i`, `j` of `u_β`: `u_β(i) = u_β(j) · q^{β_i - β_j} t^{j - i}`. -/
theorem uPt_eq_mul (β : Fin n → ℤ) (i j : Fin n) :
    uPt β i = uPt β j * (macQ ^ (β i - β j) * macT ^ (((j : ℕ) : ℤ) - (i : ℕ))) := by
  unfold uPt
  rw [← zpow_natCast macT, ← zpow_natCast macT, mul_mul_mul_comm, ← zpow_add₀ macQ_ne_zero,
    ← zpow_add₀ macT_ne_zero]
  have hi := i.2
  have hj := j.2
  congr 2
  · ring
  · omega

/-- `q^A t^B u_i ≠ u_j` unless `β_i - β_j + A = 0` and `j - i + B = 0`. -/
theorem uPt_mul_ne (β : Fin n → ℤ) (i j : Fin n) (A B : ℤ)
    (h : β i - β j + A ≠ 0 ∨ ((j : ℕ) : ℤ) - (i : ℕ) + B ≠ 0) :
    macQ ^ A * macT ^ B * uPt β i ≠ uPt β j := by
  intro h1
  rw [uPt_eq_mul β i j] at h1
  have h2 : macQ ^ (β i - β j + A) * macT ^ (((j : ℕ) : ℤ) - (i : ℕ) + B) = (1 : QQt) := by
    apply mul_left_cancel₀ (uPt_ne_zero β j)
    rw [mul_one, zpow_add₀ macQ_ne_zero, zpow_add₀ macT_ne_zero]
    linear_combination h1
  exact qt_zpow_ne_one h h2

/-- The coordinates of `u_β` are pairwise distinct. -/
theorem uPt_injective (β : Fin n → ℤ) : Function.Injective (uPt β) := by
  intro i j h
  by_contra hne
  refine uPt_mul_ne β i j 0 0 (Or.inr ?_) (by simpa using h)
  have : (i : ℕ) ≠ j := fun h => hne (Fin.ext h)
  omega

theorem vand_uPt_ne_zero (β : Fin n → ℤ) : vand (uPt β) ≠ 0 := vand_ne_zero (uPt_injective β)

/-- `A_I` at the point `u_β`: `a_δ(T_{t,I} u_β) / a_δ(u_β)`. -/
def Aco (I : Finset (Fin n)) (β : Fin n → ℤ) : QQt :=
  vand (scl macT I (uPt β)) / vand (uPt β)

/-- **Macdonald VI (6.2) at the points `u_β`.** For a symmetric polynomial `f` in `n` variables and
`β ∈ ℤ^n`, `(D_n^r f)(u_β) = Σ_I A_I(u_β) f(u_{β+ε_I})`, the sum over the `r`-element subsets `I`
of `Fin n`. Here `D_n^r = macD n r macQ macT` and `A_I(u_β) = Aco I β`. -/
theorem eval_uPt_macD {r : ℕ} {f : MvPolynomial (Fin n) QQt} (hf : f.IsSymmetric)
    (β : Fin n → ℤ) :
    eval (uPt β) (macD n r macQ macT f) =
      ∑ I ∈ (univ : Finset (Fin n)).powersetCard r,
        Aco I β * eval (uPt (β + PairForm.indInt I)) f := by
  have h := vand_mul_eval_macD (r := r) (q := macQ) (t := macT) hf (uPt β)
  have hv := vand_uPt_ne_zero β
  rw [← mul_right_inj' hv, h, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [Aco, scl_macQ_uPt, ← mul_assoc, mul_div_cancel₀ _ hv]

/-! ### The product form of `A_I` -/

/-- `(t a - b) / (a - b)`. -/
def cc (a b : QQt) : QQt := (macT * a - b) / (a - b)

/-- `Π_{i ∈ I, j ∉ I} (t x_i - x_j) / (x_i - x_j)`. -/
def Aprod (I : Finset (Fin n)) (x : Fin n → QQt) : QQt :=
  ∏ i ∈ I, ∏ j ∈ Iᶜ, cc (x i) (x j)

theorem prod_Ioi_mul_swap {M : Type*} [CommMonoid M] (h : Fin n → Fin n → M) :
    ∏ i : Fin n, ∏ j ∈ Ioi i, h i j * h j i = ∏ i : Fin n, ∏ j ∈ univ.erase i, h i j := by
  simp only [prod_mul_distrib]
  have h2 : ∏ i : Fin n, ∏ j ∈ Ioi i, h j i = ∏ i : Fin n, ∏ j ∈ Iio i, h i j := by
    apply Finset.prod_comm'
    intro i j
    simp
  rw [h2, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [mul_comm, ← prod_union]
  · congr 1
    ext j
    simp only [mem_union, mem_Iio, mem_Ioi, mem_erase, mem_univ, and_true]
    exact lt_or_lt_iff_ne
  · rw [disjoint_left]
    intro j hj hj'
    exact lt_asymm (mem_Iio.1 hj) (mem_Ioi.1 hj')

theorem prod_pow_card_filter_lt (I : Finset (Fin n)) (c : QQt) :
    ∏ i ∈ I, c ^ (I.filter (i < ·)).card = c ^ (∑ a ∈ range I.card, a) := by
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [prod_insert has, card_insert_of_notMem has, sum_range_succ, pow_add, ← ih]
    have h1 : (insert a s).filter (a < ·) = ∅ := by
      rw [filter_eq_empty_iff]
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact lt_irrefl _
      · exact not_lt.2 (ha x hx).le
    rw [h1, card_empty, pow_zero, one_mul]
    have h2 : ∀ i ∈ s, c ^ ((insert a s).filter (i < ·)).card =
        c ^ (s.filter (i < ·)).card * c := by
      intro i hi
      rw [filter_insert, if_pos (ha i hi), card_insert_of_notMem
        (fun h => has (mem_filter.1 h).1), pow_succ]
    rw [prod_congr rfl h2, prod_mul_distrib, prod_const]

/-- **Macdonald VI (3.4)_r.** For distinct `x_i`,
`a_δ(T_{t,I} x) / a_δ(x) = t^{r(r-1)/2} Π_{i ∈ I, j ∉ I} (t x_i - x_j) / (x_i - x_j)`. -/
theorem macdonald1995_vi_eq_3_5_r_vandermonde_shift_ratio (I : Finset (Fin n)) {x : Fin n → QQt} (hx : Function.Injective x) :
    vand (scl macT I x) / vand x = macT ^ (∑ a ∈ range I.card, a) * Aprod I x := by
  classical
  set h : Fin n → Fin n → QQt := fun i j =>
    if i ∈ I then (if j ∈ I then (if i < j then macT else 1) else cc (x i) (x j)) else 1
    with hh
  have h1 : vand (scl macT I x) / vand x = ∏ i : Fin n, ∏ j ∈ Ioi i, h i j * h j i := by
    unfold vand
    rw [← prod_div_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_div_distrib]
    refine prod_congr rfl fun j hj => ?_
    have hij : i < j := mem_Ioi.1 hj
    have hne : x i - x j ≠ 0 := sub_ne_zero.2 fun h => (ne_of_lt hij) (hx h)
    have hne' : x j - x i ≠ 0 := sub_ne_zero.2 fun h => (ne_of_gt hij) (hx h)
    simp only [hh, scl, cc]
    by_cases hi : i ∈ I <;> by_cases hj' : j ∈ I
    · simp only [hi, hj', if_true, hij, not_lt.2 hij.le, if_false, mul_one]
      rw [← mul_sub, mul_div_cancel_right₀ _ hne]
    · simp only [hi, hj', if_true, if_false, mul_one]
    · simp only [hi, hj', if_true, if_false, one_mul]
      rw [div_eq_div_iff hne hne']
      ring
    · simp only [hi, hj', if_false, mul_one]
      exact div_self hne
  rw [h1, prod_Ioi_mul_swap]
  have h2 : ∀ i : Fin n, ∏ j ∈ univ.erase i, h i j =
      if i ∈ I then macT ^ (I.filter (i < ·)).card * ∏ j ∈ Iᶜ, cc (x i) (x j) else 1 := by
    intro i
    by_cases hi : i ∈ I
    · rw [if_pos hi]
      have hsplit : univ.erase i = I.erase i ∪ Iᶜ := by
        ext j
        simp only [mem_erase, mem_univ, and_true, mem_union, mem_compl]
        constructor
        · intro hne
          by_cases hj : j ∈ I
          · exact Or.inl ⟨hne, hj⟩
          · exact Or.inr hj
        · rintro (⟨hne, _⟩ | hj)
          · exact hne
          · rintro rfl; exact hj hi
      have hdisj : Disjoint (I.erase i) Iᶜ := by
        rw [disjoint_left]
        intro j hj hj'
        exact (mem_compl.1 hj') (mem_erase.1 hj).2
      rw [hsplit, prod_union hdisj]
      congr 1
      · have e1 : ∀ j ∈ I.erase i, h i j = if i < j then macT else 1 := fun j hj => by
          simp only [hh, hi, if_true, (mem_erase.1 hj).2]
        rw [prod_congr rfl e1, prod_ite, prod_const_one, mul_one, prod_const]
        congr 2
        ext j
        simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨⟨_, hj⟩, hij⟩; exact ⟨hj, hij⟩
        · rintro ⟨hj, hij⟩; exact ⟨⟨ne_of_gt hij, hj⟩, hij⟩
      · refine prod_congr rfl fun j hj => ?_
        simp only [hh, hi, if_true, mem_compl.1 hj, if_false]
    · rw [if_neg hi]
      exact prod_eq_one fun j _ => by simp only [hh, hi, if_false]
  rw [prod_congr rfl fun i _ => h2 i, prod_ite, prod_const_one, mul_one, filter_mem_eq_inter,
    univ_inter, prod_mul_distrib, prod_pow_card_filter_lt, Aprod]

/-- Macdonald VI (3.4)_r at the point `u_β`: for `|I| = r`,
`A_I(u_β) = t^{r(r-1)/2} Π_{i ∈ I, j ∉ I} (t u_i - u_j) / (u_i - u_j)` with `u = u_β`. -/
theorem Aco_eq (I : Finset (Fin n)) (β : Fin n → ℤ) :
    Aco I β = macT ^ (∑ a ∈ range I.card, a) * Aprod I (uPt β) :=
  macdonald1995_vi_eq_3_5_r_vandermonde_shift_ratio I (uPt_injective β)

end MacPieri

end
