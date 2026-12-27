import StanleyConj.MacdonaldColumnRemoval

/-!
# Lowering a one-row polynomial on a block of letters

We prove the one-row case of the length bound of `column_lowering.md`, 16
December 2026, §2, Theorem 2 (6). In the determinant (9), group terms that
differ only in the shift of the row assigned to column zero. The one-letter
recurrence of `SymFun.coeff_toPoly_gFun_shift` replaces column zero by column
one while decreasing the index of g by one. A block of size at least two then
has two equal columns. Arbitrary additional shifts outside the block are
allowed.
-/

noncomputable section
open Finset MvPolynomial
namespace SymFun.ColumnSplit

variable {K : Type*} [Field K] {n m : ℕ}

/-- The Vandermonde matrix after scaling the letters selected by I. -/
def blockMatrix (t : K) (x : Fin m → K) (I : Finset (Fin m)) :=
  Matrix.vandermonde (fun i => if i ∈ I then t*x i else x i)

/-- Pair the subsets differing at a single row. A recurrence at this row
moves its letter into the determinant product. The other rows give the
same multiplier for both subsets. -/
theorem pair_row (i : Fin m) (t x : K)
    (F G A : Finset (Fin m) → K)
    (ha : ∀ I, i ∉ I → A (insert i I) = A I)
    (h : ∀ I, i ∉ I → F I - F (insert i I) = x * (G I - t * G (insert i I))) :
    (∑ I ∈ (univ : Finset (Fin m)).powerset, (-1 : K)^I.card * A I * F I) =
    ∑ I ∈ (univ : Finset (Fin m)).powerset,
      (-1 : K)^I.card * A I * (if i ∈ I then t*x else x) * G I := by
  have he : (univ : Finset (Fin m)) = insert i (univ.erase i) :=
    (insert_erase (mem_univ i)).symm
  rw [he,sum_powerset_insert (notMem_erase _ _),sum_powerset_insert (notMem_erase _ _),
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun I hI => ?_
  have hi : i ∉ I := fun hm => notMem_erase i univ (mem_powerset.mp hI hm)
  rw [ha I hi,card_insert_of_notMem hi,pow_succ,ite_eq_right hi,ite_eq_left (mem_insert_self ..)]
  linear_combination ((-1 : K)^I.card * A I) * h I hi

/-- Under the one-letter recurrence the alternating sum of determinants
vanishes on every block with two or more letters. -/
theorem block_cancel (hm : 1 < m) (t : K) (x : Fin m → K)
    (F G : Finset (Fin m) → K)
    (h : ∀ i I, i ∉ I → F I - F (insert i I) = x i * (G I - t * G (insert i I))) :
    ∑ I ∈ (univ : Finset (Fin m)).powerset,
      (-1 : K)^I.card * (blockMatrix t x I).det * F I = 0 := by
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,hm⟩
  let M := blockMatrix t x
  let N := fun I => (M I).updateCol a (fun k => M I k b)
  have hz (I) : (N I).det = 0 := by
    apply Matrix.det_zero_of_column_eq (show a ≠ b by simp [a,b])
    simp [N, show b ≠ a by simp [a,b]]
  refine Eq.trans (b := ∑ I ∈ (univ : Finset (Fin m)).powerset,
    (-1 : K)^I.card * (N I).det * G I) ?_ (by simp [hz])
  change (∑ I ∈ (univ : Finset (Fin m)).powerset, (-1 : K)^I.card * (M I).det * F I) = _
  simp only [Matrix.det_apply',mul_sum,sum_mul]
  rw [sum_comm,sum_comm (s := (univ : Finset (Fin m)).powerset)]
  refine sum_congr rfl fun σ _ => ?_
  let A := fun I => ∏ j ∈ univ.erase a, M I (σ j) j
  have ha (I) (_ : σ a ∉ I) : A (insert (σ a) I) = A I := by
    refine prod_congr rfl fun j hj => ?_
    have hj' := σ.injective.ne (mem_erase.mp hj).1
    simp [M,blockMatrix,Matrix.vandermonde_apply,hj']
  have h1 (I) : (∏ j, M I (σ j) j) = A I := by
    rw [← prod_erase_mul _ _ (mem_univ a)]
    simp [M,blockMatrix,Matrix.vandermonde_apply,a,A]
  have h2 (I) : (∏ j, N I (σ j) j) =
      A I * (if σ a ∈ I then t*x (σ a) else x (σ a)) := by
    rw [← prod_erase_mul _ _ (mem_univ a)]
    congr 1
    · refine prod_congr rfl fun j hj => ?_
      simp [N,(mem_erase.mp hj).1]
    · simp [N,M,blockMatrix,Matrix.vandermonde_apply,b]
  have he := pair_row (σ a) t (x (σ a)) F G A ha (h (σ a))
  simp only [h1,h2]
  simp only [← mul_assoc]
  simp_rw [mul_comm ((-1 : K)^_) (↑(Equiv.Perm.sign σ) : K), mul_assoc (↑(Equiv.Perm.sign σ) : K)]
  rw [← mul_sum,← mul_sum]
  exact congrArg ((↑(Equiv.Perm.sign σ) : K) * ·) he

/-- The crossing sum on a block equals a signed sum of shifted
Vandermonde determinants divided by the unshifted determinant. -/
theorem block_difference_at (v : Localized n) (e : Fin m ↪ Fin n) (f : Finset (Fin n) → Localized n) :
    difference v (univ.map e) f =
      (∑ I ∈ (univ : Finset (Fin m)).powerset,
        (-v)^I.card *
          (blockMatrix (scalar n macT) (fun i => letter (e i)) I).det * f (I.map e)) /
          (Matrix.vandermonde fun i => letter (e i)).det := by
  rw [difference,sum_subalphabet e,sum_div]
  refine sum_congr rfl fun I _ => ?_
  have hr := vandermonde_ratio (scalar n macT) (fun i => letter (e i))
    (letter_injective.comp e.injective) I
  have hc : Iᶜ.map e = univ.map e \ I.map e := by
    change (univ \ I).map e = _
    rw [Finset.map_sdiff]
  have he : scalar n macT ^ (I.card.choose 2) * crossing (I.map e) (univ.map e \ I.map e) =
      (blockMatrix (scalar n macT) (fun i => letter (e i)) I).det /
      (Matrix.vandermonde fun i => letter (e i)).det := by
    rw [← hc,blockMatrix,hr]
    simp only [crossing,prod_map,map_sub,map_mul,scalar,letter,RingHom.comp_apply]
  rw [card_map,mul_assoc _ _ (crossing _ _),he]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- At parameter one the determinant expansion computes the numerator
of lowering on the embedded subalphabet. -/
theorem block_difference (e : Fin m ↪ Fin n) (f : Finset (Fin n) → Localized n) :
    difference 1 (univ.map e) f =
      (∑ I ∈ (univ : Finset (Fin m)).powerset,
        (-1 : Localized n)^I.card *
          (blockMatrix (scalar n macT) (fun i => letter (e i)) I).det * f (I.map e)) /
          (Matrix.vandermonde fun i => letter (e i)).det := by
  exact block_difference_at 1 e f

/-- A constant is killed on every nonempty block by the degree-zero
column of the Vandermonde. -/
theorem lower_one {B : Finset (Fin n)} (hb : 0 < B.card) :
    lower B 1 = 0 := by
  let e := (B.orderEmbOfFin rfl).toEmbedding
  have he : univ.map e = B := B.map_orderEmbOfFin_univ rfl
  have h := block_difference e (shifted 1)
  rw [he] at h
  rw [lower_eq_difference,h]
  simp only [shifted,map_one,mul_one,blockMatrix,vandermonde_sum]
  have hz : (∏ i : Fin B.card, (1 + (-1 : Localized n)*scalar n macT ^ (i : ℕ))) = 0 :=
    prod_eq_zero (mem_univ (⟨0,hb⟩ : Fin B.card)) (by simp)
  rw [hz,zero_mul,zero_div,zero_div]

/-- A shift at a fresh letter can be applied before the shifts on I. -/
theorem shifted_insert {I : Finset (Fin n)} {i : Fin n} (hi : i ∉ I) (f : Alphabet n) :
    shifted f (insert i I) = shifted (qShift macQ i f) I := by
  have hq : qShift macQ i = shiftOp macQ {i} := by simp [shiftOp,qShift]
  rw [hq,← shift_union (disjoint_singleton_left.mpr hi),singleton_union]

/-- The recurrence for g on one letter, with any other letters already
shifted. It identifies the factor selected by column zero with the
factor selected by column one on the preceding g. -/
theorem shifted_row {I : Finset (Fin n)} {i : Fin n} (hi : i ∉ I) (r : ℕ) :
    shifted (toPoly n (gFun macQ macT (r+1))) I -
        shifted (toPoly n (gFun macQ macT (r+1))) (insert i I) =
      letter i * (shifted (toPoly n (gFun macQ macT r)) I -
        scalar n macT * shifted (toPoly n (gFun macQ macT r)) (insert i I)) := by
  have he := coeff_toPoly_gFun_shift (t := macT) (fun _ hr => macQ_pow_ne_one hr) i
    (Nat.le_add_left 1 r)
  rw [Nat.add_sub_cancel] at he
  have hx : shiftOp macQ I (C macT) = C macT := by simp [shiftOp]
  have hh := congrArg (fun x => shifted x I) he
  rw [shifted_insert hi,shifted_insert hi]
  simp only [shifted,map_sub,map_mul,hx,shiftOp_X,ite_eq_right hi,scalar,letter,
    RingHom.comp_apply] at hh ⊢
  linear_combination -hh

/-- The generating Macdonald operator at one kills a one-row function
on any block with at least two letters. It still does so after any
disjoint simultaneous q-shift. -/
theorem lower_row {B J : Finset (Fin n)} (hd : Disjoint J B)
    (hb : 1 < B.card) (r : ℕ) :
    lower B (shiftOp macQ J (toPoly n (gFun macQ macT r))) = 0 := by
  cases r with
  | zero => rw [gFun_zero,map_one,map_one,lower_one (by omega)]
  | succ r =>
    let e := (B.orderEmbOfFin rfl).toEmbedding
    have he : univ.map e = B := B.map_orderEmbOfFin_univ rfl
    let f := fun k => shiftOp macQ J (toPoly n (gFun macQ macT k))
    have hf (k) (I : Finset (Fin B.card)) :
        shifted (f k) (I.map e) = shifted (toPoly n (gFun macQ macT k)) (J ∪ I.map e) := by
      exact (shift_union (hd.mono_right ((map_subset_map.mpr (subset_univ I)).trans he.le)) _).symm
    have hc := block_difference e (shifted (f (r+1)))
    rw [he] at hc
    change lower B (f (r+1)) = _
    rw [lower_eq_difference,hc]
    have hz := block_cancel hb (scalar n macT) (fun i => letter (e i))
      (fun I => shifted (f (r+1)) (I.map e)) (fun I => shifted (f r) (I.map e))
    suffices h : ∀ (i : Fin B.card) (I : Finset (Fin B.card)), i ∉ I →
        shifted (f (r+1)) (I.map e) - shifted (f (r+1)) ((insert i I).map e) =
          letter (e i) * (shifted (f r) (I.map e) -
            scalar n macT * shifted (f r) ((insert i I).map e)) by
      rw [hz h,zero_div,zero_div]
    intro i I hi
    have hm : e i ∈ B := he.le (mem_map_of_mem _ (mem_univ i))
    have hn : e i ∉ J ∪ I.map e := by
      simp [Finset.disjoint_right.mp hd hm,hi]
    simp only [hf]
    simp only [Finset.map_insert,union_insert]
    exact shifted_row hn r

end SymFun.ColumnSplit
