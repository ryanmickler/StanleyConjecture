import StanleyConj.GeoStatements
import StanleyConj.GeoDegeneration
import StanleyConj.GeoDimsPlus
import StanleyConj.GeoDimsMinus

/-!
# Theorem 1: nonnegativity of `𝒞(𝒫)` and `𝒞(𝒩)`

Proves that `ε 𝒞(𝒫)` and `-ε 𝒞(𝒩)` are combinations, with coefficients in `ℕ`, of products of
hooks of positive and negative coordinates (`classP_nonneg`, `classN_nonneg`, the statements
`ClassPNonneg` and `ClassNNonneg` of `GeoStatements.lean`), and that `P_C` is nonnegative given the
identification of `P_C` with `ε 𝒞(𝒫)` (`PC_nonneg_of_jackIdentification`).

**Sources.** `geo_section_draft.tex` (version of 5 December 2026), the proof of Theorem
`geo:thm:main` (subsection "The two dimensions, and the proof") for the classes, with Proposition
`geo:prop:degeneration`, Lemma `geo:lem:P` and Lemma `geo:lem:dims`. It is ours and unpublished.

For `𝒫`: `dim 𝒫 ≥ n²` (`le_krullDim_Pideal`), `dim (𝒫 ∩ 𝕍'⁺) ≤ C(n,2) + 1` and
`dim (𝒫 ∩ 𝕍'⁻) ≤ C(n+1,2) - 1` (`dimP_plus`, `dimP_minus`). With
Prop. `geo:prop:degeneration` (a) (`krullDim_le_add`) this gives `dim 𝒫 = n²`. `𝕍'` has `n²`
positive and `n² + 1` negative coordinates, so `degeneration_nonneg` applies with the sign
`(-1)^{n² + 1 - (C(n+1,2) - 1)} = (-1)^{C(n,2) + 2} = ε`. On a positive coordinate the weight is
the hook, and on a negative one it is minus the hook.
-/

open MvPolynomial

namespace Geo

noncomputable section

variable {n : ℕ}

/-! ## Helper lemmas: counting coordinates, weights and hooks -/

namespace Theorem1

/-- For every natural number `n`, the binomial coefficients satisfy `C(n,2) + C(n+1,2) = n²`. -/
lemma choose_two_add_choose_two (n : ℕ) : n.choose 2 + (n + 1).choose 2 = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right]
    rw [Nat.choose_succ_succ k 1, Nat.choose_one_right] at ih ⊢
    nlinarith [ih]

/-- `Coord n ≃ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ Unit`, with `A_ij ↦ (i, j)`,
`B_ji ↦ (i, j)` and `B_p ↦ ()`. -/
def coordEquiv (n : ℕ) : Coord n ≃ (Fin n × Fin n) ⊕ ((Fin n × Fin n) ⊕ Unit) where
  toFun
    | .A i j => .inl (i, j)
    | .B j i => .inr (.inl (i, j))
    | .Bp => .inr (.inr ())
  invFun
    | .inl (i, j) => .A i j
    | .inr (.inl (i, j)) => .B j i
    | .inr (.inr _) => .Bp
  left_inv m := by cases m <;> rfl
  right_inv x := by rcases x with ⟨i, j⟩ | ⟨i, j⟩ | ⟨⟩ <;> rfl

/-- `NCoord n ≃ (Fin n × Fin n) ⊕ (Fin n × Fin n)`, with `A_ij ↦ (i, j)` and `B_ji ↦ (i, j)`. -/
def ncoordEquiv (n : ℕ) : NCoord n ≃ (Fin n × Fin n) ⊕ (Fin n × Fin n) where
  toFun
    | .A i j => .inl (i, j)
    | .B j i => .inr (i, j)
  invFun
    | .inl (i, j) => .A i j
    | .inr (i, j) => .B j i
  left_inv m := by cases m <;> rfl
  right_inv x := by rcases x with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl

/-- `[j ≤ i] + [i < j] = 1`: on each lattice box `(i, j)` exactly one of `A_ij`, `B_ji` is
positive. -/
lemma ite_le_add_ite_lt (i j : Fin n) :
    ((if j ≤ i then 1 else 0) + if i < j then 1 else 0 : ℕ) = 1 := by
  by_cases h : j ≤ i
  · rw [if_pos h, if_neg (not_lt.mpr h)]
  · rw [if_neg h, if_pos (not_le.mp h)]

lemma sum_box_one :
    ∑ x : Fin n × Fin n, (((if x.2 ≤ x.1 then 1 else 0) + if x.1 < x.2 then 1 else 0 : ℕ)) =
      n ^ 2 := by
  simp only [ite_le_add_ite_lt, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul, mul_one, sq]

/-- Exactly `n²` of the `2n² + 1` coordinates `A_ij`, `B_ji`, `B_p` of `𝕍'` are positive
(`isPlus`). -/
lemma card_isPlus_true :
    (Finset.univ.filter fun m : Coord n => isPlus m = true).card = n ^ 2 := by
  rw [Finset.card_filter, Fintype.sum_equiv (coordEquiv n) _
    (fun x => if isPlus ((coordEquiv n).symm x) = true then 1 else 0)
    (fun m => by simp only [Equiv.symm_apply_apply]), Fintype.sum_sum_type, Fintype.sum_sum_type,
    ← sum_box_one]
  simp only [coordEquiv, Equiv.coe_fn_symm_mk, isPlus, decide_eq_true_eq,
    Finset.univ_unique, Finset.sum_singleton, Bool.false_eq_true, if_false, add_zero]
  rw [← Finset.sum_add_distrib]

/-- `𝕍'` has `n² + 1` negative coordinates. -/
lemma card_isPlus_false :
    (Finset.univ.filter fun m : Coord n => isPlus m = false).card = n ^ 2 + 1 := by
  rw [Finset.card_filter, Fintype.sum_equiv (coordEquiv n) _
    (fun x => if isPlus ((coordEquiv n).symm x) = false then 1 else 0)
    (fun m => by simp only [Equiv.symm_apply_apply]), Fintype.sum_sum_type, Fintype.sum_sum_type,
    ← sum_box_one]
  simp only [coordEquiv, Equiv.coe_fn_symm_mk, isPlus, decide_eq_false_iff_not, not_le,
    not_lt, Finset.univ_unique, Finset.sum_singleton, if_true]
  rw [← add_assoc, ← Finset.sum_add_distrib, add_left_inj]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [add_comm]

/-- Exactly `n²` of the coordinates `A_ij`, `B_ji` of `𝕍` are positive (`isPlus`). -/
lemma card_isPlusN_true :
    (Finset.univ.filter fun m : NCoord n => isPlus m.toCoord = true).card = n ^ 2 := by
  rw [Finset.card_filter, Fintype.sum_equiv (ncoordEquiv n) _
    (fun x => if isPlus ((ncoordEquiv n).symm x).toCoord = true then 1 else 0)
    (fun m => by simp only [Equiv.symm_apply_apply]), Fintype.sum_sum_type, ← sum_box_one]
  simp only [ncoordEquiv, Equiv.coe_fn_symm_mk, NCoord.toCoord, isPlus, decide_eq_true_eq]
  rw [← Finset.sum_add_distrib]

/-- Exactly `n²` of the coordinates `A_ij`, `B_ji` of `𝕍` are negative (`isPlus` is false). -/
lemma card_isPlusN_false :
    (Finset.univ.filter fun m : NCoord n => isPlus m.toCoord = false).card = n ^ 2 := by
  rw [Finset.card_filter, Fintype.sum_equiv (ncoordEquiv n) _
    (fun x => if isPlus ((ncoordEquiv n).symm x).toCoord = false then 1 else 0)
    (fun m => by simp only [Equiv.symm_apply_apply]), Fintype.sum_sum_type, ← sum_box_one]
  simp only [ncoordEquiv, Equiv.coe_fn_symm_mk, NCoord.toCoord, isPlus,
    decide_eq_false_iff_not, not_le, not_lt]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [add_comm]

/-- On a positive coordinate the weight is the hook. -/
lemma wP_eq_hookOf {m : Coord n} (h : isPlus m = true) : wP m = hookOf m := by
  cases m with
  | A i j =>
    simp only [isPlus, decide_eq_true_eq] at h
    simp [wP, hookOf, hookU, h]
  | B j i =>
    simp only [isPlus, decide_eq_true_eq] at h
    simp [wP, hookOf, hookL, not_le.mpr h]
  | Bp => simp [isPlus] at h

/-- On a negative coordinate the weight is minus the hook. -/
lemma neg_wP_eq_hookOf {m : Coord n} (h : isPlus m = false) : -wP m = hookOf m := by
  cases m with
  | A i j =>
    simp only [isPlus, decide_eq_false_iff_not] at h
    simp [wP, hookOf, hookU, h]
  | B j i =>
    simp only [isPlus, decide_eq_false_iff_not, not_lt] at h
    simp [wP, hookOf, hookL, h]
  | Bp => simp [wP, hookOf]

/-- On a positive coordinate of `𝕍` the weight is the hook. -/
lemma wN_eq_hookOfN {m : NCoord n} (h : isPlus m.toCoord = true) : wN m = hookOfN m :=
  wP_eq_hookOf h

/-- On a negative coordinate of `𝕍` the weight is minus the hook. -/
lemma neg_wN_eq_hookOfN {m : NCoord n} (h : isPlus m.toCoord = false) : -wN m = hookOfN m :=
  neg_wP_eq_hookOf h

/-- `eps n ^ 2 = 1`. -/
lemma eps_mul_eps (n : ℕ) : eps n * eps n = 1 := by
  rw [eps, ← mul_pow]
  simp

end Theorem1

/-- **Theorem 1 (i)**, `ClassPNonneg n` for `n ≥ 2`: `ε 𝒞(𝒫)` is a combination, with coefficients
in `ℕ`, of products of the hooks of `C(n+1,2) - 1` positive and `C(n,2) + 2` negative coordinates
of `𝕍'`. -/
theorem classP_nonneg (hn : 2 ≤ n) : ClassPNonneg n := by
  obtain ⟨χ, hχ⟩ := chamberP hn
  have hchoose := Theorem1.choose_two_add_choose_two n
  have hc1 : 1 ≤ (n + 1).choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    omega
  have hprime := Pideal_isPrime (n := n) (by omega)
  have hsum : (n.choose 2 + 1) + ((n + 1).choose 2 - 1) = n ^ 2 := by omega
  have hdim : krullDim (Pideal n) =
      (((n.choose 2 + 1) + ((n + 1).choose 2 - 1) : ℕ) : WithBot ℕ∞) := by
    rw [hsum]
    apply le_antisymm
    · calc krullDim (Pideal n)
          ≤ krullDim (idealPlus isPlus (Pideal n)) + krullDim (idealMinus isPlus (Pideal n)) :=
            krullDim_le_add wP (wP_positive hn) isPlus χ hχ (Pideal n) Pideal_homogeneous
              hprime.ne_top
        _ ≤ ((n.choose 2 + 1 : ℕ) : WithBot ℕ∞) + (((n + 1).choose 2 - 1 : ℕ) : WithBot ℕ∞) :=
            add_le_add (dimP_plus hn) (dimP_minus hn)
        _ = ((n ^ 2 : ℕ) : WithBot ℕ∞) := by rw [← Nat.cast_add, hsum]
    · exact le_krullDim_Pideal (by omega)
  obtain ⟨c, hc, heq⟩ := degeneration_nonneg wP (wP_positive hn) isPlus χ hχ (Pideal n)
    Pideal_homogeneous hprime (n.choose 2 + 1) ((n + 1).choose 2 - 1) hdim (dimP_plus hn)
    (dimP_minus hn)
  refine ⟨c, fun p hp => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hc p hp
    rw [Theorem1.card_isPlus_true] at h3
    rw [Theorem1.card_isPlus_false] at h4
    exact ⟨h1, h2, by omega, by omega⟩
  · have hsign : n ^ 2 + 1 - ((n + 1).choose 2 - 1) = n.choose 2 + 2 := by omega
    rw [Theorem1.card_isPlus_false, hsign] at heq
    have heps : (eps n : ℚ) = (-1 : ℚ) ^ (n.choose 2 + 2) := by simp [eps, pow_add]
    rw [heps, classP, heq]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : c p = 0
    · simp [hp]
    obtain ⟨h1, h2, -, -⟩ := hc p hp
    rw [Finset.prod_congr rfl fun m hm => congrArg lin (Theorem1.wP_eq_hookOf (h1 m hm)),
      Finset.prod_congr rfl fun m hm => congrArg lin (Theorem1.neg_wP_eq_hookOf (h2 m hm))]

/-- **Theorem 1 (ii)**, `ClassNNonneg n` for `n ≥ 2`: `-ε 𝒞(𝒩)` is a combination, with
coefficients in `ℕ`, of products of the hooks of `C(n+1,2) - 1` positive and `C(n,2) + 1` negative
coordinates of `𝕍`. -/
theorem classN_nonneg (hn : 2 ≤ n) : ClassNNonneg n := by
  obtain ⟨χ, hχ⟩ := chamberN hn
  have hchoose := Theorem1.choose_two_add_choose_two n
  have hc1 : 1 ≤ (n + 1).choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    omega
  have hprime := Nideal_isPrime (n := n) (by omega)
  have hsum : (n.choose 2 + 1) + ((n + 1).choose 2 - 1) = n ^ 2 := by omega
  have hdim : krullDim (Nideal n) =
      (((n.choose 2 + 1) + ((n + 1).choose 2 - 1) : ℕ) : WithBot ℕ∞) := by
    rw [hsum]
    apply le_antisymm
    · calc krullDim (Nideal n)
          ≤ krullDim (idealPlus (fun m : NCoord n => isPlus m.toCoord) (Nideal n)) +
              krullDim (idealMinus (fun m : NCoord n => isPlus m.toCoord) (Nideal n)) :=
            krullDim_le_add wN wN_positive _ χ hχ (Nideal n) Nideal_homogeneous hprime.ne_top
        _ ≤ ((n.choose 2 + 1 : ℕ) : WithBot ℕ∞) + (((n + 1).choose 2 - 1 : ℕ) : WithBot ℕ∞) :=
            add_le_add (dimN_plus hn) (dimN_minus hn)
        _ = ((n ^ 2 : ℕ) : WithBot ℕ∞) := by rw [← Nat.cast_add, hsum]
    · exact le_krullDim_Nideal (by omega)
  obtain ⟨c, hc, heq⟩ := degeneration_nonneg wN wN_positive _ χ hχ (Nideal n)
    Nideal_homogeneous hprime (n.choose 2 + 1) ((n + 1).choose 2 - 1) hdim (dimN_plus hn)
    (dimN_minus hn)
  refine ⟨c, fun p hp => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hc p hp
    rw [Theorem1.card_isPlusN_true] at h3
    rw [Theorem1.card_isPlusN_false] at h4
    exact ⟨h1, h2, by omega, by omega⟩
  · have hsign : n ^ 2 - ((n + 1).choose 2 - 1) = n.choose 2 + 1 := by omega
    rw [Theorem1.card_isPlusN_false, hsign] at heq
    have heps : -(eps n : ℚ) = (-1 : ℚ) ^ (n.choose 2 + 1) := by simp [eps, pow_succ]
    rw [heps, classN, heq]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : c p = 0
    · simp [hp]
    obtain ⟨h1, h2, -, -⟩ := hc p hp
    rw [Finset.prod_congr rfl fun m hm => congrArg lin (Theorem1.wN_eq_hookOfN (h1 m hm)),
      Finset.prod_congr rfl fun m hm => congrArg lin (Theorem1.neg_wN_eq_hookOfN (h2 m hm))]

/-- With `JackIdentification`, Theorem 1 (i) gives the nonnegativity of `P_C`. -/
theorem PC_nonneg_of_jackIdentification (hn : 2 ≤ n) (hJ : JackIdentification n) :
    PCNonneg n := by
  obtain ⟨c, hc, heq⟩ := classP_nonneg hn
  refine ⟨c, hc, ?_⟩
  rw [← heq, Algebra.smul_def, map_mul, hJ.2, map_intCast, map_intCast, ← mul_assoc,
    ← Int.cast_mul, Theorem1.eps_mul_eps, Int.cast_one, one_mul]

end

end Geo
