import StanleyConj.MacdonaldColumnCrossing
import StanleyConj.MixedDifferenceHooks

/-!
# The symmetry of the active factor under exchanging its two ranks

The active factor of the Macdonald coefficient with a hook input depends on the number `p` of
ribbon components and on a rank `a < p` (`SymFun.HookRibbon.activeFactor`). Put `b = p - 1 - a`.
We prove

`activeFactor p a β X Y = activeFactor p b β⁻¹ X (β Y)`

at distinct nodes (`activeFactor_dual`). Exchanging `q` and `t` replaces `β = q/t` by `β⁻¹` and
maps physical nodes `(X, β Y)` to physical nodes. So the hook expansion of the active factor of
rank `b` gives the one of rank `a` (`ActiveExpansion.dual`). Together with the cases of rank zero
and one this proves the expansion whenever `min a b ≤ 1`
(`activeExpansion_of_min_le_one` in `Hook21Mixed`), in particular for at most four components.

**Proof.** Two identities for the subset sums `χ_d` are used.

* `sum_chi_eq_zero`: `∑_{d=0}^{p} (-1)^d (1 - β^d D) χ_d = 0`. The generating function of the
  `χ_d` is the ratio of the determinant of `X_i^j (1 - c β^j h_i)` to the Vandermonde determinant,
  where `h_i = ∏_k ω(X_i/Y_k)`. At `c = 1` and `c = β` the two determinants are the minors of one
  `p × (p+1)` matrix obtained by omitting its last or its first column. The coefficients of the
  polynomial `∏_k (1 - x/(β Y_k))` are a linear relation between the columns of that matrix, and
  its extreme coefficients give the ratio `D` of the minors.
* `chi_compl`: `χ_{p-e}(β; X, Y) = χ_p(β; X, Y) χ_e(β⁻¹; X, β Y)`, by passing to complements of
  subsets.

The symmetry corresponds to the transposition of all three diagrams. The proof here is
independent of that and was found by Claude on 23 December 2026. It is ours and unpublished.
-/

open MvPolynomial

noncomputable section

namespace SymFun.HookRibbon

section Field

variable {F : Type*} [Field F] {p : ℕ}

/-- The nodes are nonzero and pairwise distinct, and `X_i ≠ Y_j`, `X_i ≠ β Y_j` for all `i, j`.
This is what the two identities of the subset sums need. -/
structure DistinctNodes (β : F) (X Y : Fin p → F) : Prop where
  /-- The parameter `β` is nonzero. -/
  beta : β ≠ 0
  /-- The nodes `X` are nonzero. -/
  X_ne : ∀ i, X i ≠ 0
  /-- The nodes `Y` are nonzero. -/
  Y_ne : ∀ i, Y i ≠ 0
  /-- The nodes `X` are distinct. -/
  inj : Function.Injective X
  /-- No node `X` equals a node `Y`. -/
  X_ne_Y : ∀ i j, X i ≠ Y j
  /-- No node `X` equals `β` times a node `Y`. -/
  X_ne_bY : ∀ i j, X i ≠ β * Y j

/-- The product `h_i = ∏_k ω(X_i/Y_k)` attached to a chosen row. -/
def rowWeight (β : F) (X Y : Fin p → F) (i : Fin p) : F := ∏ k, omegaFac β (X i / Y k)

/-- The matrix with entries `X_i^j - c (β X_i)^j h_i`, whose determinant generates the `χ_d`. -/
def chiMatrix (β c : F) (X Y : Fin p → F) : Matrix (Fin p) (Fin p) F :=
  Matrix.of fun i j => X i ^ (j : ℕ) - c * rowWeight β X Y i * (β * X i) ^ (j : ℕ)

/-- **The determinant for the generating function of the subset sums.** Expand each row of
`chiMatrix` as a sum of two rows. The subset `I` of the rows with the second choice contributes
`(-c)^{|I|}` times the Vandermonde determinant with the variables in `I` multiplied by `β`. -/
theorem det_chiMatrix {β : F} {X Y : Fin p → F} (h : DistinctNodes β X Y) (c : F) :
    (chiMatrix β c X Y).det =
      (Matrix.vandermonde X).det * ∑ d ∈ Finset.range (p + 1), (-c) ^ d * chi p β X Y d := by
  classical
  have hV : (Matrix.vandermonde X).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr h.inj
  let A : Fin p → Fin p → F := fun i j => (-c * rowWeight β X Y i) * (β * X i) ^ (j : ℕ)
  let B : Fin p → Fin p → F := fun i j => X i ^ (j : ℕ)
  have hsplit : chiMatrix β c X Y = A + B := by
    ext i j
    simp only [chiMatrix, Matrix.of_apply, Pi.add_apply, A, B]
    ring
  have hexp : (chiMatrix β c X Y).det = ∑ I : Finset (Fin p),
      (-c) ^ I.card * (∏ i ∈ I, rowWeight β X Y i) *
        (Matrix.vandermonde fun i => if i ∈ I then β * X i else X i).det := by
    rw [hsplit]
    refine ((Matrix.detRowAlternating (n := Fin p) (R := F)).toMultilinearMap.map_add_univ
      A B).trans (Finset.sum_congr rfl fun I _ => ?_)
    have hm : I.piecewise A B = Matrix.of fun i j =>
          (if i ∈ I then -c * rowWeight β X Y i else 1) *
            Matrix.vandermonde (fun i => if i ∈ I then β * X i else X i) i j := by
      funext i j
      by_cases hi : i ∈ I <;> simp [hi, Matrix.vandermonde_apply, A, B]
    change Matrix.det (I.piecewise A B) = _
    rw [hm, Matrix.det_mul_column, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_mul_distrib, Finset.prod_const]
  rw [hexp, ← Finset.powerset_univ, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [chi, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hc := (Finset.mem_powersetCard.mp hI).2
  have hr := ColumnSplit.vandermonde_ratio β X h.inj I
  rw [div_eq_iff hV] at hr
  have hg : (∏ i ∈ I, ∏ j ∈ Iᶜ, (β * X i - X j) / (X i - X j)) =
      ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, gFac β (X i / X j) := by
    rw [Finset.compl_eq_univ_sdiff]
    refine Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun j hj => ?_
    have hij : X i ≠ X j := h.inj.ne fun he => (Finset.mem_sdiff.mp hj).2 (he ▸ hi)
    have h0 := h.X_ne j
    have h1 : X i - X j ≠ 0 := sub_ne_zero.mpr hij
    have h2 : 1 - X i / X j ≠ 0 := by
      rw [sub_ne_zero, ne_comm, Ne, div_eq_one_iff_eq h0]
      exact hij
    rw [gFac, div_eq_div_iff h1 h2]
    field_simp
    ring
  rw [hr, hg, hc]
  simp only [rowWeight]
  ring

/-- **A linear relation between columns and the two extreme minors.** If the columns of a
`p × (p+1)` matrix satisfy `∑_j f_j M_{·j} = 0` with `f_0 ≠ 0`, then `f_0` times the minor without
the last column is `(-1)^p f_p` times the minor without the first column. Add the first row
`f_p e_0 - f_0 e_p`, which is orthogonal to `f`, and expand the vanishing determinant. -/
theorem minors_of_relation (M : Matrix (Fin p) (Fin (p + 1)) F) (f : Fin (p + 1) → F)
    (hf : M.mulVec f = 0) (h0 : f 0 ≠ 0) :
    f 0 * (M.submatrix id Fin.castSucc).det =
      (-1) ^ p * f (Fin.last p) * (M.submatrix id Fin.succ).det := by
  let r : Fin (p + 1) → F := f (Fin.last p) • Pi.single 0 1 - f 0 • Pi.single (Fin.last p) 1
  let N : Matrix (Fin (p + 1)) (Fin (p + 1)) F := Matrix.of fun i => Fin.cases r (fun i => M i) i
  have hN0 : N 0 = r := rfl
  have hN : N.mulVec f = 0 := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · change N 0 ⬝ᵥ f = 0
      simp only [hN0, r, sub_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul]
      ring
    · exact congrFun hf i
  have hdet : N.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨f, fun he => h0 (by simp [he]), hN⟩
  rw [Matrix.det_succ_row_zero] at hdet
  have hterm : ∀ j : Fin (p + 1), (-1 : F) ^ (j : ℕ) * N 0 j *
      (N.submatrix Fin.succ j.succAbove).det =
        (if j = 0 then f (Fin.last p) * (M.submatrix id Fin.succ).det else 0) -
          (if j = Fin.last p then f 0 * (-1) ^ p * (M.submatrix id Fin.castSucc).det else 0) := by
    intro j
    have hs : (N.submatrix Fin.succ j.succAbove) = M.submatrix id j.succAbove := rfl
    have h1 : (if j = 0 then f (Fin.last p) * (M.submatrix id Fin.succ).det else 0) =
        (-1 : F) ^ (j : ℕ) * (f (Fin.last p) * (Pi.single 0 1 : Fin (p + 1) → F) j) *
          (M.submatrix id j.succAbove).det := by
      split_ifs with hj
      · subst hj
        simp [Fin.succAbove_zero]
      · simp [hj]
    have h2 : (if j = Fin.last p then f 0 * (-1) ^ p * (M.submatrix id Fin.castSucc).det else 0) =
        (-1 : F) ^ (j : ℕ) * (f 0 * (Pi.single (Fin.last p) 1 : Fin (p + 1) → F) j) *
          (M.submatrix id j.succAbove).det := by
      split_ifs with hj
      · subst hj
        rw [Fin.succAbove_last, Pi.single_eq_same, mul_one, Fin.val_last]
        ring
      · simp [hj]
    rw [hs, h1, h2, hN0]
    simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _),
    sub_eq_zero] at hdet
  have hsq : ((-1 : F) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; simp
  linear_combination (-(-1) ^ p) * hdet - f 0 * (M.submatrix id Fin.castSucc).det * hsq

/-- The two determinants at `c = 1` and `c = β` differ by the node product `D`. -/
theorem det_chiMatrix_one {β : F} {X Y : Fin p → F} (h : DistinctNodes β X Y) :
    (chiMatrix β 1 X Y).det = nodeProd p β X Y * (chiMatrix β β X Y).det := by
  open Polynomial in
  let P : F[X] := ∏ k : Fin p, (Polynomial.C 1 + Polynomial.C (-(β * Y k)⁻¹) * Polynomial.X)
  let M : Matrix (Fin p) (Fin (p + 1)) F := Matrix.of fun i j =>
    X i ^ (j : ℕ) - rowWeight β X Y i * (β * X i) ^ (j : ℕ)
  have hlin : ∀ k : Fin p, (Polynomial.C 1 + Polynomial.C (-(β * Y k)⁻¹) * Polynomial.X :
      Polynomial F).natDegree ≤ 1 := fun k => by
    rw [add_comm]; exact Polynomial.natDegree_linear_le
  have hdeg : P.natDegree < p + 1 := by
    refine Nat.lt_succ_of_le ((Polynomial.natDegree_prod_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun k _ => hlin k).trans ?_
    simp
  have hev : ∀ x, P.eval x = ∏ k : Fin p, (1 - x / (β * Y k)) := by
    intro x
    simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X]
    exact Finset.prod_congr rfl fun k _ => by rw [div_eq_mul_inv]; ring
  have hM : M.mulVec (fun j => P.coeff j) = 0 := by
    funext i
    have he : ∀ x, ∑ j : Fin (p + 1), x ^ (j : ℕ) * P.coeff j = P.eval x := by
      intro x
      rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum, he, Pi.zero_apply, hev]
    rw [rowWeight, ← Finset.prod_mul_distrib, sub_eq_zero]
    refine Finset.prod_congr rfl fun k _ => ?_
    have h0 := h.Y_ne k
    have hb := h.beta
    have h1 : 1 - X i / Y k ≠ 0 := by
      rw [sub_ne_zero, ne_comm, Ne, div_eq_one_iff_eq h0]
      exact h.X_ne_Y i k
    rw [omegaFac, mul_div_mul_left _ _ hb, div_mul_cancel₀ _ h1, div_div, mul_comm (Y k)]
  have hc0 : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hev]
    simp
  have hcp : P.coeff p = ∏ k : Fin p, (-(β * Y k)⁻¹) := by
    have := Polynomial.coeff_prod_of_natDegree_le (Finset.univ : Finset (Fin p))
      (fun k => (Polynomial.C 1 + Polynomial.C (-(β * Y k)⁻¹) * Polynomial.X : Polynomial F)) 1
      (fun k _ => hlin k)
    simpa [P, Polynomial.coeff_C, Polynomial.coeff_one] using this
  have hminor := minors_of_relation M (fun j => P.coeff j) hM (by simp [hc0])
  simp only [Fin.val_zero, hc0, one_mul, Fin.val_last, hcp] at hminor
  have h1 : M.submatrix id Fin.castSucc = chiMatrix β 1 X Y := by
    ext i j
    simp [M, chiMatrix]
  have h2 : M.submatrix id Fin.succ = Matrix.of fun i j => X i * chiMatrix β β X Y i j := by
    ext i j
    simp only [M, chiMatrix, Matrix.submatrix_apply, Matrix.of_apply, id, Fin.val_succ]
    ring
  rw [h1, h2, Matrix.det_mul_column] at hminor
  rw [hminor, nodeProd]
  have hs : ∏ k : Fin p, (-(β * Y k)⁻¹) = (-1) ^ p * ∏ k : Fin p, (β * Y k)⁻¹ := by
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have hsq : ((-1 : F) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; simp
  simp only [hs, div_eq_mul_inv, Finset.prod_mul_distrib]
  linear_combination ((∏ k : Fin p, (β * Y k)⁻¹) * (∏ i, X i) * (chiMatrix β β X Y).det) * hsq

/-- **The vanishing of the full alternating sum.**
`∑_{d=0}^{p} (-1)^d (1 - β^d D) χ_d = 0`. -/
theorem sum_chi_eq_zero {β : F} {X Y : Fin p → F} (h : DistinctNodes β X Y) :
    ∑ d ∈ Finset.range (p + 1),
      (-1) ^ d * (1 - β ^ d * nodeProd p β X Y) * chi p β X Y d = 0 := by
  have hV : (Matrix.vandermonde X).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr h.inj
  have h1 := det_chiMatrix_one h
  rw [det_chiMatrix h, det_chiMatrix h, mul_left_comm] at h1
  have h2 := mul_left_cancel₀ hV h1
  rw [← sub_eq_zero, Finset.mul_sum, ← Finset.sum_sub_distrib] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [neg_pow β d]
  ring

/-! ### Complements of subsets -/

/-- At `Y` multiplied by `β` and `β` inverted, the row weight is inverted. -/
theorem rowWeight_dual {β : F} {X Y : Fin p → F} (h : DistinctNodes β X Y) (i : Fin p) :
    rowWeight β X Y i * rowWeight β⁻¹ X (fun j => β * Y j) i = 1 := by
  rw [rowWeight, rowWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun k _ => ?_
  have hb := h.beta
  have hy := h.Y_ne k
  have h1 : Y k - X i ≠ 0 := sub_ne_zero.mpr (h.X_ne_Y i k).symm
  have h2 : β * Y k - X i ≠ 0 := sub_ne_zero.mpr (h.X_ne_bY i k).symm
  have e1 : omegaFac β (X i / Y k) = (β * Y k - X i) / (β * (Y k - X i)) := by
    rw [omegaFac, one_sub_div hy, div_div, one_sub_div (mul_ne_zero hy hb), div_div_div_eq,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hy hb) h1) (mul_ne_zero hb h1)]
    ring
  have e2 : omegaFac β⁻¹ (X i / (β * Y k)) = (β * (Y k - X i)) / (β * Y k - X i) := by
    rw [omegaFac, one_sub_div (mul_ne_zero hb hy), div_inv_eq_mul,
      show X i / (β * Y k) * β = X i / Y k by field_simp, one_sub_div hy, div_div_div_eq,
      div_eq_div_iff (mul_ne_zero hy h2) h2]
    ring
  rw [e1, e2, div_mul_div_cancel₀ (mul_ne_zero hb h1), div_self h2]

/-- Inverting both arguments of `g` divides it by `β`. -/
theorem gFac_inv {β x y : F} (hb : β ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    gFac β⁻¹ (y / x) = β⁻¹ * gFac β (x / y) := by
  have h1 : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have h2 : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  rw [gFac, gFac, one_sub_div hx, one_sub_div hy, div_div_eq_mul_div, div_div_eq_mul_div,
    ← mul_div_assoc β⁻¹ _ (y - x), div_eq_div_iff h1 h2]
  field_simp
  ring

/-- `binom (m+e) 2 = binom m 2 + binom e 2 + m e`. -/
theorem add_choose_two (m e : ℕ) : (m + e).choose 2 = m.choose 2 + e.choose 2 + m * e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [← add_assoc, Nat.choose_succ_succ' (m + e) 1, Nat.choose_succ_succ' e 1, ih,
      Nat.choose_one_right, Nat.choose_one_right]
    ring

/-- The subset sum of full size has one term. -/
theorem chi_self (β : F) (X Y : Fin p → F) :
    chi p β X Y p = β ^ p.choose 2 * ∏ i, rowWeight β X Y i := by
  have hp : (Finset.univ : Finset (Fin p)).powersetCard p = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin p))
  rw [chi, hp, Finset.sum_singleton, sdiff_self]
  simp [rowWeight]

/-- **Passing to complements.** For `m + e = p`,
`χ_m(β; X, Y) = χ_p(β; X, Y) χ_e(β⁻¹; X, β Y)`. -/
theorem chi_compl {β : F} {X Y : Fin p → F} (h : DistinctNodes β X Y) {m e : ℕ} (hme : m + e = p) :
    chi p β X Y m = chi p β X Y p * chi p β⁻¹ X (fun j => β * Y j) e := by
  classical
  have hb := h.beta
  rw [chi_self, chi, chi, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_nbij' (·ᶜ) (·ᶜ) ?_ ?_ (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) ?_
  · intro I hI
    rw [Finset.mem_powersetCard_univ] at hI ⊢
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  · intro I hI
    rw [Finset.mem_powersetCard_univ] at hI ⊢
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  · intro I hI
    rw [Finset.mem_powersetCard_univ] at hI
    have hIc : Iᶜ.card = e := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    have hw : (∏ i ∈ Iᶜ, rowWeight β X Y i) *
        ∏ i ∈ Iᶜ, rowWeight β⁻¹ X (fun j => β * Y j) i = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => rowWeight_dual h i
    have hg : (∏ j ∈ Iᶜ, ∏ i ∈ Finset.univ \ Iᶜ, gFac β⁻¹ (X j / X i)) =
        β⁻¹ ^ (m * e) * ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, gFac β (X i / X j) := by
      rw [← Finset.compl_eq_univ_sdiff, compl_compl, ← Finset.compl_eq_univ_sdiff,
        Finset.prod_comm]
      have hc : β⁻¹ ^ (m * e) = ∏ i ∈ I, ∏ j ∈ Iᶜ, β⁻¹ := by
        rw [Finset.prod_const, Finset.prod_const, hI, hIc, ← pow_mul, mul_comm m e]
      rw [hc, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      exact gFac_inv hb (h.X_ne i) (h.X_ne j)
        (h.inj.ne fun he => Finset.mem_compl.mp hj (he ▸ hi))
    have hsplit := Finset.prod_mul_prod_compl I (rowWeight β X Y)
    have hpow : β ^ p.choose 2 * β⁻¹ ^ e.choose 2 * β⁻¹ ^ (m * e) = β ^ m.choose 2 := by
      rw [← hme, add_choose_two, pow_add, pow_add, inv_pow, inv_pow]
      field_simp
    have r1 : ∀ i, ∏ j, omegaFac β (X i / Y j) = rowWeight β X Y i := fun _ => rfl
    have r2 : ∀ i, ∏ j, omegaFac β⁻¹ (X i / (β * Y j)) =
        rowWeight β⁻¹ X (fun j => β * Y j) i := fun _ => rfl
    simp only [r1, r2]
    rw [hg, ← hsplit, ← hpow]
    linear_combination (-(β ^ p.choose 2 * β⁻¹ ^ e.choose 2 * β⁻¹ ^ (m * e) *
      (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, gFac β (X i / X j)) * ∏ i ∈ I, rowWeight β X Y i)) * hw

/-- The number of pairs of indices with `j < i`. -/
theorem card_gt_pairs (p : ℕ) :
    ((Finset.univ : Finset (Fin p × Fin p)).filter fun c => ¬ c.1 ≤ c.2).card = p.choose 2 := by
  have h := Fintype.card_product_filter_lt (α := Fin p)
  rw [Fintype.card_fin] at h
  rw [← h]
  refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro c hc
    simpa using hc
  · intro c hc
    simpa using hc

/-- The unit factor absorbs the subset sum of full size: `U(X, Y) χ_p(β; X, Y) = U(X, β Y)`. -/
theorem unitFactor_mul_chi_self {β : F} {X Y : Fin p → F} (h : DistinctNodes β X Y) :
    unitFactor p X Y * chi p β X Y p = unitFactor p X fun j => β * Y j := by
  have hb := h.beta
  have hprod : ∏ i, rowWeight β X Y i =
      ∏ c : Fin p × Fin p, omegaFac β (X c.1 / Y c.2) := by
    simp only [rowWeight]
    rw [Fintype.prod_prod_type]
  have hpow : β ^ p.choose 2 = ∏ c : Fin p × Fin p, if c.1 ≤ c.2 then 1 else β := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, card_gt_pairs]
  rw [chi_self, hprod, hpow, unitFactor, unitFactor, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  have hx := h.X_ne c.1
  have hy := h.Y_ne c.2
  have h1 : Y c.2 - X c.1 ≠ 0 := sub_ne_zero.mpr (h.X_ne_Y c.1 c.2).symm
  have h2 : X c.1 - Y c.2 ≠ 0 := sub_ne_zero.mpr (h.X_ne_Y c.1 c.2)
  have e1 : omegaFac β (X c.1 / Y c.2) = (β * Y c.2 - X c.1) / (β * (Y c.2 - X c.1)) := by
    rw [omegaFac, one_sub_div hy, div_div, one_sub_div (mul_ne_zero hy hb), div_div_div_eq,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hy hb) h1) (mul_ne_zero hb h1)]
    ring
  rw [e1]
  split_ifs
  · rw [one_sub_div hy, one_sub_div (mul_ne_zero hb hy), one_mul, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hy (mul_ne_zero hb h1)) (mul_ne_zero hb hy)]
    ring
  · rw [one_sub_div hx, one_sub_div hx, mul_div_assoc', div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hx (mul_ne_zero hb h1)) hx]
    ring

/-- The node product at the exchanged data is `β^p D`. -/
theorem nodeProd_dual {β : F} {X Y : Fin p → F} (h : DistinctNodes β X Y) :
    nodeProd p β⁻¹ X (fun j => β * Y j) = β ^ p * nodeProd p β X Y := by
  have hc : β ^ p = ∏ _j : Fin p, β := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [nodeProd, nodeProd, hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hb := h.beta
  have hy := h.Y_ne j
  field_simp

/-- **The active factor is symmetric in its two ranks.** For `a + b + 1 = p` and distinct nodes,
`activeFactor p a β X Y = activeFactor p b β⁻¹ X (β Y)`. The sum over `d ≤ a` is minus the sum
over `d > a` by `sum_chi_eq_zero`, and `d = p - e` with `e ≤ b` in `chi_compl`. -/
theorem activeFactor_dual {β : F} {X Y : Fin p → F} (h : DistinctNodes β X Y) {a b : ℕ}
    (hab : a + b + 1 = p) :
    activeFactor p a β X Y = activeFactor p b β⁻¹ X fun j => β * Y j := by
  have hb := h.beta
  let T : ℕ → F := fun d => (-1) ^ d * (1 - β ^ d * nodeProd p β X Y) * chi p β X Y d
  have h0 : ∑ d ∈ Finset.range (a + 1), T d + ∑ e ∈ Finset.range (b + 1), T (p - e) = 0 := by
    have hz : ∑ d ∈ Finset.range (p + 1), T d = 0 := sum_chi_eq_zero h
    rw [show p + 1 = (a + 1) + (b + 1) by omega, Finset.sum_range_add] at hz
    rw [← hz, ← Finset.sum_range_reflect (fun x => T (a + 1 + x))]
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    have := Finset.mem_range.mp he
    congr 1
    omega
  have hL : ∑ d ∈ Finset.range (a + 1),
      (-1) ^ (a - d) * (1 - β ^ d * nodeProd p β X Y) * chi p β X Y d =
        (-1) ^ a * ∑ d ∈ Finset.range (a + 1), T d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))
    have hsq : ((-1 : F) ^ d) * (-1) ^ d = 1 := by rw [← mul_pow]; simp
    simp only [T, Nat.add_sub_cancel_left]
    rw [pow_add]
    linear_combination (-((-1) ^ c * (1 - β ^ d * nodeProd p β X Y) * chi p β X Y d)) * hsq
  have hR : ∀ e ∈ Finset.range (b + 1), T (p - e) = -(-1) ^ a * (chi p β X Y p *
      ((-1) ^ (b - e) * (1 - β⁻¹ ^ e * nodeProd p β⁻¹ X (fun j => β * Y j)) *
        chi p β⁻¹ X (fun j => β * Y j) e)) := by
    intro e he
    have heb := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
    have hc := chi_compl h (m := p - e) (e := e) (by omega)
    have hs : (-1 : F) ^ (p - e) = -(-1) ^ a * (-1) ^ (b - e) := by
      rw [show p - e = a + (b - e) + 1 by omega, pow_succ, pow_add]
      ring
    have hd : β⁻¹ ^ e * (β ^ p * nodeProd p β X Y) = β ^ (p - e) * nodeProd p β X Y := by
      rw [← mul_assoc]
      congr 1
      rw [inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hb), ← pow_add]
      congr 1
      omega
    simp only [T]
    rw [hc, hs, nodeProd_dual h, hd]
    ring
  rw [activeFactor, activeFactor, hL, eq_neg_of_add_eq_zero_left h0, Finset.sum_congr rfl hR,
    ← Finset.mul_sum, ← Finset.mul_sum, ← unitFactor_mul_chi_self h]
  have hsq : ((-1 : F) ^ a) * (-1) ^ a = 1 := by rw [← mul_pow]; simp
  linear_combination (unitFactor p X Y * chi p β X Y p * ∑ e ∈ Finset.range (b + 1),
    (-1) ^ (b - e) * (1 - β⁻¹ ^ e * nodeProd p β⁻¹ X (fun j => β * Y j)) *
      chi p β⁻¹ X (fun j => β * Y j) e) * hsq

end Field

/-! ### Exchanging `q` and `t` -/

/-- The automorphism of `ℚ(q,t)` that exchanges `q` and `t`. -/
def swapQT : QQt ≃+* QQt :=
  IsFractionRing.ringEquivOfRingEquiv
    (MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).toRingEquiv

@[simp]
theorem swapQT_macQ : swapQT macQ = macT := by
  rw [swapQT, macQ, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp [macT]

@[simp]
theorem swapQT_macT : swapQT macT = macQ := by
  rw [swapQT, macT, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp [macQ]

/-- Exchanging `q` and `t` maps monomials to monomials. -/
theorem IsMono.swapQT {x : QQt} (hx : IsMono x) : IsMono (swapQT x) := by
  obtain ⟨u, v, rfl⟩ := hx
  exact ⟨v, u, by simp [mul_comm]⟩

/-- Exchanging `q` and `t` maps a mixed difference expansion of order `d` to one of order `d`.
The polynomial at the power `p` of `q - 1` goes to the power `d - p`. -/
theorem _root_.SymFun.HasMixedDifferenceExpansion.swapQT {d : ℕ} {x : QQt}
    (hx : HasMixedDifferenceExpansion ℕ d x) : HasMixedDifferenceExpansion ℕ d (swapQT x) := by
  obtain ⟨H, rfl⟩ := hx
  refine ⟨fun p => rename (Equiv.swap (0 : Fin 2) 1) (H (d - p)), ?_⟩
  have he : ∀ P : MvPolynomial (Fin 2) ℕ, SymFun.HookRibbon.swapQT (aeval ![macQ, macT] P) =
      aeval ![macQ, macT] (rename (Equiv.swap (0 : Fin 2) 1) P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add P Q hP hQ => simp only [map_add, hP, hQ]
    | mul_X P i hP =>
      simp only [map_mul, hP, aeval_X, rename_X]
      fin_cases i <;> simp
  rw [map_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpd := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  rw [show d + 1 - 1 - p = d - p by omega, Nat.sub_sub_self hpd]
  simp only [map_mul, map_pow, map_sub, swapQT_macQ, swapQT_macT, map_one, he]
  ring

/-- Exchanging `q` and `t` maps a hook expansion of order `d` to one of order `d`. -/
theorem _root_.SymFun.HasHookExpansion.swapQT {d : ℕ} {x : QQt} (hx : HasHookExpansion d x) :
    HasHookExpansion d (swapQT x) := by
  have h := HasMixedDifferenceExpansion.swapQT hx
  rwa [map_mul, map_pow, map_neg, map_one] at h

/-- The active factor commutes with homomorphisms of fields. -/
theorem map_activeFactor {F K : Type*} [Field F] [Field K] (φ : F →+* K) (p a : ℕ) (β : F)
    (X Y : Fin p → F) :
    φ (activeFactor p a β X Y) = activeFactor p a (φ β) (fun i => φ (X i)) fun i => φ (Y i) := by
  simp only [activeFactor, unitFactor, chi, nodeProd, gFac, omegaFac, map_mul, map_prod, map_sum,
    map_sub, map_div₀, map_one, map_pow, map_neg, apply_ite φ]

/-! ### Physical nodes -/

/-- A monomial times `q` is not one. -/
theorem IsMono.q_mul_ne_one {x : QQt} (hx : IsMono x) : macQ * x ≠ 1 := by
  obtain ⟨u, v, rfl⟩ := hx
  intro h
  refine one_sub_macQ_pow_mul_macT_pow_ne_zero (i := u + 1) (j := v) (Or.inl u.succ_ne_zero) ?_
  rw [pow_succ', mul_assoc, h, sub_self]

/-- A monomial times `t` is not one. -/
theorem IsMono.t_mul_ne_one {x : QQt} (hx : IsMono x) : macT * x ≠ 1 := by
  obtain ⟨u, v, rfl⟩ := hx
  intro h
  refine one_sub_macQ_pow_mul_macT_pow_ne_zero (i := u) (j := v + 1) (Or.inr v.succ_ne_zero) ?_
  rw [pow_succ', mul_left_comm, h, sub_self]

/-- Physical nodes are distinct in the sense needed for the symmetry. -/
theorem PhysicalNodes.distinct {p : ℕ} {X Y : Fin p → QQt} (h : PhysicalNodes p X Y) :
    DistinctNodes (macQ / macT) X Y := by
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  have hXX {i j : Fin p} (hij : i < j) : X i ≠ X j := by
    intro he
    have hy := h.Y_ne_zero i
    have hx := h.X_ne_zero j
    refine ((h.1 i).mul (IsMono.t.mul (h.isMono_Y_div_tX hij))).q_mul_ne_one ?_
    rw [he]
    field_simp
  refine ⟨div_ne_zero hq ht, h.X_ne_zero, h.Y_ne_zero, ?_, ?_, ?_⟩
  · intro i j he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd he (hXX hij)
    · exact hij
    · exact absurd he.symm (hXX hij)
  · intro i j he
    have hy := h.Y_ne_zero j
    rcases le_or_gt i j with hij | hij
    · refine (h.isMono_X_div_qY hij).q_mul_ne_one ?_
      rw [he]
      field_simp
    · refine (h.isMono_Y_div_tX hij).t_mul_ne_one ?_
      rw [he]
      field_simp
  · intro i j he
    have hy := h.Y_ne_zero j
    rcases le_or_gt i j with hij | hij
    · refine (h.isMono_X_div_qY hij).t_mul_ne_one ?_
      rw [he]
      field_simp
    · refine (h.isMono_Y_div_tX hij).q_mul_ne_one ?_
      rw [he]
      field_simp

/-- If `(X, Y)` are physical nodes, then `(X, β Y)` with `q` and `t` exchanged are physical
nodes. -/
theorem PhysicalNodes.dual {p : ℕ} {X Y : Fin p → QQt} (h : PhysicalNodes p X Y) :
    PhysicalNodes p (fun i => swapQT (X i)) fun i => swapQT (macQ / macT * Y i) := by
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  constructor
  · intro b
    have hy := h.Y_ne_zero b
    have h1 := (h.1 b).swapQT
    rwa [show X b / (macQ * Y b) = X b / (macT * (macQ / macT * Y b)) by field_simp, map_div₀,
      map_mul swapQT macT, swapQT_macT] at h1
  · intro b c hbc
    have hx := h.X_ne_zero c
    have h1 := (h.2 b c hbc).swapQT
    rwa [show Y b / (macT * X c) = macQ / macT * Y b / (macQ * X c) by field_simp, map_div₀,
      map_mul swapQT macQ, swapQT_macQ] at h1

/-- **The expansion of the active factor for the exchanged rank.** For `a + b + 1 = p`, the hook
expansion of the active factor of rank `b` implies the one of rank `a`. -/
theorem ActiveExpansion.dual {p a b : ℕ} (hab : a + b + 1 = p) (h : ActiveExpansion p b) :
    ActiveExpansion p a := by
  intro X Y hXY
  have h1 := (h _ _ hXY.dual).swapQT
  have hs : ∀ x, swapQT (swapQT x) = x := by
    intro x
    have hc : (swapQT : QQt →+* QQt).comp swapQT = RingHom.id QQt := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) ℚ)) ?_
      refine MvPolynomial.ringHom_ext (fun r => by simp [swapQT]) fun i => ?_
      fin_cases i
      · exact (congrArg swapQT swapQT_macQ).trans swapQT_macT
      · exact (congrArg swapQT swapQT_macT).trans swapQT_macQ
    exact RingHom.congr_fun hc x
  have h2 := map_activeFactor (swapQT : QQt →+* QQt) p b (macQ / macT)
    (fun i => swapQT (X i)) fun i => swapQT (macQ / macT * Y i)
  simp only [RingEquiv.coe_toRingHom, hs, map_div₀, swapQT_macQ, swapQT_macT] at h2
  rw [h2] at h1
  rw [activeFactor_dual hXY.distinct hab, inv_div]
  exact h1

/-- **The case `b = 0`**, that is `a = p - 1`. -/
theorem activeExpansion_last (a : ℕ) : ActiveExpansion (a + 1) a :=
  (activeExpansion_zero (a + 1)).dual (by omega)

end SymFun.HookRibbon
