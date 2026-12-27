import StanleyConj.HookRibbonNodalSpecialize

/-!
# Characteristic coefficients of the two matrices of a hook

Codex, *The union germ and both limit dimensions for an arbitrary hook*,
`bdd_hook_germ.md` at `52e4bc7`, §3, proof of (9). We prove recovery on the
multiplication matrices without inverting the pivots. Conversely, on the
open matrix locus (1) the recovered lists reproduce (7). The reciprocity
calculation before cancellation works over any commutative ring.
-/

noncomputable section

namespace SymFun.HookRibbon.Nodal

open Polynomial

variable {R ι κ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {a b : ℕ}

/-- The coefficients in degrees `b+1,…,b+a` of the characteristic
polynomial, in increasing order. The leading coefficient is omitted. -/
def topCoeffs (a b : ℕ) (A : Matrix ι ι R) : Fin a → R :=
  fun i => A.charpoly.coeff (b + i.val + 1)

/-- Recover both lower coefficient lists, keeping the two pivots. -/
def recover (a b : ℕ) (A B : Matrix ι ι R) (U V : R) : Data R a b :=
  ⟨topCoeffs a b A, topCoeffs b a B, U, V⟩

/-- The reversed part of (7) cannot contribute to the high coefficients. -/
theorem chi_high (P : Fin a → R) (Q : Fin b → R) (U z : R) (i : Fin a) :
    (chi P Q U z).coeff (b + i.val + 1) = P i := by
  have h : b + i.val ≠ a+b := by omega
  have hl (j : Fin b) : b + i.val + 1 ≠ b - j.val := by omega
  have he (j : Fin a) : i.val = j.val ↔ i = j := Fin.ext_iff.symm
  simp [chi, finsetSum_coeff, coeff_X_pow, coeff_one, h, hl, he]

/-- Each positive low degree of (7) has a single reversed coefficient. -/
theorem chi_low (P : Fin a → R) (Q : Fin b → R) (U z : R) (j : Fin b) :
    (chi P Q U z).coeff (b - j.val) = U * Q j * z^j.val := by
  have h : b - j.val ≠ a+b+1 := by omega
  have h0 : b - j.val ≠ 0 := by omega
  have hh (i : Fin a) : b - j.val ≠ b + i.val + 1 := by omega
  have he (i : Fin b) : b - j.val = b - i.val ↔ j = i := by
    rw [Fin.ext_iff]
    omega
  simp [chi, finsetSum_coeff, coeff_X_pow, coeff_one, h, h0, hh, he]

/-- Recovery on the two nodal multiplication matrices is exact over the
whole parameter ring, including the fibre where both pivots vanish. -/
theorem Data.recover_matrices (D : Data R a b) :
    recover a b D.matX D.matY D.U D.V = D := by
  have hx : topCoeffs a b D.matX = D.P := by
    funext i
    rw [topCoeffs, D.charpoly_matX, chi_high]
  have hy : topCoeffs b a D.matY = D.Q := by
    funext j
    rw [topCoeffs, D.charpoly_matY, chi_high]
  rw [recover, hx, hy]

/-- Characteristic polynomials agree for intertwined matrices in bases
with different index types. -/
theorem charpoly_intertwine (A : Matrix ι ι R) (M : Matrix κ κ R)
    (T : Matrix ι κ R) (S : Matrix κ ι R) (hc : Fintype.card ι = Fintype.card κ)
    (hTS : T * S = 1) (hST : S * T = 1) (h : A * T = T * M) :
    A.charpoly = M.charpoly := by
  have he := Matrix.charpoly_mul_comm_of_le (A * T) S hc.ge
  rw [Matrix.mul_assoc, hTS, Matrix.mul_one, h, ← Matrix.mul_assoc, hST,
    Matrix.one_mul, hc, Nat.sub_self, pow_zero, one_mul] at he
  exact he

/-- The reciprocal identity from §3 cleared of denominators. Only
`AB=zI` is used. No invertibility or reducedness is required. -/
theorem charpoly_reciprocal (A B : Matrix ι ι R) (z : R)
    (h : A * B = z • (1 : Matrix ι ι R)) :
    A.charpoly.comp (C z * X) = C ((-1)^Fintype.card ι * A.det) * B.charpoly.reverse := by
  let f := compRingHom (C z * X)
  have hAB : A.map C * B.map C = C z • (1 : Matrix ι ι R[X]) := by
    rw [← Matrix.map_mul, h]
    ext i j
    simp [Matrix.one_apply, apply_ite]
  have he : f.mapMatrix A.charmatrix =
      -A.map C * (1 - (X : R[X]) • B.map C) := by
    rw [Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hAB,
      neg_sub, smul_smul, mul_comm (X : R[X])]
    ext i j : 1
    change (A.charmatrix i j).comp (C z * X) = _
    by_cases he : i = j <;>
      simp [he]
  change f A.charmatrix.det = _
  rw [RingHom.map_det, he, Matrix.det_mul, Matrix.det_neg, Matrix.reverse_charpoly,
    map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  rfl

/-- Scaling the variable multiplies the coefficient in degree `k` by `z^k`. -/
theorem coeff_comp_scale (p : R[X]) (z : R) (k : ℕ) :
    (p.comp (C z * X)).coeff k = p.coeff k * z^k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
      mul_pow, ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow]
    split <;> simp_all

/-- In complementary degrees the two characteristic coefficients agree
after multiplication by the indicated powers and determinant. -/
theorem coeff_reciprocal [Nontrivial R] (A B : Matrix ι ι R) (z : R)
    (h : A * B = z • (1 : Matrix ι ι R)) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    A.charpoly.coeff k * z^k =
      (-1)^Fintype.card ι * A.det * B.charpoly.coeff (Fintype.card ι - k) := by
  rw [← coeff_comp_scale, charpoly_reciprocal A B z h, coeff_C_mul, coeff_reverse,
    Matrix.charpoly_natDegree_eq_dim, revAt_le hk]

/-- The open equations (1) force (7) with the high coefficients of
`A` and `B`. This works for every pair of matrices over a domain, without
any eigenvalue or cyclicity assumption. -/
theorem charpoly_recovered [IsDomain R] (A B : Matrix ι ι R) (U z : R)
    (hc : Fintype.card ι = a+b+1) (hz : z ≠ 0)
    (h : A * B = z • (1 : Matrix ι ι R))
    (hd : A.det = (-1)^(a+b+1) * U * z^b) :
    A.charpoly = chi (topCoeffs a b A) (topCoeffs b a B) U z := by
  have hm := chi_monic (topCoeffs a b A) (topCoeffs b a B) U z
  have hA : IsMonicOfDegree A.charpoly (a+b+1) :=
    ⟨A.charpoly_natDegree_eq_dim.trans hc, A.charpoly_monic⟩
  ext k
  rcases lt_trichotomy k (a+b+1) with hk|rfl|hk
  · by_cases h0 : k = 0
    · rw [h0, Data.chi_coeff_zero]
      have he := A.det_eq_sign_charpoly_coeff
      rw [hc, hd, mul_assoc] at he
      exact (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) he).symm
    rcases le_or_gt k b with hb|hb
    · let j : Fin b := ⟨b-k, by omega⟩
      have hj : b - j.val = k := Nat.sub_sub_self hb
      have he := coeff_reciprocal A B z h k (by omega)
      rw [hc, hd, ← mul_assoc, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul,
        one_pow, one_mul, show a+b+1-k = a+j.val+1 by dsimp [j]; omega] at he
      have hl := chi_low (topCoeffs a b A) (topCoeffs b a B) U z j
      rw [hj] at hl
      rw [hl]
      apply mul_right_cancel₀ (pow_ne_zero k hz)
      rw [he, mul_assoc (U * _) (z^j.val), ← pow_add, show j.val + k = b by omega]
      unfold topCoeffs
      ring
    · let i : Fin a := ⟨k-b-1, by omega⟩
      have hi : b + i.val + 1 = k := by dsimp [i]; omega
      have he := chi_high (topCoeffs a b A) (topCoeffs b a B) U z i
      rw [hi] at he
      rw [he, topCoeffs, hi]
  · exact ((isMonicOfDegree_iff _ _).mp hA).2.trans ((isMonicOfDegree_iff _ _).mp hm).2.symm
  · rw [coeff_eq_zero_of_natDegree_lt (hA.natDegree_eq.trans_lt hk),
      coeff_eq_zero_of_natDegree_lt (hm.natDegree_eq.trans_lt hk)]

/-- The open matrix equations also determine the signed determinant
with the axes exchanged. -/
theorem det_other [IsDomain R] (A B : Matrix ι ι R) (U V : R)
    (hc : Fintype.card ι = a+b+1) (hz : U * V ≠ 0)
    (h : A * B = (U * V) • (1 : Matrix ι ι R))
    (hd : A.det = (-1)^(a+b+1) * U * (U * V)^b) :
    B.det = (-1)^(b+a+1) * V * (U * V)^a := by
  have hne : A.det ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (left_ne_zero_of_mul hz)) (pow_ne_zero _ hz)
  apply mul_left_cancel₀ hne
  rw [← Matrix.det_mul, h, Matrix.det_smul, hc, Matrix.det_one, mul_one, hd, Nat.add_comm b a]
  calc
    _ = ((-1 : R) * -1)^(a+b+1) * (U*V) * (U*V)^(a+b) := by
      rw [neg_mul_neg, one_mul, one_pow, one_mul, pow_succ']
    _ = _ := by rw [mul_pow (-1 : R), pow_add (U*V)]; ring

/-- The data recovered from a matrix point, defined also on the boundary. -/
def recoverPoint (a b : ℕ) (x : YCoord (a+b+1) → ℂ) : Data ℂ a b :=
  recover a b (ymatA x) (ymatB x) (x .U) (x .V)

/-- Both characteristic polynomials of the recovered multiplication
matrices agree with the input on the entire open set (1). -/
theorem recoverPoint_charpoly {x : YCoord (a+b+1) → ℂ} (hx : x ∈ Yopen a b) :
    (ymatA x).charpoly = (recoverPoint a b x).matX.charpoly ∧
    (ymatB x).charpoly = (recoverPoint a b x).matY.charpoly := by
  obtain ⟨hz, hab, hba, hd⟩ := hx
  rw [Data.charpoly_matX, Data.charpoly_matY]
  have hc := Fintype.card_fin (a+b+1)
  exact ⟨charpoly_recovered _ _ _ _ hc hz hab hd,
    charpoly_recovered _ _ _ _ (hc.trans (by omega)) hz hba
      (det_other _ _ _ _ hc hz hab hd)⟩

end SymFun.HookRibbon.Nodal
