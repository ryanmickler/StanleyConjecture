import StanleyConj.UnionChartBasis
import StanleyConj.UnionCycleStrata
import StanleyConj.SmoothHornTranslation

/-!
# Moving a punctual union point to the chart origin

For the single-support case of §3, Lemma 5 of
`notes/smoothness_horn_resolvent.md` (11 December 2026), translation of the
ordinate preserves every monomial chart. The matrix changing the
monomial basis depends only on the diagram and the displacement.
Thus the induced chart map is affine and simultaneous conjugation
preserves the trace pairing on tangent vectors.
-/

noncomputable section
namespace UnionCorr.StanleySmooth.Horn

open MvPolynomial Matrix WGA Isospectral

namespace Move

open ChartBasis
variable {ρ : YoungDiagram} {P : Fin 2 → ℂ}

/-- Plane translation sends a coordinate to that coordinate plus its
displacement. The ideal then moves by the negative of the displacement. -/
theorem coord (P : Fin 2 → ℂ) (i : Fin 2) :
    planeTranslation P (X i) = X i + C (P i) := by
  exact aeval_X (fun j => X j + C (P j)) i

/-- The inverse translation uses the opposite displacement. -/
theorem inv (P : Fin 2 → ℂ) (f : Plane) :
    planeTranslation P (planeTranslation (-P) f) = f :=
  (planeTranslation P).apply_symm_apply f

/-- The binomial expansion of a standard monomial under ordinate
translation involves only earlier rows of its own column. -/
theorem expansion (hP : P 0 = 0) (i j : ℕ) :
    planeTranslation P (cellMono (i,j)) =
      ∑ k ∈ Finset.range (i+1), (P 1 ^ (i-k) * (i.choose k : ℂ)) •
        (cellMono (k,j) : Plane) := by
  simp only [cellMono, map_mul, map_pow, coord, hP, map_zero, add_zero, add_pow,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← C_mul', map_mul, map_pow, map_natCast]
  ring

/-- The coefficient map in the standard monomials of the monomial
quotient, including the zero map for the empty diagram. -/
def coeffs (ρ : YoungDiagram) : Plane →ₗ[ℂ] Cell ρ → ℂ := by
  classical
  exact if h : (0,0) ∈ ρ.cells then
    phi (show IsChartPoint ρ (0 : ChartVar ρ → ℂ) from mat0_comm ρ) h else 0

/-- Standard monomials map to the corresponding coordinate vectors. -/
theorem coeffs_cell (c : Cell ρ) :
    coeffs ρ (cellMono c.val) = Pi.single c 1 := by
  have h : (0,0) ∈ ρ.cells := ρ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) c.property
  rw [coeffs, dif_pos h, phi_apply, ev_cellMono_mulVec]

/-- The change of basis in the prescribed monomials for ordinate translation. -/
def basisChange (ρ : YoungDiagram) (P : Fin 2 → ℂ) : Matrix (Cell ρ) (Cell ρ) ℂ :=
  Matrix.of fun b c => coeffs ρ (planeTranslation P (cellMono c.val)) b

/-- A column of the basis change consists of the translated coefficients. -/
theorem basisChange_single (P : Fin 2 → ℂ) (c : Cell ρ) :
    basisChange ρ P *ᵥ Pi.single c 1 = coeffs ρ (planeTranslation P (cellMono c.val)) := by
  rw [mulVec_single_one]
  rfl

/-- Consecutive opposite translations are inverse on the monomial basis,
since the intermediate binomial expansion remains inside the diagram. -/
theorem basisChange_mul (ρ : YoungDiagram) (hP : P 0 = 0) :
    basisChange ρ P * basisChange ρ (-P) = 1 := by
  apply ext_of_mulVec_single
  intro c
  rw [← mulVec_mulVec, basisChange_single, one_mulVec]
  conv_rhs =>
    rw [← coeffs_cell c, ← inv P (cellMono c.val)]
  rcases c with ⟨⟨i,j⟩,hc⟩
  rw [expansion (P := -P) (by simp [hP]) i j]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul]
  refine Finset.sum_congr rfl fun k hk => ?_
  let a : Cell ρ := ⟨(k,j), ρ.up_left_mem
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) le_rfl hc⟩
  rw [show coeffs ρ (cellMono (k,j)) = Pi.single a 1 from coeffs_cell a,
    basisChange_single]

/-- On a column with a standard successor, multiplication agrees with
the formal monomial shift on the entire translated column. This also
holds at ambient chart coordinates where the matrices need not commute. -/
theorem interior (hP : P 0 = 0) (z : ChartVar ρ → ℂ) (d : Dir)
    (c : Cell ρ) (hc : step d c.val ∈ ρ.cells) :
    mulMat ρ z d *ᵥ coeffs ρ (planeTranslation P (cellMono c.val)) =
      coeffs ρ (dirVar d * planeTranslation P (cellMono c.val)) := by
  rcases c with ⟨⟨i,j⟩,hij⟩
  rw [expansion hP i j, Finset.mul_sum]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, mul_smul_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hki := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  let a : Cell ρ := ⟨(k,j), ρ.up_left_mem hki le_rfl hij⟩
  have ha : step d a.val ∈ ρ.cells := by
    cases d
    · exact ρ.up_left_mem hki le_rfl hc
    · exact ρ.up_left_mem (Nat.succ_le_succ hki) le_rfl hc
  rw [show coeffs ρ (cellMono (k,j)) = Pi.single a 1 from coeffs_cell a,
    mulMat_mulVec_single d a ha, ← cellMono_step]
  exact congrArg (fun x => _ • x) (coeffs_cell (ρ := ρ) ⟨_,ha⟩).symm

/-- The displacement of the chosen plane coordinate. -/
def offset (P : Fin 2 → ℂ) : Dir → ℂ
  | .x => P 0
  | .y => P 1

/-- Written in the translated basis, an interior column is again the
standard basis vector of its successor. -/
theorem moved_interior (hP : P 0 = 0) (z : ChartVar ρ → ℂ) (d : Dir)
    (c : Cell ρ) (hc : step d c.val ∈ ρ.cells) :
    (basisChange ρ P * (mulMat ρ z d - offset P d • 1) * basisChange ρ (-P)) *ᵥ
      Pi.single c 1 = Pi.single ⟨step d c.val,hc⟩ 1 := by
  have he : planeTranslation (-P) (dirVar d) = dirVar d - C (offset P d) := by
    cases d <;> simp [dirVar, coord, offset, sub_eq_add_neg]
  have h : (mulMat ρ z d - offset P d • 1) *ᵥ (basisChange ρ (-P) *ᵥ Pi.single c 1) =
      basisChange ρ (-P) *ᵥ Pi.single ⟨step d c.val,hc⟩ 1 := by
    rw [basisChange_single, basisChange_single, sub_mulVec, smul_mulVec, one_mulVec,
      interior (P := -P) (by simp [hP]) _ _ c hc]
    change _ = coeffs ρ (planeTranslation (-P) (cellMono (step d c.val)))
    rw [cellMono_step, map_mul (planeTranslation (-P)), he, sub_mul, C_mul', map_sub, map_smul]
  rw [← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_mulVec, basisChange_mul ρ hP, one_mulVec]

/-- The translated chart coordinates are the border coefficients of
the shifted multiplication matrices in the translated basis. -/
def move (P : Fin 2 → ℂ) (z : ChartVar ρ → ℂ) (i : ChartVar ρ) : ℂ :=
  (basisChange ρ P * (mulMat ρ z i.val.1 - offset P i.val.1 • 1) *
    basisChange ρ (-P)) i.val.2.1 i.val.2.2

/-- Translation acts on the two entire multiplication matrices by the
same fixed conjugation together with scalar shifts. -/
theorem mulMat_move (hP : P 0 = 0) (z : ChartVar ρ → ℂ) (d : Dir) :
    mulMat ρ (move P z) d =
      basisChange ρ P * (mulMat ρ z d - offset P d • 1) * basisChange ρ (-P) := by
  apply ext_of_mulVec_single
  intro c
  by_cases hc : step d c.val ∈ ρ.cells
  · rw [mulMat_mulVec_single d c hc, moved_interior hP z d c hc]
  · rw [mulVec_single_one, mulVec_single_one]
    funext b
    rw [col_apply, mulMat, dif_pos hc]
    rfl

/-- The inverse basis change also gives a left inverse. -/
theorem basisChange_mul_rev (ρ : YoungDiagram) (hP : P 0 = 0) :
    basisChange ρ (-P) * basisChange ρ P = 1 := by
  simpa only [neg_neg] using basisChange_mul ρ (P := -P) (by simp [hP])

/-- Matrix products commute with the common change of basis. -/
theorem conj_mul (hP : P 0 = 0) (M N : Matrix (Cell ρ) (Cell ρ) ℂ) :
    (basisChange ρ P * M * basisChange ρ (-P)) *
      (basisChange ρ P * N * basisChange ρ (-P)) =
    basisChange ρ P * (M * N) * basisChange ρ (-P) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (basisChange ρ (-P)),
    basisChange_mul_rev ρ hP, Matrix.mul_one, Matrix.mul_assoc _ M N]

variable {z : ChartVar ρ → ℂ}

/-- Translation takes commuting multiplication matrices to commuting
multiplication matrices. -/
theorem isChartPoint_move (hP : P 0 = 0) (hz : IsChartPoint ρ z) :
    IsChartPoint ρ (move P z) := by
  unfold IsChartPoint at hz ⊢
  rw [mulMat_move hP, mulMat_move hP, conj_mul hP, conj_mul hP]
  simp only [offset, hP, zero_smul, sub_zero, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, hz]

/-- Evaluating a translated polynomial in the translated chart gives
the original evaluation expressed in the translated monomial basis. -/
theorem ev_move (hP : P 0 = 0) (hz : IsChartPoint ρ z) (f : Plane) :
    ev (isChartPoint_move hP hz) (planeTranslation P f) =
      basisChange ρ P * ev hz f * basisChange ρ (-P) := by
  have hc {t : ChartVar ρ → ℂ} (ht : IsChartPoint ρ t) (a : ℂ) :
      ev ht (C a) = a • 1 :=
    ((ev ht).commutes a).trans (Algebra.algebraMap_eq_smul_one a)
  have hx (d : Dir) :
      ev (isChartPoint_move hP hz) (planeTranslation P (dirVar d)) =
        basisChange ρ P * ev hz (dirVar d) * basisChange ρ (-P) := by
    have ht : planeTranslation P (dirVar d) = dirVar d + C (offset P d) := by
      cases d <;> exact coord _ _
    rw [ht, map_add, hc, ev_dirVar, ev_dirVar, mulMat_move hP, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul, basisChange_mul ρ hP, sub_add_cancel]
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [show planeTranslation P (C a) = C a from (planeTranslation P).commutes a,
      hc, hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, basisChange_mul ρ hP]
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg, map_add, Matrix.mul_add, Matrix.add_mul]
  | mul_X f i hf =>
    have hi : ev (isChartPoint_move hP hz) (planeTranslation P (X i)) =
        basisChange ρ P * ev hz (X i) * basisChange ρ (-P) := by
      fin_cases i
      · exact hx .x
      · exact hx .y
    rw [map_mul, map_mul, hf, hi, map_mul (ev hz) f, conj_mul hP]

/-- Membership in an image ideal is tested before the invertible
plane substitution. -/
theorem mem_image (P : Fin 2 → ℂ) (I : Ideal Plane) (g : Plane) :
    planeTranslation P g ∈ I.map (planeTranslation P).toRingEquiv.toRingHom ↔ g ∈ I := by
  rw [Ideal.mem_map_iff_of_surjective (planeTranslation P).toRingEquiv.toRingHom
    (planeTranslation P).surjective]
  change (∃ a ∈ I, planeTranslation P a = planeTranslation P g) ↔ _
  simp only [(planeTranslation P).injective.eq_iff, exists_eq_right]

/-- The translated chart point has exactly the image ideal of the
original family under the prescribed plane substitution. -/
theorem pointIdeal_move (hP : P 0 = 0) (hz : IsChartPoint ρ z) :
    pointIdeal ρ (move P z) =
      (pointIdeal ρ z).map (planeTranslation P).toRingEquiv.toRingHom := by
  ext f
  obtain ⟨g,rfl⟩ := (planeTranslation P).surjective f
  rw [mem_image]
  rw [pointIdeal_eq_ker (isChartPoint_move hP hz), pointIdeal_eq_ker hz,
    RingHom.mem_ker, RingHom.mem_ker, ev_move hP hz]
  constructor
  · intro he
    have h := congrArg (fun M => basisChange ρ (-P) * M * basisChange ρ P) he
    simp only [← Matrix.mul_assoc, basisChange_mul_rev ρ hP, Matrix.one_mul, Matrix.mul_zero,
      Matrix.zero_mul] at h
    rwa [Matrix.mul_assoc, basisChange_mul_rev ρ hP, Matrix.mul_one] at h
  · intro he
    rw [he, Matrix.mul_zero, Matrix.zero_mul]

/-- Differences between chart multiplication matrices are the tangent
matrices of the coordinate differences. -/
theorem tanMat_sub (x y : ChartVar ρ → ℂ) (d : Dir) :
    tanMat ρ d (x-y) = mulMat ρ x d - mulMat ρ y d := by
  ext i j
  rw [WGA.tanMat_apply, Matrix.sub_apply, mulMat, mulMat]
  split
  · rfl
  · rw [sub_self]

/-- The linear part of the affine coordinate change is simultaneous
conjugation by the triangular change of basis. -/
def linear (ρ : YoungDiagram) (P : Fin 2 → ℂ) :
    (ChartVar ρ → ℂ) →ₗ[ℂ] (ChartVar ρ → ℂ) where
  toFun v i := (basisChange ρ P * tanMat ρ i.val.1 v *
    basisChange ρ (-P)) i.val.2.1 i.val.2.2
  map_add' v w := by
    funext i
    rw [map_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    rfl
  map_smul' a v := by
    funext i
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]
    rfl

/-- All scalar shifts disappear in a difference of moved chart points. -/
theorem move_sub (P : Fin 2 → ℂ) (x y : ChartVar ρ → ℂ) :
    move P x - move P y = linear ρ P (x-y) := by
  funext i
  rw [Pi.sub_apply, move, move]
  change _ = (basisChange ρ P * tanMat ρ i.val.1 (x-y) *
    basisChange ρ (-P)) i.val.2.1 i.val.2.2
  rw [← Matrix.sub_apply, ← Matrix.sub_mul, ← Matrix.mul_sub, sub_sub_sub_cancel_right,
    tanMat_sub]

/-- The differential acts on the full tangent matrices by conjugation. -/
theorem tanMat_linear (hP : P 0 = 0) (v : ChartVar ρ → ℂ) (d : Dir) :
    tanMat ρ d (linear ρ P v) =
      basisChange ρ P * tanMat ρ d v * basisChange ρ (-P) := by
  have he := move_sub P v 0
  rw [sub_zero] at he
  rw [← he, tanMat_sub, mulMat_move hP, mulMat_move hP, ← Matrix.sub_mul,
    ← Matrix.mul_sub, sub_sub_sub_cancel_right, ← tanMat_sub, sub_zero]

/-- Conjugating the two tangent matrices by a common invertible matrix
does not change their trace pairing. -/
theorem symp_linear (hP : P 0 = 0) (v w : ChartVar ρ → ℂ) :
    symp ρ (linear ρ P v) (linear ρ P w) = symp ρ v w := by
  rw [symp, symp, tanMat_linear hP, tanMat_linear hP, tanMat_linear hP, tanMat_linear hP,
    conj_mul hP, conj_mul hP, ← Matrix.sub_mul, ← Matrix.mul_sub, trace_mul_cycle,
    basisChange_mul_rev ρ hP, Matrix.one_mul]

variable {μ ν lam : YoungDiagram}

/-- Simultaneous ordinate translation in all three monomial charts. -/
def triple (P : Fin 2 → ℂ) (p : TVar μ ν lam → ℂ) : TVar μ ν lam → ℂ :=
  Sum.elim (move P (comp1 p)) (Sum.elim (move P (comp2 p)) (move P (comp3 p)))

/-- The differential of translation on the product of three chart spaces. -/
def linearT (μ ν lam : YoungDiagram) (P : Fin 2 → ℂ) :
    (TVar μ ν lam → ℂ) →ₗ[ℂ] (TVar μ ν lam → ℂ) where
  toFun v := Sum.elim (linear μ P (comp1 v)) (Sum.elim (linear ν P (comp2 v))
    (linear lam P (comp3 v)))
  map_add' v w := by
    funext i
    rcases i with i | i | i <;>
      simp only [comp1, comp2, comp3, Pi.add_comp, map_add, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply]
  map_smul' a v := by
    funext i
    rcases i with i | i | i <;>
      simp only [comp1, comp2, comp3, Pi.smul_comp, map_smul, Sum.elim_inl, Sum.elim_inr,
        Pi.smul_apply, RingHom.id_apply]

/-- The linear part of simultaneous translation determines all differences. -/
theorem triple_sub (P : Fin 2 → ℂ) (x y : TVar μ ν lam → ℂ) :
    triple P x - triple P y = linearT μ ν lam P (x-y) := by
  funext i
  rcases i with i | i | i
  · exact congrFun (move_sub P (comp1 x) (comp1 y)) i
  · exact congrFun (move_sub P (comp2 x) (comp2 y)) i
  · exact congrFun (move_sub P (comp3 x) (comp3 y)) i

/-- Translation preserves the signed sum of the three trace pairings. -/
theorem sympT_linearT (hP : P 0 = 0) (v w : TVar μ ν lam → ℂ) :
    sympT μ ν lam (linearT μ ν lam P v) (linearT μ ν lam P w) = sympT μ ν lam v w := by
  change symp μ (linear μ P (comp1 v)) (linear μ P (comp1 w)) +
    symp ν (linear ν P (comp2 v)) (linear ν P (comp2 w)) -
    symp lam (linear lam P (comp3 v)) (linear lam P (comp3 w)) = _
  rw [symp_linear hP, symp_linear hP, symp_linear hP, sympT]

/-- The plane automorphism preserves comaximality and intersections.
Thus a disjoint union triple remains on the same disjoint graph. -/
theorem triple_mem_unionSet (hP : P 0 = 0) {x : TVar μ ν lam → ℂ}
    (hx : x ∈ unionSet μ ν lam) : triple P x ∈ unionSet μ ν lam := by
  obtain ⟨hm,hn,hl,hs,hi⟩ := hx
  refine ⟨isChartPoint_move hP hm, isChartPoint_move hP hn, isChartPoint_move hP hl, ?_, ?_⟩
  · change pointIdeal μ (move P (comp1 x)) ⊔ pointIdeal ν (move P (comp2 x)) = ⊤
    rw [pointIdeal_move hP hm, pointIdeal_move hP hn, ← Ideal.map_sup, hs, Ideal.map_top]
  · change pointIdeal lam (move P (comp3 x)) =
      pointIdeal μ (move P (comp1 x)) ⊓ pointIdeal ν (move P (comp2 x))
    rw [pointIdeal_move hP hl, pointIdeal_move hP hm, pointIdeal_move hP hn, hi]
    ext f
    obtain ⟨g,rfl⟩ := (planeTranslation P).surjective f
    rw [mem_image, Ideal.mem_inf, Ideal.mem_inf, mem_image, mem_image]

/-- When the translated ideal is monomial, uniqueness of the chart
coordinates identifies the translated point with the origin. -/
theorem move_zero (hP : P 0 = 0) (hz : IsChartPoint ρ z)
    (he : (pointIdeal ρ z).map (planeTranslation P).toRingEquiv.toRingHom = pointIdeal ρ 0) :
    move P z = 0 := by
  have h0 : IsChartPoint ρ (0 : ChartVar ρ → ℂ) := mat0_comm ρ
  exact (chart_of_monomialBasis ρ _ (chart_monomialBasis ρ 0 h0).1).unique
    ⟨isChartPoint_move hP hz,(pointIdeal_move hP hz).trans he⟩ ⟨h0,rfl⟩

/-- For a union point translated from three monomial ideals, the simultaneous
change of coordinates takes all three components to the origin. -/
theorem triple_zero {x : TVar μ ν lam → ℂ} (hx : x ∈ zeroLocus ℂ (unionIdeal μ ν lam))
    (hP : P 0 = 0)
    (hm : (pointIdeal μ (comp1 x)).map (planeTranslation P).toRingEquiv.toRingHom = pointIdeal μ 0)
    (hn : (pointIdeal ν (comp2 x)).map (planeTranslation P).toRingEquiv.toRingHom = pointIdeal ν 0)
    (hl : (pointIdeal lam (comp3 x)).map (planeTranslation P).toRingEquiv.toRingHom =
      pointIdeal lam 0) : triple P x = 0 := by
  have h (f) (hf : f ∈ chartIdealT μ ν lam) : eval x f = 0 :=
    mem_zeroLocus_iff.mp hx f (chartIdealT_le_unionIdeal μ ν lam hf)
  have hm' : IsChartPoint μ (comp1 x) := by
    apply isChartPoint_of_eval
    intro g hg
    exact (eval_rename Sum.inl x g).symm.trans (h _ (Ideal.mem_sup_left (Ideal.mem_sup_left
      (Ideal.mem_map_of_mem (rename Sum.inl) hg))))
  have hn' : IsChartPoint ν (comp2 x) := by
    apply isChartPoint_of_eval
    intro g hg
    exact (eval_rename (Sum.inr ∘ Sum.inl) x g).symm.trans
      (h _ (Ideal.mem_sup_left (Ideal.mem_sup_right
        (Ideal.mem_map_of_mem (rename (Sum.inr ∘ Sum.inl)) hg))))
  have hl' : IsChartPoint lam (comp3 x) := by
    apply isChartPoint_of_eval
    intro g hg
    exact (eval_rename (Sum.inr ∘ Sum.inr) x g).symm.trans
      (h _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem (rename (Sum.inr ∘ Sum.inr)) hg)))
  rw [triple, move_zero hP hm' hm, move_zero hP hn' hn, move_zero hP hl' hl]
  funext i
  rcases i with i | i | i <;> rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The linear polynomial based at `p` evaluates on the displacement
from `p`. -/
theorem eval_linPoly (p q : σ → ℂ) (φ : Module.Dual ℂ (σ → ℂ)) :
    eval q (linPoly p φ) = φ (q-p) := by
  rw [← Cor44.eval_lp φ (q-p)]
  simp only [linPoly, Cor44.lp, eval_sum, eval_mul, eval_sub, eval_X, eval_C, Pi.sub_apply]

/-- Use the coordinate functionals of a linear map as polynomials
in the displacement from a fixed point. -/
def pull (p : σ → ℂ) (L : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) :
    MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun i => linPoly p ((LinearMap.proj i).comp L)

/-- Evaluation after affine substitution equals evaluation at the
corresponding transformed point. -/
theorem eval_pull (p q : σ → ℂ) (L : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) (f : MvPolynomial σ ℂ) :
    eval q (pull p L f) = eval (L (q-p)) f := by
  have he : (aeval q).comp (pull p L) = aeval (L (q-p)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, pull, aeval_X, aeval_X, aeval_eq_eval, eval_linPoly]
    rfl
  exact DFunLike.congr_fun he f

/-- Chain rule at the chosen point for an affine map taking it to zero. -/
theorem derivAt_pull (p v : σ → ℂ) (L : (σ → ℂ) →ₗ[ℂ] (σ → ℂ))
    (f : MvPolynomial σ ℂ) : derivAt p (pull p L f) v = derivAt 0 f (L v) := by
  have h (g : MvPolynomial σ ℂ) : eval p (pull p L g) = eval 0 g := by
    rw [eval_pull, sub_self, map_zero]
  have he (i : σ) : derivAt p (pull p L (X i)) v = derivAt 0 (X i) (L v) := by
    rw [pull, aeval_X, derivAt_linPoly]
    simpa using (derivAt_X_sub_C (0 : σ → ℂ) i (L v)).symm
  induction f using MvPolynomial.induction_on with
  | C a => simp [pull, derivAt_apply]
  | add f g hf hg => rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, derivAt_mul, derivAt_mul, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      h, h, he, hf]

/-- If a translation takes a chart point to the origin, its pullback
maps union equations back into the union ideal. -/
theorem pull_mem {x : TVar μ ν lam → ℂ} (hP : P 0 = 0) (he : triple P x = 0)
    {f : MvPolynomial (TVar μ ν lam) ℂ} (hf : f ∈ unionIdeal μ ν lam) :
    pull x (linearT μ ν lam P) f ∈ unionIdeal μ ν lam := by
  apply mem_vanishingIdeal_iff.mpr
  intro y hy
  change eval y _ = 0
  rw [eval_pull, ← triple_sub, he, sub_zero]
  exact mem_vanishingIdeal_iff.mp hf _ (triple_mem_unionSet hP hy)

end Move

variable {μ ν lam : YoungDiagram}

/-- At a union point obtained by common ordinate translation of a
monomial triple, that triple itself belongs to the union correspondence.
Isotropy of the union tangent at the origin then implies isotropy at
the given point. This is the single-support case of the induction. -/
theorem move_to_origin {z : TVar μ ν lam → ℂ} {P : Fin 2 → ℂ}
    (hz : z ∈ zeroLocus ℂ (unionIdeal μ ν lam)) (hP : P 0 = 0)
    (hm : (pointIdeal μ (comp1 z)).map (planeTranslation P).toRingEquiv.toRingHom = pointIdeal μ 0)
    (hn : (pointIdeal ν (comp2 z)).map (planeTranslation P).toRingEquiv.toRingHom = pointIdeal ν 0)
    (hl : (pointIdeal lam (comp3 z)).map (planeTranslation P).toRingEquiv.toRingHom =
      pointIdeal lam 0) :
    OnUnion μ ν lam ∧
      ((∀ v ∈ tanAt (unionIdeal μ ν lam) 0, ∀ w ∈ tanAt (unionIdeal μ ν lam) 0,
          sympT μ ν lam v w = 0) →
        ∀ v ∈ tanAt (unionIdeal μ ν lam) z, ∀ w ∈ tanAt (unionIdeal μ ν lam) z,
          sympT μ ν lam v w = 0) := by
  have he := Move.triple_zero hz hP hm hn hl
  constructor
  · intro f hf
    have hh : eval z (Move.pull z (Move.linearT μ ν lam P) f) = 0 :=
      mem_zeroLocus_iff.mp hz _ (Move.pull_mem hP he hf)
    rwa [Move.eval_pull, sub_self, map_zero, eval_zero] at hh
  · have ht (v) (hv : v ∈ tanAt (unionIdeal μ ν lam) z) :
        Move.linearT μ ν lam P v ∈ tanAt (unionIdeal μ ν lam) 0 := by
      apply mem_tanAt.mpr
      intro f hf
      rw [← Move.derivAt_pull z]
      exact mem_tanAt.mp hv _ (Move.pull_mem hP he hf)
    intro hi v hv w hw
    rw [← Move.sympT_linearT hP]
    exact hi _ (ht v hv) _ (ht w hw)

end UnionCorr.StanleySmooth.Horn
