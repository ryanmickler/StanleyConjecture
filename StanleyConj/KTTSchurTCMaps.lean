import StanleyConj.GenTCMaps
import StanleyConj.KTTSchurTCForm

/-!
# The Schur complement map on `Y_s` as polynomial maps, and the tangent cone at a point with
`B₁₁ = 1`

This file proves that the tangent cone of `Y_s` at a point `p = (0, 0, B, 0)` whose matrix `B` in
blocks is `(1, 0; 0, 0)` is, after a linear substitution of coordinates, the tangent cone of
`Y_n × ℂ^d` at `0` (`BasePt.schurTC_comap`). It is used for `UnionCorr.Zeta.SchurTCw` in
`KTTSchurTC.lean`. Here `Y_s` is the variety of `KTTDefs.lean`, and `eR`, `eC` are two bijections
of `Fin s` with `Fin r ⊕ Fin n` that put the rows and the columns of `B` in blocks.

**Sources.** Ours, unpublished: `ktt_tangent_cones_note.tex` (version of 8 December 2026),
Lemma 2.2 and the proof of Theorem 2.3.

The declarations:

* `fwd`: the map of `ktt_tangent_cones_note.tex`, Lemma 2.2, from `Y_s` to `Y_n × ℂ^d`, with
  denominators cleared (`IsY.schur`), where `d = r² + 2 r n` is the number of entries of `B₁₁`,
  `B₁₂`, `B₂₁` (`fr` numbers them); `bwd`: its inverse, with denominators cleared (`IsY.unschur`);
* `phi`, `psi`: their linear parts at `p` and at `0`, which are substitutions of coordinates;
* `schurTC_comap`: `tcAt (Yideal s) p = psi⁻¹ (tangentConeIdeal (YLideal n d))`, and `psi` is
  surjective.
-/

open Matrix MvPolynomial Geo

set_option linter.unusedSectionVars false

namespace UnionCorr

namespace KTT

open StairTC

noncomputable section

/-- The coordinates of the free factor: the entries of `B₁₁`, `B₁₂`, `B₂₁`. -/
abbrev FreeIdx (r n : ℕ) := (Fin r × Fin r) ⊕ (Fin r × Fin n) ⊕ (Fin n × Fin r)

/-- The polynomial ring of `V'_s ⊕ ℂ`. -/
abbrev PS (s : ℕ) := MvPolynomial (YCoord s) ℂ

/-- The polynomial ring of `(V'_n ⊕ ℂ) × ℂ^d`. -/
abbrev QN (n d : ℕ) := MvPolynomial (YCoord n ⊕ Fin d) ℂ

theorem eval_aeval' {σ τ : Type*} (z : σ → ℂ) (g : τ → MvPolynomial σ ℂ) (f : MvPolynomial τ ℂ) :
    eval z (aeval g f) = eval (fun v => eval z (g v)) f := by
  have h : (eval z).comp (aeval g : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom =
      eval (fun v => eval z (g v)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro v
      simp
  exact RingHom.congr_fun h f

/-- The entries of a product of matrices with entries in `degGe a` and `degGe b`. -/
theorem matMul_mem_degGe {σ k l o : Type*} [Fintype l] {a b : ℕ}
    (U : Matrix k l (MvPolynomial σ ℂ)) (V : Matrix l o (MvPolynomial σ ℂ))
    (hU : ∀ i j, U i j ∈ (degGe a : Ideal (MvPolynomial σ ℂ)))
    (hV : ∀ i j, V i j ∈ (degGe b : Ideal (MvPolynomial σ ℂ))) (i : k) (j : o) :
    (U * V) i j ∈ (degGe (a + b) : Ideal (MvPolynomial σ ℂ)) := by
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun c _ => mul_mem_degGe (hU i c) (hV c j)

section

variable {s r n d : ℕ} (eR eC : Fin s ≃ Fin r ⊕ Fin n) (fr : FreeIdx r n ≃ Fin d)

/-! ## The matrices of coordinates of `Y_s`, in blocks -/

/-- The matrix `B` of coordinates in blocks. -/
def Mb : Matrix (Fin r ⊕ Fin n) (Fin r ⊕ Fin n) (PS s) :=
  fun x y => X (.c (.B (eR.symm x) (eC.symm y)))

/-- The matrix `A` of coordinates in blocks: rows by `eC`, columns by `eR`. -/
def Nb : Matrix (Fin r ⊕ Fin n) (Fin r ⊕ Fin n) (PS s) :=
  fun x y => X (.c (.A (eC.symm x) (eR.symm y)))

/-- `δ = det B₁₁`. -/
def dlt : PS s := (Mb eR eC).toBlocks₁₁.det

theorem Mb_map_eval (z : YCoord s → ℂ) : (Mb eR eC).map (eval z) = blkB eR eC z := by
  ext x y
  simp [Mb, blkB, matBY]

theorem Nb_map_eval (z : YCoord s → ℂ) : (Nb eR eC).map (eval z) = blkA eR eC z := by
  ext x y
  simp [Nb, blkA, matAY]

theorem eval_dlt (z : YCoord s → ℂ) :
    eval z (dlt eR eC) = (blkB eR eC z).toBlocks₁₁.det := by
  rw [dlt, mm_det, ← toBlocks₁₁_map, Mb_map_eval]

/-! ## The map `Y_s → Y_n × ℂ^d` -/

/-- The coordinates of `Y_n` on `Y_s`: `(ε a_p δ^{n-1}, δ^{n-2} A₂₂, δ S, ε b_p)`. -/
def fwdY : YCoord n → PS s
  | .ap => C (epsC eR eC) * X .ap * dlt eR eC ^ (n - 1)
  | .c (.A i j) => dlt eR eC ^ (n - 2) * Nb eR eC (Sum.inr i) (Sum.inr j)
  | .c (.B j i) => schurNum (Mb eR eC) j i
  | .c .Bp => C (epsC eR eC) * X (.c .Bp)

/-- The free coordinates on `Y_s`: the entries of `B₁₁ - 1`, `B₁₂`, `B₂₁`. -/
def fwdF : FreeIdx r n → PS s
  | Sum.inl (a, b) => Mb eR eC (Sum.inl a) (Sum.inl b) - C ((1 : Matrix (Fin r) (Fin r) ℂ) a b)
  | Sum.inr (Sum.inl (a, i)) => Mb eR eC (Sum.inl a) (Sum.inr i)
  | Sum.inr (Sum.inr (i, a)) => Mb eR eC (Sum.inr i) (Sum.inl a)

/-- The map of `ktt_tangent_cones_note.tex`, Lemma 2.2, with denominators cleared. -/
def fwd : QN n d →ₐ[ℂ] PS s :=
  aeval (Sum.elim (fwdY eR eC) (fun q => fwdF eR eC (fr.symm q)))

theorem fwd_mem (hn : 2 ≤ n) {z : YCoord s → ℂ} (hz : z ∈ Yset s)
    (hδ : eval z (dlt eR eC) ≠ 0) : (fun c => eval z (fwdY eR eC c)) ∈ Yset n := by
  rw [mem_Yset_iff_isY]
  have h := (mem_Yset_iff_isY_blk eR eC z).1 hz
  rw [← fromBlocks_toBlocks (blkA eR eC z), ← fromBlocks_toBlocks (blkB eR eC z)] at h
  rw [eval_dlt] at hδ
  have h2 := h.schur hδ (by rw [Fintype.card_fin]; exact hn)
  rw [Fintype.card_fin] at h2
  have e1 : eval z (fwdY eR eC .ap) =
      epsC eR eC * z .ap * (blkB eR eC z).toBlocks₁₁.det ^ (n - 1) := by
    simp [fwdY, eval_dlt]
  have e4 : eval z (fwdY eR eC (.c .Bp)) = epsC eR eC * z (.c .Bp) := by
    simp [fwdY]
  have e2 : matAY (fun c => eval z (fwdY eR eC c)) =
      (blkB eR eC z).toBlocks₁₁.det ^ (n - 2) • (blkA eR eC z).toBlocks₂₂ := by
    ext i j
    show eval z (dlt eR eC ^ (n - 2) * Nb eR eC (Sum.inr i) (Sum.inr j)) = _
    rw [_root_.map_mul, map_pow, eval_dlt, Matrix.smul_apply, smul_eq_mul]
    congr 1
    exact congrFun (congrFun (Nb_map_eval eR eC z) (Sum.inr i)) (Sum.inr j)
  have e3 : matBY (fun c => eval z (fwdY eR eC c)) =
      (blkB eR eC z).toBlocks₁₁.det • (blkB eR eC z).toBlocks₂₂ -
        (blkB eR eC z).toBlocks₂₁ * (blkB eR eC z).toBlocks₁₁.adjugate *
          (blkB eR eC z).toBlocks₁₂ := by
    ext j i
    have h3 := congrFun (congrFun (schurNum_map (eval z) (Mb eR eC)) j) i
    rw [Mb_map_eval] at h3
    exact h3
  rw [e2, e3]
  show IsY (eval z (fwdY eR eC .ap)) _ _ (eval z (fwdY eR eC (.c .Bp)))
  rw [e1, e4]
  exact h2

/-! ## The map `Y_n × ℂ^d → Y_s` -/

/-- The coordinates `W₁₁` of the free factor (`B₁₁ = 1 + W₁₁`). -/
def W11 : Matrix (Fin r) (Fin r) (QN n d) := fun a b => X (Sum.inr (fr (Sum.inl (a, b))))

/-- The coordinates `W₁₂` of the free factor. -/
def W12 : Matrix (Fin r) (Fin n) (QN n d) :=
  fun a i => X (Sum.inr (fr (Sum.inr (Sum.inl (a, i)))))

/-- The coordinates `W₂₁` of the free factor. -/
def W21 : Matrix (Fin n) (Fin r) (QN n d) :=
  fun i a => X (Sum.inr (fr (Sum.inr (Sum.inr (i, a)))))

variable (n d) in
/-- The matrix `A` of coordinates of `Y_n`. -/
def Aq : Matrix (Fin n) (Fin n) (QN n d) := fun i j => X (Sum.inl (.c (.A i j)))

variable (n d) in
/-- The matrix `B` of coordinates of `Y_n`. -/
def Sq : Matrix (Fin n) (Fin n) (QN n d) := fun j i => X (Sum.inl (.c (.B j i)))

variable (n d) in
/-- The coordinate `a_p` of `Y_n`. -/
def apq : QN n d := X (Sum.inl .ap)

variable (n d) in
/-- The coordinate `b_p` of `Y_n`. -/
def bpq : QN n d := X (Sum.inl (.c .Bp))

/-- `δ' = det (1 + W₁₁)`. -/
def dq : QN n d := (1 + W11 fr).det

/-- The coordinates of `Y_s` on `Y_n × ℂ^d`. -/
def bwdY : YCoord s → QN n d
  | .ap => C (epsC eR eC) * (apq n d * dq fr)
  | .c (.A i j) => unA (apq n d) (bpq n d) (Aq n d) (1 + W11 fr) (W12 fr) (W21 fr) (eC i) (eR j)
  | .c (.B j i) => unB (Sq n d) (1 + W11 fr) (W12 fr) (W21 fr) (eR j) (eC i)
  | .c .Bp => C (epsC eR eC) * bpq n d

/-- The inverse of the map of `ktt_tangent_cones_note.tex`, Lemma 2.2, with denominators
cleared. -/
def bwd : PS s →ₐ[ℂ] QN n d := aeval (bwdY eR eC fr)

theorem bwd_mem {z' : YCoord n → ℂ} (hz : z' ∈ Yset n) (w : Fin d → ℂ)
    (hδ : eval (Sum.elim z' w) (dq fr) ≠ 0) :
    (fun c => eval (Sum.elim z' w) (bwdY eR eC fr c)) ∈ Yset s := by
  rw [mem_Yset_iff_isY_blk eR eC]
  have h := (mem_Yset_iff_isY z').1 hz
  have hε := epsC_mul_self eR eC
  have hd : eval (Sum.elim z' w) (dq fr) = ((1 + W11 fr).map (eval (Sum.elim z' w))).det :=
    mm_det _ _
  rw [hd] at hδ
  have h2 := h.unschur ((1 + W11 fr).map (eval (Sum.elim z' w)))
    ((W12 fr).map (eval (Sum.elim z' w))) ((W21 fr).map (eval (Sum.elim z' w))) hδ
  have hA : (Aq n d).map (eval (Sum.elim z' w)) = matAY z' := by
    ext i j
    simp [Aq, matAY]
  have hS : (Sq n d).map (eval (Sum.elim z' w)) = matBY z' := by
    ext i j
    simp [Sq, matBY]
  have ha : eval (Sum.elim z' w) (apq n d) = z' .ap := by simp [apq]
  have hb : eval (Sum.elim z' w) (bpq n d) = z' (.c .Bp) := by simp [bpq]
  have e1 : epsC eR eC * eval (Sum.elim z' w) (bwdY eR eC fr .ap) =
      z' .ap * ((1 + W11 fr).map (eval (Sum.elim z' w))).det := by
    simp only [bwdY, _root_.map_mul, eval_C, ha, hd]
    linear_combination z' .ap * ((1 + W11 fr).map (eval (Sum.elim z' w))).det * hε
  have e4 : epsC eR eC * eval (Sum.elim z' w) (bwdY eR eC fr (.c .Bp)) = z' (.c .Bp) := by
    simp only [bwdY, _root_.map_mul, eval_C, hb]
    linear_combination z' (.c .Bp) * hε
  have e2 : blkA eR eC (fun c => eval (Sum.elim z' w) (bwdY eR eC fr c)) =
      unA (z' .ap) (z' (.c .Bp)) (matAY z') ((1 + W11 fr).map (eval (Sum.elim z' w)))
        ((W12 fr).map (eval (Sum.elim z' w))) ((W21 fr).map (eval (Sum.elim z' w))) := by
    rw [← ha, ← hb, ← hA, ← unA_map]
    ext x y
    simp [blkA, matAY, bwdY]
  have e3 : blkB eR eC (fun c => eval (Sum.elim z' w) (bwdY eR eC fr c)) =
      unB (matBY z') ((1 + W11 fr).map (eval (Sum.elim z' w)))
        ((W12 fr).map (eval (Sum.elim z' w))) ((W21 fr).map (eval (Sum.elim z' w))) := by
    rw [← hS, ← unB_map]
    ext x y
    simp [blkB, matBY, bwdY]
  rw [e2, e3]
  show IsY (epsC eR eC * eval (Sum.elim z' w) (bwdY eR eC fr .ap)) _ _
    (epsC eR eC * eval (Sum.elim z' w) (bwdY eR eC fr (.c .Bp)))
  rw [e1, e4]
  exact h2

/-! ## The linear parts -/

/-- The linear part of `bwd` at `0`: a substitution of coordinates. -/
def psiY : YCoord s → QN n d
  | .ap => C (epsC eR eC) * apq n d
  | .c (.A i j) =>
    (fromBlocks 0 0 0 (Aq n d) : Matrix (Fin r ⊕ Fin n) (Fin r ⊕ Fin n) (QN n d)) (eC i) (eR j)
  | .c (.B j i) => (fromBlocks (W11 fr) (W12 fr) (W21 fr) (Sq n d)) (eR j) (eC i)
  | .c .Bp => C (epsC eR eC) * bpq n d

/-- The linear part of `bwd` at `0`. -/
def psi : PS s →ₐ[ℂ] QN n d := aeval (psiY eR eC fr)

/-- The linear part of `fwd` at `p`, on the coordinates of `Y_n`. -/
def phiY : YCoord n → PS s
  | .ap => C (epsC eR eC) * X .ap
  | .c (.A i j) => Nb eR eC (Sum.inr i) (Sum.inr j)
  | .c (.B j i) => Mb eR eC (Sum.inr j) (Sum.inr i)
  | .c .Bp => C (epsC eR eC) * X (.c .Bp)

/-- The linear part of `fwd` at `p`, on the free coordinates. -/
def phiF : FreeIdx r n → PS s
  | Sum.inl (a, b) => Mb eR eC (Sum.inl a) (Sum.inl b)
  | Sum.inr (Sum.inl (a, i)) => Mb eR eC (Sum.inl a) (Sum.inr i)
  | Sum.inr (Sum.inr (i, a)) => Mb eR eC (Sum.inr i) (Sum.inl a)

/-- The linear part of `fwd` at `p`. -/
def phi : QN n d →ₐ[ℂ] PS s :=
  aeval (Sum.elim (phiY eR eC) (fun q => phiF eR eC (fr.symm q)))

/-! ## The base point -/

/-- The point `p = (0, 0, B, 0)` with `B = (1, 0; 0, 0)` in blocks. -/
structure BasePt (p : YCoord s → ℂ) : Prop where
  ap : p .ap = 0
  bp : p (.c .Bp) = 0
  A : ∀ i j, p (.c (.A i j)) = 0
  B : blkB eR eC p = fromBlocks 1 0 0 0

/-- The translation by `p` as a ring homomorphism. -/
def Tr (p : YCoord s → ℂ) : PS s →+* PS s := (Window.transl p).toRingHom

theorem Tr_X (p : YCoord s → ℂ) (v : YCoord s) : Tr p (X v) = X v + C (p v) := by
  simp [Tr, Window.transl]

theorem Tr_C (p : YCoord s → ℂ) (c : ℂ) : Tr p (C c) = C c := by
  simp [Tr, Window.transl]

theorem constantCoeff_Tr (p : YCoord s → ℂ) (f : PS s) : constantCoeff (Tr p f) = eval p f :=
  constantCoeff_transl p f

variable {eR eC} {p : YCoord s → ℂ} (hp : BasePt eR eC p)

include hp

theorem BasePt.B_apply (x y : Fin r ⊕ Fin n) :
    p (.c (.B (eR.symm x) (eC.symm y))) =
      (fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin n) (Fin r ⊕ Fin n) ℂ) x y :=
  congrFun (congrFun hp.B x) y

theorem BasePt.B_apply' (j i : Fin s) :
    p (.c (.B j i)) =
      (fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin n) (Fin r ⊕ Fin n) ℂ) (eR j) (eC i) := by
  have h := hp.B_apply (eR j) (eC i)
  rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h

theorem BasePt.eval_dlt : eval p (dlt eR eC) = 1 := by
  rw [KTT.eval_dlt, hp.B, toBlocks_fromBlocks₁₁, det_one]

theorem BasePt.dlt_pow_sub_one (k : ℕ) :
    Tr p (dlt eR eC) ^ k - 1 ∈ (degGe 1 : Ideal (PS s)) := by
  apply mem_degGe_one
  rw [_root_.map_sub, map_pow, constantCoeff_Tr, hp.eval_dlt, one_pow, _root_.map_one, sub_self]

theorem BasePt.dlt_sub_one : Tr p (dlt eR eC) - 1 ∈ (degGe 1 : Ideal (PS s)) := by
  have := hp.dlt_pow_sub_one 1
  rwa [pow_one] at this

theorem BasePt.det_T : ((Mb eR eC).map (Tr p)).toBlocks₁₁.det = Tr p (dlt eR eC) := by
  rw [dlt, mm_det, toBlocks₁₁_map]

/-- The translated matrix `A` is the matrix `A`. -/
theorem BasePt.Nb_T : (Nb eR eC).map (Tr p) = Nb eR eC := by
  ext x y
  simp [Nb, Tr_X, hp.A]

theorem BasePt.Mb_T (x y : Fin r ⊕ Fin n) :
    ((Mb eR eC).map (Tr p)) x y = Mb eR eC x y +
      C ((fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin n) (Fin r ⊕ Fin n) ℂ) x y) := by
  rw [← hp.B_apply]
  simp [Mb, Tr_X]

theorem BasePt.Mb_T₁₂ (a : Fin r) (i : Fin n) :
    ((Mb eR eC).map (Tr p)) (Sum.inl a) (Sum.inr i) = Mb eR eC (Sum.inl a) (Sum.inr i) := by
  rw [hp.Mb_T]
  simp

theorem BasePt.Mb_T₂₁ (i : Fin n) (a : Fin r) :
    ((Mb eR eC).map (Tr p)) (Sum.inr i) (Sum.inl a) = Mb eR eC (Sum.inr i) (Sum.inl a) := by
  rw [hp.Mb_T]
  simp

theorem BasePt.Mb_T₂₂ (i j : Fin n) :
    ((Mb eR eC).map (Tr p)) (Sum.inr i) (Sum.inr j) = Mb eR eC (Sum.inr i) (Sum.inr j) := by
  rw [hp.Mb_T]
  simp

omit hp in
theorem Mb_mem (x y : Fin r ⊕ Fin n) : Mb eR eC x y ∈ (degGe 1 : Ideal (PS s)) :=
  X_mem_degGe_one _

omit hp in
theorem Nb_mem (x y : Fin r ⊕ Fin n) : Nb eR eC x y ∈ (degGe 1 : Ideal (PS s)) :=
  X_mem_degGe_one _

theorem BasePt.M12_mem (a : Fin r) (i : Fin n) :
    ((Mb eR eC).map (Tr p)).toBlocks₁₂ a i ∈ (degGe 1 : Ideal (PS s)) := by
  show ((Mb eR eC).map (Tr p)) (Sum.inl a) (Sum.inr i) ∈ _
  rw [hp.Mb_T₁₂]
  exact Mb_mem _ _

theorem BasePt.M21_mem (i : Fin n) (a : Fin r) :
    ((Mb eR eC).map (Tr p)).toBlocks₂₁ i a ∈ (degGe 1 : Ideal (PS s)) := by
  show ((Mb eR eC).map (Tr p)) (Sum.inr i) (Sum.inl a) ∈ _
  rw [hp.Mb_T₂₁]
  exact Mb_mem _ _

/-! ## `fwd` and `phi` -/

theorem BasePt.fwd_sub_phi (v : YCoord n ⊕ Fin d) :
    ((Window.transl p).comp (fwd eR eC fr)) (X v) - phi eR eC fr (X v) ∈
      (degGe 2 : Ideal (PS s)) := by
  have hd := hp.dlt_sub_one
  rcases v with c | q
  · have e : ((Window.transl p).comp (fwd eR eC fr)) (X (Sum.inl c)) - phi eR eC fr (X (Sum.inl c))
        = Tr p (fwdY eR eC c) - phiY eR eC c := by
      simp [fwd, phi, Tr]
    rw [e]
    rcases c with _ | (⟨i, j⟩ | ⟨j, i⟩ | _)
    · have h := mul_mem_degGe (X_mem_degGe_one (YCoord.ap : YCoord s)) (hp.dlt_pow_sub_one (n - 1))
      have h' := Ideal.mul_mem_left _ (C (epsC eR eC)) h
      have e2 : Tr p (fwdY eR eC .ap) - phiY eR eC .ap =
          C (epsC eR eC) * (X .ap * (Tr p (dlt eR eC) ^ (n - 1) - 1)) := by
        simp only [fwdY, phiY, _root_.map_mul, map_pow, Tr_C, Tr_X, hp.ap, C_0, add_zero]
        ring
      rw [e2]
      exact h'
    · have h := mul_mem_degGe (hp.dlt_pow_sub_one (n - 2))
        (Nb_mem (eR := eR) (eC := eC) (Sum.inr i) (Sum.inr j))
      have e2 : Tr p (fwdY eR eC (.c (.A i j))) - phiY eR eC (.c (.A i j)) =
          (Tr p (dlt eR eC) ^ (n - 2) - 1) * Nb eR eC (Sum.inr i) (Sum.inr j) := by
        have h3 : Tr p (Nb eR eC (Sum.inr i) (Sum.inr j)) = Nb eR eC (Sum.inr i) (Sum.inr j) :=
          congrFun (congrFun hp.Nb_T (Sum.inr i)) (Sum.inr j)
        simp only [fwdY, phiY, _root_.map_mul, map_pow, h3]
        ring
      rw [e2]
      exact h
    · have h3 : Tr p (schurNum (Mb eR eC) j i) = schurNum ((Mb eR eC).map (Tr p)) j i :=
        congrFun (congrFun (schurNum_map (Tr p) (Mb eR eC)) j) i
      have ha := mul_mem_degGe hd (Mb_mem (eR := eR) (eC := eC) (Sum.inr j) (Sum.inr i))
      have hb : (((Mb eR eC).map (Tr p)).toBlocks₂₁ * ((Mb eR eC).map (Tr p)).toBlocks₁₁.adjugate *
          ((Mb eR eC).map (Tr p)).toBlocks₁₂) j i ∈ (degGe 2 : Ideal (PS s)) :=
        matMul_mem_degGe (a := 1) (b := 1) _ _
          (matMul_mem_degGe (a := 1) (b := 0) _ _ hp.M21_mem (fun _ _ => mem_degGe_zero _))
          hp.M12_mem j i
      have e2 : Tr p (fwdY eR eC (.c (.B j i))) - phiY eR eC (.c (.B j i)) =
          (Tr p (dlt eR eC) - 1) * Mb eR eC (Sum.inr j) (Sum.inr i) -
            (((Mb eR eC).map (Tr p)).toBlocks₂₁ * ((Mb eR eC).map (Tr p)).toBlocks₁₁.adjugate *
              ((Mb eR eC).map (Tr p)).toBlocks₁₂) j i := by
        have h4 : ((Mb eR eC).map (Tr p)).toBlocks₂₂ j i = Mb eR eC (Sum.inr j) (Sum.inr i) :=
          hp.Mb_T₂₂ j i
        simp only [fwdY, phiY]
        rw [h3]
        simp only [schurNum, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hp.det_T]
        rw [h4]
        ring
      rw [e2]
      exact sub_mem ha hb
    · have e2 : Tr p (fwdY eR eC (.c .Bp)) - phiY eR eC (.c .Bp) = 0 := by
        simp only [fwdY, phiY, _root_.map_mul, Tr_C, Tr_X, hp.bp, C_0, add_zero, sub_self]
      rw [e2]
      exact zero_mem _
  · obtain ⟨x, rfl⟩ := fr.surjective q
    have e : ((Window.transl p).comp (fwd eR eC fr)) (X (Sum.inr (fr x))) -
        phi eR eC fr (X (Sum.inr (fr x))) = Tr p (fwdF eR eC x) - phiF eR eC x := by
      simp [fwd, phi, Tr]
    rw [e]
    have e2 : Tr p (fwdF eR eC x) - phiF eR eC x = 0 := by
      rcases x with ⟨a, b⟩ | ⟨a, i⟩ | ⟨i, a⟩
      · have h3 : Tr p (Mb eR eC (Sum.inl a) (Sum.inl b)) = _ := hp.Mb_T (Sum.inl a) (Sum.inl b)
        simp only [fwdF, phiF, _root_.map_sub, Tr_C, h3, fromBlocks_apply₁₁]
        ring
      · have h3 : Tr p (Mb eR eC (Sum.inl a) (Sum.inr i)) = _ := hp.Mb_T₁₂ a i
        simp only [fwdF, phiF, h3, sub_self]
      · have h3 : Tr p (Mb eR eC (Sum.inr i) (Sum.inl a)) = _ := hp.Mb_T₂₁ i a
        simp only [fwdF, phiF, h3, sub_self]
    rw [e2]
    exact zero_mem _

omit hp in
theorem phi_homogeneous (v : YCoord n ⊕ Fin d) : (phi eR eC fr (X v)).IsHomogeneous 1 := by
  have hX : ∀ u : YCoord s, (C (epsC eR eC) * X u : PS s).IsHomogeneous 1 := fun u => by
    have := (isHomogeneous_C (YCoord s) (epsC eR eC)).mul (isHomogeneous_X ℂ u)
    rwa [zero_add] at this
  rcases v with c | q
  · have e : phi eR eC fr (X (Sum.inl c)) = phiY eR eC c := by simp [phi]
    rw [e]
    rcases c with _ | (⟨i, j⟩ | ⟨j, i⟩ | _)
    · exact hX _
    · exact isHomogeneous_X ℂ _
    · exact isHomogeneous_X ℂ _
    · exact hX _
  · have e : phi eR eC fr (X (Sum.inr q)) = phiF eR eC (fr.symm q) := by simp [phi]
    rw [e]
    rcases fr.symm q with ⟨a, b⟩ | ⟨a, i⟩ | ⟨i, a⟩ <;> exact isHomogeneous_X ℂ _

/-- `phi` maps the tangent cone ideal of `Y_n × ℂ^d` at `0` into that of `Y_s` at `p`. -/
theorem BasePt.phi_mem (hn : 2 ≤ n) (g : QN n d) (hg : g ∈ tangentConeIdeal (YLideal n d)) :
    phi eR eC fr g ∈ tcAt (Yideal s) p := by
  refine tangentCone_map_mem ((Window.transl p).comp (fwd eR eC fr)) (phi eR eC fr)
    ((Yideal s).map (Window.transl p)) (YLideal n d) (phi_homogeneous fr)
    (hp.fwd_sub_phi fr) (Window.transl p (dlt eR eC)) ?_ ?_ g hg
  · rw [constantCoeff_transl, hp.eval_dlt]
    exact one_ne_zero
  · intro g hg
    rw [AlgHom.comp_apply, ← _root_.map_mul]
    apply Ideal.mem_map_of_mem
    rw [mem_Yideal_iff]
    intro z hz
    rw [_root_.map_mul]
    by_cases hδ : eval z (dlt eR eC) = 0
    · rw [hδ, zero_mul]
    · have h1 := fwd_mem eR eC hn hz hδ
      have h2 : eval z (fwd eR eC fr g) =
          eval (Sum.elim (fun c => eval z (fwdY eR eC c))
            (fun q => eval z (fwdF eR eC (fr.symm q)))) g := by
        have h3 : (fun v => eval z ((Sum.elim (fwdY eR eC)
            (fun q => fwdF eR eC (fr.symm q))) v)) =
            Sum.elim (fun c => eval z (fwdY eR eC c))
              (fun q => eval z (fwdF eR eC (fr.symm q))) := by
          funext v
          rcases v with c | q <;> rfl
        rw [fwd, eval_aeval', h3]
      rw [h2, eval_eq_zero_of_mem_map_rename_inl (Yset n) g hg h1, mul_zero]

/-! ## `bwd` and `psi` -/

omit hp in
theorem dq_sub_one : dq fr - 1 ∈ (degGe 1 : Ideal (QN n d)) := by
  apply mem_degGe_one
  rw [_root_.map_sub, _root_.map_one, dq, mm_det, mm_add, mm_one]
  have h0 : (W11 fr).map (constantCoeff : QN n d →+* ℂ) = 0 := by
    ext a b
    simp [W11]
  rw [h0, add_zero, det_one, sub_self]

omit hp in
theorem W_mem :
    (∀ a b, W11 fr a b ∈ (degGe 1 : Ideal (QN n d))) ∧
    (∀ a i, W12 fr a i ∈ (degGe 1 : Ideal (QN n d))) ∧
    (∀ i a, W21 fr i a ∈ (degGe 1 : Ideal (QN n d))) ∧
    (∀ i j, Aq n d i j ∈ (degGe 1 : Ideal (QN n d))) ∧
    (∀ i j, Sq n d i j ∈ (degGe 1 : Ideal (QN n d))) :=
  ⟨fun _ _ => X_mem_degGe_one _, fun _ _ => X_mem_degGe_one _, fun _ _ => X_mem_degGe_one _,
    fun _ _ => X_mem_degGe_one _, fun _ _ => X_mem_degGe_one _⟩

theorem BasePt.bwd_sub_psi (v : YCoord s) :
    ((bwd eR eC fr).comp (Window.transl (-p))) (X v) - psi eR eC fr (X v) ∈
      (degGe 2 : Ideal (QN n d)) := by
  have hd := dq_sub_one fr
  obtain ⟨-, hW12, hW21, hAq, -⟩ := W_mem (n := n) fr
  have hz : ∀ {k l : Type} (Z : Matrix k l (QN n d)) (i : k) (j : l),
      Z i j ∈ (degGe 0 : Ideal (QN n d)) := fun _ _ _ => mem_degGe_zero _
  have e : ((bwd eR eC fr).comp (Window.transl (-p))) (X v) - psi eR eC fr (X v) =
      bwdY eR eC fr v - C (p v) - psiY eR eC fr v := by
    simp [bwd, psi, Window.transl]
    ring
  rw [e]
  rcases v with _ | (⟨i, j⟩ | ⟨j, i⟩ | _)
  · have e2 : bwdY eR eC fr .ap - C (p .ap) - psiY eR eC fr .ap =
        C (epsC eR eC) * (apq n d * (dq fr - 1)) := by
      simp only [bwdY, psiY, hp.ap, C_0]
      ring
    rw [e2]
    exact Ideal.mul_mem_left _ _ (mul_mem_degGe (X_mem_degGe_one _) hd)
  · rw [hp.A, C_0, sub_zero]
    simp only [bwdY, psiY]
    generalize eC i = x
    generalize eR j = y
    rcases x with a | i' <;> rcases y with b | j'
    · simp only [unA, fromBlocks_apply₁₁, Matrix.zero_apply, sub_zero, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      refine add_mem (Ideal.mul_mem_right _ _ (neg_mem ?_)) ?_
      · exact mul_mem_degGe (X_mem_degGe_one _) (X_mem_degGe_one _)
      · exact matMul_mem_degGe (a := 2) (b := 0) _ _
          (matMul_mem_degGe (a := 2) (b := 0) _ _
            (matMul_mem_degGe (a := 1) (b := 1) _ _
              (matMul_mem_degGe (a := 0) (b := 1) _ _ (hz _) hW12) hAq) (hz _)) (hz _) a b
    · simp only [unA, fromBlocks_apply₁₂, Matrix.zero_apply, sub_zero, Matrix.neg_apply,
        Matrix.smul_apply, smul_eq_mul]
      refine neg_mem (Ideal.mul_mem_left _ _ ?_)
      exact matMul_mem_degGe (a := 1) (b := 1) _ _
        (matMul_mem_degGe (a := 0) (b := 1) _ _ (hz _) hW12) hAq a j'
    · simp only [unA, fromBlocks_apply₂₁, Matrix.zero_apply, sub_zero, Matrix.neg_apply]
      refine neg_mem ?_
      exact matMul_mem_degGe (a := 2) (b := 0) _ _
        (matMul_mem_degGe (a := 1) (b := 1) _ _ hAq hW21) (hz _) i' b
    · simp only [unA, fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]
      have e3 : (1 + W11 fr).det * Aq n d i' j' - Aq n d i' j' = (dq fr - 1) * Aq n d i' j' := by
        rw [dq]
        ring
      rw [e3]
      exact mul_mem_degGe hd (hAq _ _)
  · rw [hp.B_apply']
    simp only [bwdY, psiY]
    generalize eR j = x
    generalize eC i = y
    rcases x with a | j' <;> rcases y with b | i'
    · simp only [unB, fromBlocks_apply₁₁, Matrix.add_apply]
      have e3 : (1 : Matrix (Fin r) (Fin r) (QN n d)) a b + W11 fr a b -
          C ((1 : Matrix (Fin r) (Fin r) ℂ) a b) - W11 fr a b = 0 := by
        by_cases hab : a = b
        · subst hab
          simp
        · simp [Matrix.one_apply_ne hab]
      rw [e3]
      exact zero_mem _
    · simp only [unB, fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, C_0,
        sub_zero]
      have e3 : (1 + W11 fr).det * W12 fr a i' - W12 fr a i' = (dq fr - 1) * W12 fr a i' := by
        rw [dq]
        ring
      rw [e3]
      exact mul_mem_degGe hd (hW12 _ _)
    · simp only [unB, fromBlocks_apply₂₁, Matrix.zero_apply, C_0, sub_zero, sub_self]
      exact zero_mem _
    · simp only [unB, fromBlocks_apply₂₂, Matrix.add_apply, Matrix.zero_apply, C_0, sub_zero,
        add_sub_cancel_left]
      exact matMul_mem_degGe (a := 1) (b := 1) _ _
        (matMul_mem_degGe (a := 1) (b := 0) _ _ hW21 (hz _)) hW12 j' i'
  · have e2 : bwdY eR eC fr (.c .Bp) - C (p (.c .Bp)) - psiY eR eC fr (.c .Bp) = 0 := by
      simp only [bwdY, psiY, hp.bp, C_0]
      ring
    rw [e2]
    exact zero_mem _

omit hp in
/-- Each coordinate substitution `psiY v` is a homogeneous polynomial of degree `1`. -/
theorem psiY_homogeneous (v : YCoord s) : (psiY eR eC fr v).IsHomogeneous 1 := by
  have hX : ∀ u : YCoord n ⊕ Fin d, (C (epsC eR eC) * X u : QN n d).IsHomogeneous 1 := fun u => by
    have := (isHomogeneous_C (YCoord n ⊕ Fin d) (epsC eR eC)).mul (isHomogeneous_X ℂ u)
    rwa [zero_add] at this
  rcases v with _ | (⟨i, j⟩ | ⟨j, i⟩ | _)
  · exact hX _
  · simp only [psiY]
    rcases eC i with a | i' <;> rcases eR j with b | j'
    · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_X ℂ _
  · simp only [psiY]
    rcases eR j with a | j' <;> rcases eC i with b | i' <;> exact isHomogeneous_X ℂ _
  · exact hX _

omit hp in
/-- `psi` sends the coordinate `X v` to `psiY v`. -/
theorem psi_X (v : YCoord s) : psi eR eC fr (X v) = psiY eR eC fr v := by simp [psi]

/-- `psi` maps the tangent cone ideal of `Y_s` at `p` into that of `Y_n × ℂ^d` at `0`. -/
theorem BasePt.psi_mem (f : PS s) (hf : f ∈ tcAt (Yideal s) p) :
    psi eR eC fr f ∈ tangentConeIdeal (YLideal n d) := by
  refine tangentCone_map_mem ((bwd eR eC fr).comp (Window.transl (-p))) (psi eR eC fr)
    (YLideal n d) ((Yideal s).map (Window.transl p))
    (fun v => by rw [psi_X]; exact psiY_homogeneous fr v)
    (hp.bwd_sub_psi fr) (dq fr) ?_ ?_ f hf
  · have h := constantCoeff_of_mem_degGe_one (dq_sub_one (n := n) fr)
    rw [_root_.map_sub, _root_.map_one, sub_eq_zero] at h
    rw [h]
    exact one_ne_zero
  · intro g hg
    have hsurj : Function.Surjective
        (Window.transl p : MvPolynomial (YCoord s) ℂ →ₐ[ℂ] MvPolynomial (YCoord s) ℂ) :=
      fun f => ⟨_, transl_transl_neg p f⟩
    obtain ⟨f', hf', rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).1 hg
    have h1 : Window.transl (-p) (Window.transl p f') = f' := by
      have := transl_transl_neg (-p) f'
      rwa [neg_neg] at this
    rw [AlgHom.comp_apply, h1]
    apply mem_map_rename_inl_vanishing (Yset n)
    intro z' hz' w
    rw [_root_.map_mul]
    by_cases hδ : eval (Sum.elim z' w) (dq fr) = 0
    · rw [hδ, zero_mul]
    · have h2 := bwd_mem eR eC fr hz' w hδ
      rw [bwd, eval_aeval', (mem_Yideal_iff f').1 hf' _ h2, mul_zero]

/-! ## The comparison -/

omit hp in
theorem psi_phi (v : YCoord n ⊕ Fin d) : psi eR eC fr (phi eR eC fr (X v)) = X v := by
  have hε := epsC_mul_self eR eC
  have hC : (C (epsC eR eC) * C (epsC eR eC) : QN n d) = 1 := by
    rw [← C_mul, hε, C_1]
  rcases v with c | q
  · have e : phi eR eC fr (X (Sum.inl c)) = phiY eR eC c := by simp [phi]
    rw [e]
    rcases c with _ | (⟨i, j⟩ | ⟨j, i⟩ | _)
    · simp only [phiY, _root_.map_mul, algHom_C, algebraMap_eq,psi_X, psiY, apq]
      rw [← mul_assoc, hC, one_mul]
    · simp [phiY, Nb, psi_X, psiY, Aq]
    · simp [phiY, Mb, psi_X, psiY, Sq]
    · simp only [phiY, _root_.map_mul, algHom_C, algebraMap_eq,psi_X, psiY, bpq]
      rw [← mul_assoc, hC, one_mul]
  · obtain ⟨x, rfl⟩ := fr.surjective q
    have e : phi eR eC fr (X (Sum.inr (fr x))) = phiF eR eC x := by simp [phi]
    rw [e]
    rcases x with ⟨a, b⟩ | ⟨a, i⟩ | ⟨i, a⟩
    · simp [phiF, Mb, psi_X, psiY, W11]
    · simp [phiF, Mb, psi_X, psiY, W12]
    · simp [phiF, Mb, psi_X, psiY, W21]

/-- The coordinates of `A` outside the block `22` lie in the tangent cone ideal at `p`. -/
theorem BasePt.bad_mem (x y : Fin r ⊕ Fin n) (hxy : x.isLeft ∨ y.isLeft) :
    Nb eR eC x y ∈ tcAt (Yideal s) p := by
  have hd := hp.dlt_sub_one
  have hNT : ∀ x y, ((Nb eR eC).map (Tr p)) x y ∈ (degGe 1 : Ideal (PS s)) := fun x y => by
    rw [hp.Nb_T]
    exact Nb_mem _ _
  have hz : ∀ {k l : Type} (Z : Matrix k l (PS s)) (i : k) (j : l),
      Z i j ∈ (degGe 0 : Ideal (PS s)) := fun _ _ _ => mem_degGe_zero _
  have hY : ∀ z ∈ Yset s, IsY (epsC eR eC * z .ap)
      (fromBlocks (blkA eR eC z).toBlocks₁₁ (blkA eR eC z).toBlocks₁₂ (blkA eR eC z).toBlocks₂₁
        (blkA eR eC z).toBlocks₂₂)
      (fromBlocks (blkB eR eC z).toBlocks₁₁ (blkB eR eC z).toBlocks₁₂ (blkB eR eC z).toBlocks₂₁
        (blkB eR eC z).toBlocks₂₂) (epsC eR eC * z (.c .Bp)) := by
    intro z hz
    rw [fromBlocks_toBlocks, fromBlocks_toBlocks]
    exact (mem_Yset_iff_isY_blk eR eC z).1 hz
  -- the three polynomials
  have key : ∀ (f₀ : PS s), f₀ ∈ Yideal s → Tr p f₀ - Nb eR eC x y ∈ (degGe 2 : Ideal (PS s)) →
      Nb eR eC x y ∈ tcAt (Yideal s) p := fun f₀ hf₀ h =>
    X_mem_tangentConeIdeal _ _ (Window.transl p f₀) (Ideal.mem_map_of_mem _ hf₀) h
  rcases x with a | i <;> rcases y with b | j
  · -- block 11
    refine key (bad11 (C (epsC eR eC) * X .ap * (C (epsC eR eC) * X (.c .Bp))) (Nb eR eC)
      (Mb eR eC) a b) ?_ ?_
    · rw [mem_Yideal_iff]
      intro z hz
      have h1 := congrFun (congrFun (bad11_map (eval z)
        (C (epsC eR eC) * X .ap * (C (epsC eR eC) * X (.c .Bp))) (Nb eR eC) (Mb eR eC)) a) b
      rw [Nb_map_eval, Mb_map_eval] at h1
      have h2 := congrFun (congrFun (hY z hz).bad.2.2 a) b
      rw [Matrix.map_apply] at h1
      rw [h1]
      simpa [bad11] using h2
    · have h1 := congrFun (congrFun (bad11_map (Tr p)
        (C (epsC eR eC) * X .ap * (C (epsC eR eC) * X (.c .Bp))) (Nb eR eC) (Mb eR eC)) a) b
      rw [Matrix.map_apply] at h1
      rw [h1, hp.Nb_T]
      simp only [bad11, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hp.det_T]
      have hab : Tr p (C (epsC eR eC) * X .ap * (C (epsC eR eC) * X (.c .Bp))) ∈
          (degGe 2 : Ideal (PS s)) := by
        simp only [_root_.map_mul, Tr_C, Tr_X, hp.ap, hp.bp, C_0, add_zero]
        exact mul_mem_degGe (Ideal.mul_mem_left _ _ (X_mem_degGe_one _))
          (Ideal.mul_mem_left _ _ (X_mem_degGe_one _))
      have h3 : ((Tr p (C (epsC eR eC) * X .ap * (C (epsC eR eC) * X (.c .Bp))) •
          (1 : Matrix (Fin r) (Fin r) (PS s)) +
          (Nb eR eC).toBlocks₁₂ * ((Mb eR eC).map (Tr p)).toBlocks₂₁) *
            ((Mb eR eC).map (Tr p)).toBlocks₁₁.adjugate) a b ∈ (degGe 2 : Ideal (PS s)) := by
        refine matMul_mem_degGe (a := 2) (b := 0) _ _ (fun i j => ?_) (hz _) a b
        rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact add_mem (Ideal.mul_mem_right _ _ hab)
          (matMul_mem_degGe (a := 1) (b := 1) _ _ (fun _ _ => Nb_mem _ _) hp.M21_mem i j)
      have h4 := add_mem (mul_mem_degGe hd (Nb_mem (eR := eR) (eC := eC) (Sum.inl a) (Sum.inl b)))
        h3
      have e : Tr p (dlt eR eC) * (Nb eR eC).toBlocks₁₁ a b +
          ((Tr p (C (epsC eR eC) * X .ap * (C (epsC eR eC) * X (.c .Bp))) •
            (1 : Matrix (Fin r) (Fin r) (PS s)) +
            (Nb eR eC).toBlocks₁₂ * ((Mb eR eC).map (Tr p)).toBlocks₂₁) *
              ((Mb eR eC).map (Tr p)).toBlocks₁₁.adjugate) a b - Nb eR eC (Sum.inl a) (Sum.inl b) =
          (Tr p (dlt eR eC) - 1) * Nb eR eC (Sum.inl a) (Sum.inl b) +
          ((Tr p (C (epsC eR eC) * X .ap * (C (epsC eR eC) * X (.c .Bp))) •
            (1 : Matrix (Fin r) (Fin r) (PS s)) +
            (Nb eR eC).toBlocks₁₂ * ((Mb eR eC).map (Tr p)).toBlocks₂₁) *
              ((Mb eR eC).map (Tr p)).toBlocks₁₁.adjugate) a b := by
        have : (Nb eR eC).toBlocks₁₁ a b = Nb eR eC (Sum.inl a) (Sum.inl b) := rfl
        rw [this]
        ring
      rw [e]
      exact h4
  · -- block 12
    refine key (bad12 (Nb eR eC) (Mb eR eC) a j) ?_ ?_
    · rw [mem_Yideal_iff]
      intro z hz
      have h1 := congrFun (congrFun (bad12_map (eval z) (Nb eR eC) (Mb eR eC)) a) j
      rw [Nb_map_eval, Mb_map_eval] at h1
      have h2 := congrFun (congrFun (hY z hz).bad.2.1 a) j
      rw [Matrix.map_apply] at h1
      rw [h1]
      simpa [bad12] using h2
    · have h1 := congrFun (congrFun (bad12_map (Tr p) (Nb eR eC) (Mb eR eC)) a) j
      rw [Matrix.map_apply] at h1
      rw [h1, hp.Nb_T]
      simp only [bad12, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hp.det_T]
      have h3 : (((Mb eR eC).map (Tr p)).toBlocks₁₁.adjugate *
          ((Mb eR eC).map (Tr p)).toBlocks₁₂ * (Nb eR eC).toBlocks₂₂) a j ∈
          (degGe 2 : Ideal (PS s)) :=
        matMul_mem_degGe (a := 1) (b := 1) _ _
          (matMul_mem_degGe (a := 0) (b := 1) _ _ (hz _) hp.M12_mem) (fun _ _ => Nb_mem _ _) a j
      have h4 := add_mem (mul_mem_degGe hd (Nb_mem (eR := eR) (eC := eC) (Sum.inl a) (Sum.inr j)))
        h3
      have e : Tr p (dlt eR eC) * (Nb eR eC).toBlocks₁₂ a j +
          (((Mb eR eC).map (Tr p)).toBlocks₁₁.adjugate *
            ((Mb eR eC).map (Tr p)).toBlocks₁₂ * (Nb eR eC).toBlocks₂₂) a j -
            Nb eR eC (Sum.inl a) (Sum.inr j) =
          (Tr p (dlt eR eC) - 1) * Nb eR eC (Sum.inl a) (Sum.inr j) +
          (((Mb eR eC).map (Tr p)).toBlocks₁₁.adjugate *
            ((Mb eR eC).map (Tr p)).toBlocks₁₂ * (Nb eR eC).toBlocks₂₂) a j := by
        have : (Nb eR eC).toBlocks₁₂ a j = Nb eR eC (Sum.inl a) (Sum.inr j) := rfl
        rw [this]
        ring
      rw [e]
      exact h4
  · -- block 21
    refine key (bad21 (Nb eR eC) (Mb eR eC) i b) ?_ ?_
    · rw [mem_Yideal_iff]
      intro z hz
      have h1 := congrFun (congrFun (bad21_map (eval z) (Nb eR eC) (Mb eR eC)) i) b
      rw [Nb_map_eval, Mb_map_eval] at h1
      have h2 := congrFun (congrFun (hY z hz).bad.1 i) b
      rw [Matrix.map_apply] at h1
      rw [h1]
      simpa [bad21] using h2
    · have h1 := congrFun (congrFun (bad21_map (Tr p) (Nb eR eC) (Mb eR eC)) i) b
      rw [Matrix.map_apply] at h1
      rw [h1, hp.Nb_T]
      simp only [bad21, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hp.det_T]
      have h3 : ((Nb eR eC).toBlocks₂₂ * ((Mb eR eC).map (Tr p)).toBlocks₂₁ *
          ((Mb eR eC).map (Tr p)).toBlocks₁₁.adjugate) i b ∈ (degGe 2 : Ideal (PS s)) :=
        matMul_mem_degGe (a := 2) (b := 0) _ _
          (matMul_mem_degGe (a := 1) (b := 1) _ _ (fun _ _ => Nb_mem _ _) hp.M21_mem) (hz _) i b
      have h4 := add_mem (mul_mem_degGe hd (Nb_mem (eR := eR) (eC := eC) (Sum.inr i) (Sum.inl b)))
        h3
      have e : Tr p (dlt eR eC) * (Nb eR eC).toBlocks₂₁ i b +
          ((Nb eR eC).toBlocks₂₂ * ((Mb eR eC).map (Tr p)).toBlocks₂₁ *
            ((Mb eR eC).map (Tr p)).toBlocks₁₁.adjugate) i b - Nb eR eC (Sum.inr i) (Sum.inl b) =
          (Tr p (dlt eR eC) - 1) * Nb eR eC (Sum.inr i) (Sum.inl b) +
          ((Nb eR eC).toBlocks₂₂ * ((Mb eR eC).map (Tr p)).toBlocks₂₁ *
            ((Mb eR eC).map (Tr p)).toBlocks₁₁.adjugate) i b := by
        have : (Nb eR eC).toBlocks₂₁ i b = Nb eR eC (Sum.inr i) (Sum.inl b) := rfl
        rw [this]
        ring
      rw [e]
      exact h4
  · simp at hxy

/-- `1 - phi psi` maps the coordinates into the tangent cone ideal at `p`. -/
theorem BasePt.sub_phi_psi (v : YCoord s) :
    X v - phi eR eC fr (psi eR eC fr (X v)) ∈ tcAt (Yideal s) p := by
  have hε := epsC_mul_self eR eC
  have hC : (C (epsC eR eC) * C (epsC eR eC) : PS s) = 1 := by
    rw [← C_mul, hε, C_1]
  have h0 : ∀ u : YCoord s, phi eR eC fr (psi eR eC fr (X u)) = X u →
      X u - phi eR eC fr (psi eR eC fr (X u)) ∈ tcAt (Yideal s) p := fun u h => by
    rw [h, sub_self]
    exact zero_mem _
  rw [psi_X]
  rcases v with _ | (⟨i, j⟩ | ⟨j, i⟩ | _)
  · rw [← psi_X]
    apply h0
    rw [psi_X]
    simp only [psiY, apq, _root_.map_mul, algHom_C, algebraMap_eq,phi, aeval_X, Sum.elim_inl, phiY]
    rw [← mul_assoc, hC, one_mul]
  · simp only [psiY]
    have hN : Nb eR eC (eC i) (eR j) = X (.c (.A i j)) := by simp [Nb]
    rcases hx : eC i with a | i' <;> rcases hy : eR j with b | j'
    · simp only [fromBlocks_apply₁₁, Matrix.zero_apply, _root_.map_zero, sub_zero]
      rw [← hN, hx, hy]
      exact hp.bad_mem _ _ (Or.inl rfl)
    · simp only [fromBlocks_apply₁₂, Matrix.zero_apply, _root_.map_zero, sub_zero]
      rw [← hN, hx, hy]
      exact hp.bad_mem _ _ (Or.inl rfl)
    · simp only [fromBlocks_apply₂₁, Matrix.zero_apply, _root_.map_zero, sub_zero]
      rw [← hN, hx, hy]
      exact hp.bad_mem _ _ (Or.inr rfl)
    · have e : phi eR eC fr ((fromBlocks 0 0 0 (Aq n d) :
          Matrix (Fin r ⊕ Fin n) (Fin r ⊕ Fin n) (QN n d)) (Sum.inr i') (Sum.inr j')) =
          X (.c (.A i j)) := by
        simp only [fromBlocks_apply₂₂, Aq, phi, aeval_X, Sum.elim_inl, phiY]
        rw [← hN, hx, hy]
      rw [e, sub_self]
      exact zero_mem _
  · simp only [psiY]
    have hM : Mb eR eC (eR j) (eC i) = X (.c (.B j i)) := by simp [Mb]
    have e : phi eR eC fr ((fromBlocks (W11 fr) (W12 fr) (W21 fr) (Sq n d)) (eR j) (eC i)) =
        X (.c (.B j i)) := by
      rw [← hM]
      rcases eR j with a | j' <;> rcases eC i with b | i'
      · simp [W11, phi, phiF]
      · simp [W12, phi, phiF]
      · simp [W21, phi, phiF]
      · simp [Sq, phi, phiY]
    rw [e, sub_self]
    exact zero_mem _
  · rw [← psi_X]
    apply h0
    rw [psi_X]
    simp only [psiY, bpq, _root_.map_mul, algHom_C, algebraMap_eq,phi, aeval_X, Sum.elim_inl, phiY]
    rw [← mul_assoc, hC, one_mul]

/- Proof (source). `ktt_tangent_cones_note.tex`, proof of Theorem 2.3:

If $\varrho\ge1$, apply
Lemma~\ref{lem:schur} with $\mathsf R$, $\mathsf C$: the point $y_T$ has
$\det B_{11}=\pm1$, and its image is $(0,B_{11},0,0)$ with $0\in\CC^{2n^2+2}$, because
$A=0$, $a_p=b_p=0$ and $B_{12},B_{21},B_{22}$ vanish. [...] For $n\ge2$ it lies in $Y_n$, so
$y_T\in Y_s$ and
$(Y_s,y_T)\cong(Y_n,0)\times(\GL_\varrho,B_{11})\times(\CC^{2\varrho n},0)$.

`ktt_tangent_cones_note.tex` passes from the isomorphism of germs to the tangent cones without a
statement. The Lean proof does not use germs or localizations. It composes the map of Lemma 2.2
and its inverse with elements of the torus of $Y_n$ and a change of the free coordinates, so that
both become
polynomial maps `fwd`, `bwd` (`IsY.schur`, `IsY.unschur`), with $\delta\cdot\mathrm{fwd}^*$
mapping the ideal of $Y_n \times \CC^d$ into the ideal of $Y_s$ and $\delta'\cdot\mathrm{bwd}^*$
the other way. By `tangentCone_map_mem` their linear parts `phi`, `psi` at the two points map
tangent cone ideal into tangent cone ideal. These are substitutions of coordinates with
`psi phi = 1`, and `1 - phi psi` is zero on all coordinates except those of $A_{11}$,
$A_{12}$, $A_{21}$, which lie in the tangent cone ideal by the equations
$\delta A_{21} = -A_{22}B_{21}\operatorname{adj}B_{11}$,
$\delta A_{12} = -\operatorname{adj}(B_{11})B_{12}A_{22}$,
$\delta A_{11} = -(a_pb_p + A_{12}B_{21})\operatorname{adj}B_{11}$ of $Y_s$ (`IsY.bad`). -/
/-- **The tangent cone of `Y_s` at `p`.** For `n ≥ 2` and a base point `p`, the tangent cone
ideal `tcAt (Yideal s) p` is the preimage under the substitution `psi` of the tangent cone ideal of
`Y_n × ℂ^d` at `0`, and `psi` is surjective. Here `d = r² + 2 r n` is the number of entries of
`B₁₁`, `B₁₂`, `B₂₁`. -/
theorem BasePt.schurTC_comap (hn : 2 ≤ n) :
    tcAt (Yideal s) p = (tangentConeIdeal (YLideal n d)).comap (psi eR eC fr) ∧
      Function.Surjective (psi eR eC fr) :=
  eq_comap_of_maps _ _ (psi eR eC fr) (phi eR eC fr) (hp.psi_mem fr) (hp.phi_mem fr hn)
    (psi_phi fr) (hp.sub_phi_psi fr)

end

end

end KTT

end UnionCorr
