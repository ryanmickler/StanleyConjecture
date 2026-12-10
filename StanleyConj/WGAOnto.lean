import StanleyConj.WGAGraded

/-!
# Proposition 3.2 of the algebraic window germ note: `Λ` maps `T ⊕ Nm_PQ` onto `𝔈`

Proves Proposition 3.2 (`prop:onto`) of `window_germ_algebraic.tex` (version of 8 December 2026,
ours, unpublished, called the note below; lines 415–460). The statement is `DerivativeOnto` of
`WGADefs.lean`. This file proves it from
Lemma 3.1 (`TangentChart`), from the construction of `s` in Step 2 (`PathLift`) and from the
identity of characters `BorderCharIdentity`, which are proved in other files:
`derivativeOnto_of`.

The sections follow the proof of the note. The notation is that of `WGADefs.lean`: in
particular `Q_A = qChar A = Σ_{b ∈ A} e^{d(b)}` for a set `A` of cells, `conj` is the involution
`e^w ↦ e^{-w}` of characters, `u = e^{ε₁}`, `v = e^{ε₂}`, and `E_x`, `E_y`, `B^∂` are
`exCells μ .x`, `exCells μ .y`, `bdCells μ`.

* The matrices `X_1`, `Y_1`, `X_T`, `Y_T`, `P̃_T`, `Q̃_T` all have the entries
  `[k = step d c]`, on different sets of cells (`shiftMat`). The products with such a matrix are
  `mul_shift`, `shift_mul`, `shift_mul_shift`. They give `[X_1, Y_1] = 0`, `[X_T, Y_T] = 0`
  and `ℰ(p) = 0` (`ptRel`).
* `Lam_mem_eSpace`: the image of `Λ` lies in `𝔈` (Lemma 2.1 of the note).
* `lamRange_eq_top`: Step 1.
* `eSpace_le_map`: Step 2.
* `isWtMap_Lam`: `Λ` is homogeneous.
* `derivativeOnto_of`: the kernel.
-/

open MvPolynomial

namespace UnionCorr

namespace WGA

namespace Onto

open Window

noncomputable section

/-! ## Cells -/

theorem step_comm (c : ℕ × ℕ) : step .x (step .y c) = step .y (step .x c) := rfl

theorem step_injective (d : Dir) : Function.Injective (step d) := by
  rintro ⟨r, c⟩ ⟨r', c'⟩ h
  cases d <;> simp only [step, Prod.mk.injEq] at h <;> simp only [Prod.mk.injEq] <;> omega

/-- A Young diagram that contains `xc` or `yc` contains `c`. -/
theorem mem_of_step (μ : YoungDiagram) (d : Dir) {c : ℕ × ℕ} (h : step d c ∈ μ.cells) :
    c ∈ μ.cells := by
  obtain ⟨r, s⟩ := c
  rw [YoungDiagram.mem_cells] at h ⊢
  cases d
  · exact μ.up_left_mem le_rfl (Nat.le_succ s) h
  · exact μ.up_left_mem (Nat.le_succ r) le_rfl h

/-- The degree of the cell `step d c` is `d(c) + ε₁` for `d = .x` and `d(c) + ε₂` for `d = .y`. -/
theorem cellWt_step (d : Dir) (c : ℕ × ℕ) : cellWt (step d c) = cellWt c + dirWt d := by
  cases d
  · simp only [step, cellWt, dirWt, Nat.cast_add, Nat.cast_one, Finsupp.single_add]
    abel
  · simp only [step, cellWt, dirWt, Nat.cast_add, Nat.cast_one, Finsupp.single_add]
    abel

/-! ## Matrices with the entries `[k = step d c]` -/

/-- The matrix with rows indexed by the cells of `A` and columns by the cells of `B` whose entry
`(k, c)` is `1` if `k = step d c` and `0` otherwise. The matrices `X_1`, `Y_1` (`mat0`), `X_T`,
`Y_T` (`skewMat`) and `P̃_T`, `Q̃_T` (`ptMat`) are of this form. The name is ours. -/
def shiftMat (A B : Finset (ℕ × ℕ)) (d : Dir) : Matrix {c // c ∈ A} {c // c ∈ B} ℂ :=
  fun k c => if k.1 = step d c.1 then 1 else 0

theorem mat0_eq (μ : YoungDiagram) (d : Dir) : mat0 μ d = shiftMat μ.cells μ.cells d := by
  ext b c
  unfold mat0 mulMat shiftMat
  by_cases h : step d c.1 ∈ μ.cells
  · rw [dif_neg (not_not.2 h)]
  · have hb : b.1 ≠ step d c.1 := fun e => h (e ▸ b.2)
    rw [dif_pos h, if_neg hb]

theorem skewMat_eq (μ lam : YoungDiagram) (d : Dir) :
    skewMat μ lam d = shiftMat (lam.cells \ μ.cells) (lam.cells \ μ.cells) d := rfl

theorem ptMat_eq (μ lam : YoungDiagram) (d : Dir) :
    ptMat μ lam d = shiftMat (lam.cells \ μ.cells) μ.cells d := rfl

/-- The column `c` of `M · shiftMat` is the column `step d c` of `M`, or `0`. -/
theorem mul_shift {α : Type*} {A B : Finset (ℕ × ℕ)} (d : Dir) (M : Matrix α {c // c ∈ A} ℂ)
    (k : α) (c : {c // c ∈ B}) :
    (M * shiftMat A B d) k c = if h : step d c.1 ∈ A then M k ⟨step d c.1, h⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨step d c.1, h⟩]
    · simp [shiftMat]
    · intro j _ hj
      have hj' : j.1 ≠ step d c.1 := fun e => hj (Subtype.ext e)
      simp [shiftMat, hj']
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · apply Finset.sum_eq_zero
    intro j _
    have hj' : j.1 ≠ step d c.1 := fun e => h (e ▸ j.2)
    simp [shiftMat, hj']

/-- The row `step d j` of `shiftMat · M` is the row `j` of `M`. -/
theorem shift_mul {γ : Type*} {A B : Finset (ℕ × ℕ)} (d : Dir) (M : Matrix {c // c ∈ B} γ ℂ)
    (k : {c // c ∈ A}) (j : {c // c ∈ B}) (hk : k.1 = step d j.1) (c : γ) :
    (shiftMat A B d * M) k c = M j c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [shiftMat, hk]
  · intro j' _ hj
    have hj' : k.1 ≠ step d j'.1 := fun e => hj (Subtype.ext (step_injective d (e.symm.trans hk)))
    simp [shiftMat, hj']
  · intro hn
    exact absurd (Finset.mem_univ _) hn

/-- The product `shiftMat A B d · shiftMat B C e` has the entry `1` at `(k, c)` when
`step e c ∈ B` and `k = step d (step e c)`, and `0` otherwise. -/
theorem shift_mul_shift {A B C : Finset (ℕ × ℕ)} (d e : Dir) (k : {c // c ∈ A})
    (c : {c // c ∈ C}) :
    (shiftMat A B d * shiftMat B C e) k c =
      if step e c.1 ∈ B ∧ k.1 = step d (step e c.1) then 1 else 0 := by
  rw [mul_shift]
  by_cases h : step e c.1 ∈ B
  · rw [dif_pos h]
    simp [shiftMat, h]
  · rw [dif_neg h, if_neg fun h' => h h'.1]

/-- A product whose right factor has the column `c` equal to `0`. -/
theorem mul_col_zero {α β γ : Type*} [Fintype β] (M : Matrix α β ℂ) (N : Matrix β γ ℂ) (k : α)
    (c : γ) (h : ∀ j, N j c = 0) : (M * N) k c = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [h j, mul_zero]

/-- The matrices `X_1 = X_μ(0)` and `Y_1 = Y_μ(0)` of the monomial point of the chart of `μ`
commute: `X_1 Y_1 = Y_1 X_1`. -/
theorem mat0_comm (μ : YoungDiagram) : mat0 μ .x * mat0 μ .y = mat0 μ .y * mat0 μ .x := by
  ext k c
  rw [mat0_eq, mat0_eq, shift_mul_shift, shift_mul_shift]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨_, hk⟩
    exact ⟨mem_of_step μ .y (by rw [← step_comm, ← hk]; exact k.2), hk⟩
  · rintro ⟨_, hk⟩
    exact ⟨mem_of_step μ .x (by rw [step_comm, ← hk]; exact k.2), hk⟩

/-- A cell `step d c` with `c ∉ μ` and `step e (step d c) ∈ λ` is a cell of `λ/μ`. -/
theorem skew_step_mem (μ lam : YoungDiagram) (d e : Dir) {c : ℕ × ℕ} (hc : c ∉ μ.cells)
    (h : step e (step d c) ∈ lam.cells) : step d c ∈ lam.cells \ μ.cells :=
  Finset.mem_sdiff.2 ⟨mem_of_step lam e h, fun h' => hc (mem_of_step μ d h')⟩

/-- The matrices `X_T`, `Y_T` of multiplication by `x` and `y` on `ℂ^S`, `S` the boxes of `λ/μ`,
commute: `X_T Y_T = Y_T X_T`. -/
theorem skewMat_comm (μ lam : YoungDiagram) :
    skewMat μ lam .x * skewMat μ lam .y = skewMat μ lam .y * skewMat μ lam .x := by
  ext k c
  rw [skewMat_eq, skewMat_eq, shift_mul_shift, shift_mul_shift]
  have hc := (Finset.mem_sdiff.1 c.2).2
  have hk := (Finset.mem_sdiff.1 k.2).1
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨_, h⟩
    exact ⟨skew_step_mem μ lam .x .y hc (by rw [← step_comm, ← h]; exact hk), h⟩
  · rintro ⟨_, h⟩
    exact ⟨skew_step_mem μ lam .y .x hc (by rw [step_comm, ← h]; exact hk), h⟩

/-- `ℰ(p) = 0` (note line 239): `X_T Q̃_T + P̃_T Y_1 = Y_T P̃_T + Q̃_T X_1`. Both sides have the
entry `(k, c)` equal to `1` if `k = xyc` and to `0` otherwise. -/
theorem ptRel (μ lam : YoungDiagram) :
    skewMat μ lam .x * ptMat μ lam .y + ptMat μ lam .x * mat0 μ .y =
      skewMat μ lam .y * ptMat μ lam .x + ptMat μ lam .y * mat0 μ .x := by
  ext k c
  rw [Matrix.add_apply, Matrix.add_apply, mat0_eq, mat0_eq, skewMat_eq, skewMat_eq, ptMat_eq,
    ptMat_eq, shift_mul_shift, shift_mul_shift, shift_mul_shift, shift_mul_shift]
  have hk := (Finset.mem_sdiff.1 k.2).1
  by_cases h : k.1 = step .x (step .y c.1)
  · have h' : k.1 = step .y (step .x c.1) := h
    have hy : step .y c.1 ∈ lam.cells := mem_of_step lam .x (h ▸ hk)
    have hx : step .x c.1 ∈ lam.cells := mem_of_step lam .y (h' ▸ hk)
    by_cases hym : step .y c.1 ∈ μ.cells <;> by_cases hxm : step .x c.1 ∈ μ.cells <;>
      simp [Finset.mem_sdiff, hy, hx, hym, hxm, ← h, ← h']
  · have h' : ¬ k.1 = step .y (step .x c.1) := h
    simp [h, h']

/-! ## The image of `Λ` lies in `𝔈` -/

/-- The entry `(i, c)` of `tanMat μ d z` (the matrix `a` of the tangent vector `z` of `𝔸_μ` for
`.x`, `b` for `.y`) is the coordinate `z^d_{i,c}` when `step d c ∉ B_μ`, and `0` otherwise. -/
theorem tanMat_apply (μ : YoungDiagram) (d : Dir) (z : ChartVar μ → ℂ) (b c : Cell μ) :
    tanMat μ d z b c = if h : step d c.1 ∉ μ.cells then z ⟨(d, b, c), h⟩ else 0 := rfl

theorem pqMat_apply (μ lam : YoungDiagram) (d : Dir) (z : PQVar μ lam → ℂ) (k : Skew μ lam)
    (c : Cell μ) :
    pqMat μ lam d z k c = if h : step d c.1 ∉ μ.cells then z ⟨(d, k, c), h⟩ else 0 := rfl

theorem tanMat_col (μ : YoungDiagram) (d : Dir) (z : ChartVar μ → ℂ) (b c : Cell μ)
    (h : step d c.1 ∈ μ.cells) : tanMat μ d z b c = 0 := by
  rw [tanMat_apply, dif_neg (not_not.2 h)]

theorem pqMat_col (μ lam : YoungDiagram) (d : Dir) (z : PQVar μ lam → ℂ) (k : Skew μ lam)
    (c : Cell μ) (h : step d c.1 ∈ μ.cells) : pqMat μ lam d z k c = 0 := by
  rw [pqMat_apply, dif_neg (not_not.2 h)]

theorem Lam_apply (μ lam : YoungDiagram) (y : TPQVar μ lam → ℂ) (k : Skew μ lam) (c : Cell μ) :
    Lam μ lam y (k, c) =
      (skewMat μ lam .x * pqMat μ lam .y (tpqSnd μ lam y) +
        pqMat μ lam .x (tpqSnd μ lam y) * mat0 μ .y -
        skewMat μ lam .y * pqMat μ lam .x (tpqSnd μ lam y) -
        pqMat μ lam .y (tpqSnd μ lam y) * mat0 μ .x +
        ptMat μ lam .x * tanMat μ .y (tpqFst μ lam y) -
        ptMat μ lam .y * tanMat μ .x (tpqFst μ lam y)) k c := rfl

/-- **Lemma 2.1 of the note at the point `p`** (lines 200–209): every value of `Λ` lies in
`𝔈`. -/
theorem Lam_mem_eSpace (μ lam : YoungDiagram) (y : TPQVar μ lam → ℂ) :
    Lam μ lam y ∈ eSpace μ lam := by
  intro k c hc
  have hy : step .y c.1 ∈ μ.cells := mem_of_step μ .x hc
  have hx : step .x c.1 ∈ μ.cells := mem_of_step μ .y hc
  rw [Lam_apply]
  simp only [Matrix.add_apply, Matrix.sub_apply]
  rw [mul_col_zero _ _ k c fun j => pqMat_col μ lam .y _ j c hy,
    mul_col_zero _ _ k c fun j => pqMat_col μ lam .x _ j c hx,
    mul_col_zero _ _ k c fun j => tanMat_col μ .y _ j c hy,
    mul_col_zero _ _ k c fun j => tanMat_col μ .x _ j c hx, mat0_eq, mat0_eq, mul_shift,
    mul_shift, dif_pos hy, dif_pos hx, pqMat_col μ lam .x _ k ⟨_, hy⟩ hc,
    pqMat_col μ lam .y _ k ⟨_, hx⟩ hc]
  ring

/-! ## Step 1 -/

/-- `d(p, q) + P̃_T b - Q̃_T a` for a tangent vector `z` of `𝔸_μ` with the matrices `(a, b)` and
arbitrary matrices `p`, `q` from `ℂ^{B_μ}` to `ℂ^S` (note, Step 1), where
`d(p, q) = X_T q - q X_1 - Y_T p + p Y_1`. -/
def lamExt (μ lam : YoungDiagram) (z : ChartVar μ → ℂ) (p q : Matrix (Skew μ lam) (Cell μ) ℂ) :
    Matrix (Skew μ lam) (Cell μ) ℂ :=
  skewMat μ lam .x * q - q * mat0 μ .x - skewMat μ lam .y * p + p * mat0 μ .y +
    ptMat μ lam .x * tanMat μ .y z - ptMat μ lam .y * tanMat μ .x z

/-- The image of the map of Step 1: the values of `lamExt` at `z ∈ T` and arbitrary `p`, `q`. -/
def lamRange (μ lam : YoungDiagram) : Submodule ℂ (Skew μ lam × Cell μ → ℂ) where
  carrier := {ρ | ∃ z ∈ tanSpace μ, ∃ p q, ∀ k c, ρ (k, c) = lamExt μ lam z p q k c}
  add_mem' := by
    rintro ρ ρ' ⟨z, hz, p, q, h⟩ ⟨z', hz', p', q', h'⟩
    refine ⟨z + z', add_mem hz hz', p + p', q + q', fun k c => ?_⟩
    rw [Pi.add_apply, h, h']
    simp only [lamExt, map_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
      Matrix.sub_apply]
    ring
  zero_mem' := ⟨0, zero_mem _, 0, 0, fun k c => by simp [lamExt]⟩
  smul_mem' := by
    rintro a ρ ⟨z, hz, p, q, h⟩
    refine ⟨a • z, Submodule.smul_mem _ a hz, a • p, a • q, fun k c => ?_⟩
    rw [Pi.smul_apply, h]
    simp only [lamExt, map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- A matrix `N` with `tr(N q) = 0` for every `q` is `0`. -/
theorem eq_zero_of_trace_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (N : Matrix α β ℂ) (h : ∀ q : Matrix β α ℂ, Matrix.trace (N * q) = 0) :
    N = 0 := by
  ext a b
  have := h (Matrix.of fun b' a' => if b' = b ∧ a' = a then 1 else 0)
  rw [Matrix.trace, Finset.sum_eq_single a] at this
  · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single b] at this
    · simpa using this
    · intro b' _ hb
      simp [hb]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · intro a' _ ha
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun b' _ => by simp [ha]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

/-- **Step 1 of the proof of Proposition 3.2** (note lines 424–439): assuming Lemma 3.1
(`TangentChart`) and `μ ≠ ∅`, the map `(a, b, p, q) ↦ d(p, q) + P̃_T b - Q̃_T a`, for `(a, b) ∈ T`
and arbitrary `p`, `q`, is onto all matrices from `ℂ^{B_μ}` to `ℂ^S`. -/
theorem lamRange_eq_top (hT : TangentChart) (μ lam : YoungDiagram) (h0 : (0, 0) ∈ μ) :
    lamRange μ lam = ⊤ := by
  by_contra hne
  obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  -- the matrix `h` of the functional `φ`
  let h : Matrix (Cell μ) (Skew μ lam) ℂ :=
    fun c k => φ (fun j => if (k, c) = j then 1 else 0)
  have key : ∀ ρ : Matrix (Skew μ lam) (Cell μ) ℂ,
      φ (fun v => ρ v.1 v.2) = Matrix.trace (h * ρ) := by
    intro ρ
    rw [LinearMap.pi_apply_eq_sum_univ φ, Fintype.sum_prod_type_right, Matrix.trace]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_eq_mul, mul_comm]
  have van : ∀ z ∈ tanSpace μ, ∀ p q, Matrix.trace (h * lamExt μ lam z p q) = 0 := by
    intro z hz p q
    rw [← key]
    exact LinearMap.mem_ker.1 (hle ⟨z, hz, p, q, fun _ _ => rfl⟩)
  -- `h X_T = X_1 h` and `h Y_T = Y_1 h`
  have hX : h * skewMat μ lam .x = mat0 μ .x * h := by
    apply sub_eq_zero.1
    apply eq_zero_of_trace_mul
    intro q
    have := van 0 (zero_mem _) 0 q
    have e : lamExt μ lam 0 0 q = skewMat μ lam .x * q - q * mat0 μ .x := by simp [lamExt]
    rw [e, Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (h * q), ← Matrix.mul_assoc, ← Matrix.trace_sub, ← Matrix.sub_mul]
      at this
    exact this
  have hY : h * skewMat μ lam .y = mat0 μ .y * h := by
    apply sub_eq_zero.1
    apply eq_zero_of_trace_mul
    intro p
    have := van 0 (zero_mem _) p 0
    have e : lamExt μ lam 0 p 0 = p * mat0 μ .y - skewMat μ lam .y * p := by
      simp [lamExt]
      abel
    rw [e, Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (h * p), ← Matrix.mul_assoc, ← Matrix.trace_sub, ← Matrix.sub_mul]
      at this
    rw [← neg_sub, Matrix.neg_mul, Matrix.trace_neg, this, neg_zero]
  have hXY : ∀ d, h * skewMat μ lam d = mat0 μ d * h := by
    intro d
    cases d
    exacts [hX, hY]
  -- the tangent vector `(a_h, b_h) = (h P̃_T, h Q̃_T)`
  let zh : ChartVar μ → ℂ := fun v => (h * ptMat μ lam v.1.1) v.1.2.1 v.1.2.2
  have htan : ∀ d, tanMat μ d zh = h * ptMat μ lam d := by
    intro d
    ext b c
    rw [tanMat_apply]
    by_cases hc : step d c.1 ∈ μ.cells
    · rw [dif_neg (not_not.2 hc), ptMat_eq, mul_shift, dif_neg]
      intro hmem
      exact (Finset.mem_sdiff.1 hmem).2 hc
    · rw [dif_pos hc]
  have hzT : zh ∈ tanSpace μ := by
    rw [tanSpace, LinearMap.mem_ker]
    show (tanMat μ .x zh * mat0 μ .y - mat0 μ .y * tanMat μ .x zh) +
      (mat0 μ .x * tanMat μ .y zh - tanMat μ .y zh * mat0 μ .x) = 0
    rw [htan, htan, ← Matrix.mul_assoc (mat0 μ .y) h, ← hY, ← Matrix.mul_assoc (mat0 μ .x) h,
      ← hX, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_sub, ← Matrix.mul_sub, ← Matrix.mul_add]
    have e : ptMat μ lam .x * mat0 μ .y - skewMat μ lam .y * ptMat μ lam .x +
        (skewMat μ lam .x * ptMat μ lam .y - ptMat μ lam .y * mat0 μ .x) = 0 := by
      have := ptRel μ lam
      rw [← sub_eq_zero] at this
      rw [← this]
      abel
    rw [e, Matrix.mul_zero]
  have hsymp : ∀ z ∈ tanSpace μ, symp μ zh z = 0 := by
    intro z hz
    have := van z hz 0 0
    have e : lamExt μ lam z 0 0 =
        ptMat μ lam .x * tanMat μ .y z - ptMat μ lam .y * tanMat μ .x z := by
      simp [lamExt]
    rw [e, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at this
    rw [symp, htan, htan]
    exact this
  have hzh0 : zh = 0 := (hT μ).2.1 zh hzT hsymp
  have hP0 : ∀ d, h * ptMat μ lam d = 0 := by
    intro d
    rw [← htan, hzh0, map_zero]
  -- the columns of `h` vanish, by induction on the distance of the cell from `(0, 0)`
  have hstep : ∀ n : ℕ, (∀ k : Skew μ lam, k.1.1 + k.1.2 = n → ∀ b, h b k = 0) →
      ∀ (d : Dir) (k' : ℕ × ℕ) (hk : step d k' ∈ lam.cells \ μ.cells), k'.1 + k'.2 = n →
        ∀ b, h b ⟨step d k', hk⟩ = 0 := by
    intro n ih d k' hk hn b
    by_cases hm : k' ∈ μ.cells
    · have := congrFun (congrFun (hP0 d) b) ⟨k', hm⟩
      rw [ptMat_eq, mul_shift, dif_pos hk] at this
      exact this
    · have hk' : k' ∈ lam.cells \ μ.cells :=
        Finset.mem_sdiff.2 ⟨mem_of_step lam d (Finset.mem_sdiff.1 hk).1, hm⟩
      have e1 : (h * skewMat μ lam d) b ⟨k', hk'⟩ = h b ⟨step d k', hk⟩ := by
        rw [skewMat_eq, mul_shift, dif_pos hk]
      have e2 : (mat0 μ d * h) b ⟨k', hk'⟩ = 0 :=
        mul_col_zero _ _ _ _ fun j => ih ⟨k', hk'⟩ hn j
      rw [← e1, hXY, e2]
  have hcol : ∀ (n : ℕ) (k : Skew μ lam), k.1.1 + k.1.2 = n → ∀ b, h b k = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk b
      exfalso
      obtain ⟨⟨r, c⟩, hkm⟩ := k
      have hr : r = 0 := by simp only at hk; omega
      have hc : c = 0 := by simp only at hk; omega
      subst hr hc
      refine (Finset.mem_sdiff.1 hkm).2 ?_
      rw [YoungDiagram.mem_cells]
      exact h0
    | succ n ih =>
      intro k hk b
      obtain ⟨⟨r, c⟩, hkm⟩ := k
      simp only at hk
      cases c with
      | succ c => exact hstep n ih .x (r, c) hkm (by simp only; omega) b
      | zero =>
        cases r with
        | zero => omega
        | succ r => exact hstep n ih .y (r, 0) hkm (by simp only; omega) b
  have hh0 : h = 0 := by
    ext b k
    exact hcol _ k rfl b
  apply hφ
  refine LinearMap.ext fun ρ => ?_
  show φ ρ = 0
  have := key (Matrix.of fun k c => ρ (k, c))
  rw [hh0, Matrix.zero_mul, Matrix.trace_zero] at this
  exact this

/-! ## Step 2 -/

/-- **Step 2 of the proof of Proposition 3.2** (note lines 441–448): assuming Lemma 3.1
(`TangentChart`), the construction of `s` (`PathLift`) and `μ ≠ ∅`, every `ρ ∈ 𝔈` is a value of
`Λ` on `T ⊕ Nm_PQ`. -/
theorem eSpace_le_map (hT : TangentChart) (hP : PathLift) (μ lam : YoungDiagram)
    (h0 : (0, 0) ∈ μ) : eSpace μ lam ≤ (tanPQ μ lam).map (Lam μ lam) := by
  intro ρ hρ
  have hmem : ρ ∈ lamRange μ lam := by
    rw [lamRange_eq_top hT μ lam h0]
    exact Submodule.mem_top
  obtain ⟨z, hz, p, q, hρe⟩ := hmem
  have hd : ∀ (k : Skew μ lam) (c : Cell μ), step .x (step .y c.1) ∈ μ.cells →
      (skewMat μ lam .x * q - q * mat0 μ .x - skewMat μ lam .y * p + p * mat0 μ .y) k c = 0 := by
    intro k c hc
    have hy : step .y c.1 ∈ μ.cells := mem_of_step μ .x hc
    have hx : step .x c.1 ∈ μ.cells := mem_of_step μ .y hc
    have := hρe k c
    rw [hρ k c hc, lamExt, Matrix.sub_apply, Matrix.add_apply,
      mul_col_zero _ _ k c fun j => tanMat_col μ .y z j c hy,
      mul_col_zero _ _ k c fun j => tanMat_col μ .x z j c hx, add_zero, sub_zero] at this
    exact this.symm
  obtain ⟨s, hs1, hs2⟩ := hP μ (Skew μ lam) (skewMat μ lam .x) (skewMat μ lam .y) p q
    (skewMat_comm μ lam) hd
  let pq : Dir → Matrix (Skew μ lam) (Cell μ) ℂ := fun d =>
    match d with
    | .x => p - (skewMat μ lam .x * s - s * mat0 μ .x)
    | .y => q - (skewMat μ lam .y * s - s * mat0 μ .y)
  let y : TPQVar μ lam → ℂ := Sum.elim z fun v => pq v.1.1 v.1.2.1 v.1.2.2
  have hfst : tpqFst μ lam y = z := rfl
  have hsnd : ∀ d, pqMat μ lam d (tpqSnd μ lam y) = pq d := by
    intro d
    ext k c
    rw [pqMat_apply]
    by_cases hc : step d c.1 ∈ μ.cells
    · rw [dif_neg (not_not.2 hc)]
      cases d
      · exact (hs1 k c hc).symm
      · exact (hs2 k c hc).symm
    · rw [dif_pos hc]
      rfl
  refine ⟨y, hz, ?_⟩
  funext ⟨k, c⟩
  rw [Lam_apply, hfst, hsnd, hsnd, hρe k c]
  refine congrFun (congrFun ?_ k) c
  show skewMat μ lam .x * (q - (skewMat μ lam .y * s - s * mat0 μ .y)) +
      (p - (skewMat μ lam .x * s - s * mat0 μ .x)) * mat0 μ .y -
      skewMat μ lam .y * (p - (skewMat μ lam .x * s - s * mat0 μ .x)) -
      (q - (skewMat μ lam .y * s - s * mat0 μ .y)) * mat0 μ .x +
      ptMat μ lam .x * tanMat μ .y z - ptMat μ lam .y * tanMat μ .x z = lamExt μ lam z p q
  have e1 : skewMat μ lam .x * skewMat μ lam .y * s = skewMat μ lam .y * skewMat μ lam .x * s := by
    rw [skewMat_comm]
  have e2 : s * mat0 μ .y * mat0 μ .x = s * mat0 μ .x * mat0 μ .y := by
    rw [Matrix.mul_assoc, ← mat0_comm, ← Matrix.mul_assoc]
  simp only [lamExt, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc]
  rw [e1, e2]
  abel

/-! ## `Λ` is homogeneous -/

/-- The nonzero entries `(k, c)` of the matrix `M` have `wb c - wa k = σ`, for degrees `wa` of the
rows and `wb` of the columns. The name is ours. -/
def MDeg {A B : Type*} (wa : A → TBasis →₀ ℤ) (wb : B → TBasis →₀ ℤ) (σ : TBasis →₀ ℤ)
    (M : Matrix A B ℂ) : Prop :=
  ∀ k c, M k c ≠ 0 → wb c - wa k = σ

/-- If `M` has the degree `σ` (for row degrees `wa` and column degrees `wb`) and `N` has the degree
`τ` (for `wb` and `wc`), then `M N` has the degree `σ + τ` (for `wa` and `wc`). -/
theorem MDeg.mul {A B C : Type*} [Fintype B] {wa : A → TBasis →₀ ℤ} {wb : B → TBasis →₀ ℤ}
    {wc : C → TBasis →₀ ℤ} {σ τ υ : TBasis →₀ ℤ} {M : Matrix A B ℂ} {N : Matrix B C ℂ}
    (hM : MDeg wa wb σ M) (hN : MDeg wb wc τ N) (hυ : σ + τ = υ) : MDeg wa wc υ (M * N) := by
  intro k c hne
  rw [Matrix.mul_apply] at hne
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [← hυ, ← hM k j (left_ne_zero_of_mul hj), ← hN j c (right_ne_zero_of_mul hj)]
  abel

/-- The sum of two matrices of the degree `σ` has the degree `σ`. -/
theorem MDeg.add {A B : Type*} {wa : A → TBasis →₀ ℤ} {wb : B → TBasis →₀ ℤ} {σ : TBasis →₀ ℤ}
    {M N : Matrix A B ℂ} (hM : MDeg wa wb σ M) (hN : MDeg wa wb σ N) : MDeg wa wb σ (M + N) := by
  intro k c hne
  by_cases h : M k c = 0
  · refine hN k c fun h' => hne ?_
    rw [Matrix.add_apply, h, h', add_zero]
  · exact hM k c h

/-- The difference of two matrices of the degree `σ` has the degree `σ`. -/
theorem MDeg.sub {A B : Type*} {wa : A → TBasis →₀ ℤ} {wb : B → TBasis →₀ ℤ} {σ : TBasis →₀ ℤ}
    {M N : Matrix A B ℂ} (hM : MDeg wa wb σ M) (hN : MDeg wa wb σ N) : MDeg wa wb σ (M - N) := by
  intro k c hne
  by_cases h : M k c = 0
  · refine hN k c fun h' => hne ?_
    rw [Matrix.sub_apply, h, h', sub_zero]
  · exact hM k c h

theorem mDeg_shift (A B : Finset (ℕ × ℕ)) (d : Dir) :
    MDeg (fun k : {c // c ∈ A} => cellWt k.1) (fun c : {c // c ∈ B} => cellWt c.1) (-dirWt d)
      (shiftMat A B d) := by
  intro k c hne
  have hk : k.1 = step d c.1 := by
    by_contra hk
    exact hne (if_neg hk)
  show cellWt c.1 - cellWt k.1 = -dirWt d
  rw [hk, cellWt_step]
  abel

/-- **`Λ` is homogeneous** (note lines 450–452): "`Λ` is homogeneous for `𝕋`, the entry `(k, c)`
of the target having the degree `ε₁ + ε₂ + d(c) - d(k)`". -/
theorem isWtMap_Lam (μ lam : YoungDiagram) :
    IsWtMap (tpqWt μ lam) (eWt μ lam) (Lam μ lam) := by
  apply isWtMap_of_single
  intro i
  set w := tpqWt μ lam i with hw
  set y : TPQVar μ lam → ℂ := Pi.single i 1 with hy
  have ha : ∀ d, MDeg (fun k : Cell μ => cellWt k.1) (fun c : Cell μ => cellWt c.1)
      (w - dirWt d) (tanMat μ d (tpqFst μ lam y)) := by
    intro d b c hne
    rw [tanMat_apply] at hne
    by_cases hc : step d c.1 ∈ μ.cells
    · exact absurd (dif_neg (not_not.2 hc)) hne
    · rw [dif_pos hc] at hne
      have hi : Sum.inl ⟨(d, b, c), hc⟩ = i := by
        by_contra hi
        exact hne (Pi.single_eq_of_ne hi 1)
      rw [hw, ← hi]
      show cellWt c.1 - cellWt b.1 = (dirWt d + cellWt c.1 - cellWt b.1) - dirWt d
      abel
  have hp : ∀ d, MDeg (fun k : Skew μ lam => cellWt k.1) (fun c : Cell μ => cellWt c.1)
      (w - dirWt d) (pqMat μ lam d (tpqSnd μ lam y)) := by
    intro d k c hne
    rw [pqMat_apply] at hne
    by_cases hc : step d c.1 ∈ μ.cells
    · exact absurd (dif_neg (not_not.2 hc)) hne
    · rw [dif_pos hc] at hne
      have hi : Sum.inr ⟨(d, k, c), hc⟩ = i := by
        by_contra hi
        exact hne (Pi.single_eq_of_ne hi 1)
      rw [hw, ← hi]
      show cellWt c.1 - cellWt k.1 = (dirWt d + cellWt c.1 - cellWt k.1) - dirWt d
      abel
  have hD : MDeg (fun k : Skew μ lam => cellWt k.1) (fun c : Cell μ => cellWt c.1)
      (w - dirWt .x - dirWt .y)
      (skewMat μ lam .x * pqMat μ lam .y (tpqSnd μ lam y) +
        pqMat μ lam .x (tpqSnd μ lam y) * mat0 μ .y -
        skewMat μ lam .y * pqMat μ lam .x (tpqSnd μ lam y) -
        pqMat μ lam .y (tpqSnd μ lam y) * mat0 μ .x +
        ptMat μ lam .x * tanMat μ .y (tpqFst μ lam y) -
        ptMat μ lam .y * tanMat μ .x (tpqFst μ lam y)) := by
    rw [mat0_eq, mat0_eq]
    refine MDeg.sub (MDeg.add (MDeg.sub (MDeg.sub (MDeg.add ?_ ?_) ?_) ?_) ?_) ?_
    · exact (mDeg_shift _ _ .x).mul (hp .y) (by abel)
    · exact (hp .x).mul (mDeg_shift _ _ .y) (by abel)
    · exact (mDeg_shift _ _ .y).mul (hp .x) (by abel)
    · exact (hp .y).mul (mDeg_shift _ _ .x) (by abel)
    · exact (mDeg_shift _ _ .x).mul (ha .y) (by abel)
    · exact (mDeg_shift _ _ .y).mul (ha .x) (by abel)
  rintro ⟨k, c⟩ hne
  by_contra hval
  apply hne
  have := hD k c hval
  show wt2 1 1 + cellWt c.1 - cellWt k.1 = w
  have e : wt2 1 1 = dirWt .x + dirWt .y := rfl
  have e' : w = (w - dirWt .x - dirWt .y) + dirWt .x + dirWt .y := by abel
  rw [e', ← this, e]
  abel

/-! ## Characters -/

/-- The involution `conj` of characters sends `e^w` to `e^{-w}`. -/
theorem conj_ex' (w : TBasis →₀ ℤ) : conj (ex w) = ex (-w) := by
  simp [conj, ex, Finsupp.mapDomain_single]

theorem ex_mul' (w w' : TBasis →₀ ℤ) : ex w * ex w' = ex (w + w') := by
  simp [ex, AddMonoidAlgebra.single_mul_single]

/-- The involution `conj` of characters commutes with finite sums. -/
theorem conj_sum' {ι : Type*} (s : Finset ι) (g : ι → Char) :
    conj (∑ i ∈ s, g i) = ∑ i ∈ s, conj (g i) :=
  map_sum (AddMonoidHom.mk' conj (AddMonoidAlgebra.mapDomain_add _)) g s

/-- The sum of the coefficients of `Q_S = Σ_{b ∈ S} e^{d(b)}` is `|S|`. -/
theorem tot_qChar (S : Finset (ℕ × ℕ)) : tot (qChar S) = S.card := by
  rw [qChar, map_sum]
  simp

/-- The sum of the coefficients of `conj(Q_S)` is `|S|`. -/
theorem tot_conj_qChar (S : Finset (ℕ × ℕ)) : tot (conj (qChar S)) = S.card := by
  rw [qChar, conj_sum', map_sum]
  simp [conj_ex']

theorem tot_tanChar (μ : YoungDiagram) : tot (tanChar μ) = 2 * μ.cells.card := by
  rw [tanChar, map_sum]
  simp [mul_comm]

/-- A sum over the two directions is `f(.x) + f(.y)`. -/
theorem sum_dir (f : Dir → Char) : ∑ d, f d = f .x + f .y := by
  rw [show (Finset.univ : Finset Dir) = {.x, .y} from by decide, Finset.sum_pair (by decide)]

/-- `Σ_{k ∈ S} Σ_{c ∈ B_μ, P(c)} e^{w + d(c) - d(k)} = e^w Q_{\{c : P(c)\}} conj(Q_S)`. -/
theorem sum_skew_cell (μ lam : YoungDiagram) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (w : TBasis →₀ ℤ) :
    ∑ k : Skew μ lam, ∑ c : Cell μ, (if P c.1 then ex (w + cellWt c.1 - cellWt k.1) else 0) =
      ex w * qChar (μ.cells.filter P) * conj (qChar (lam.cells \ μ.cells)) := by
  have hS : conj (qChar (lam.cells \ μ.cells)) = ∑ k : Skew μ lam, conj (ex (cellWt k.1)) := by
    rw [qChar, conj_sum']
    exact (Finset.sum_coe_sort _ fun b => conj (ex (cellWt b))).symm
  have hB : qChar (μ.cells.filter P) = ∑ c : Cell μ, if P c.1 then ex (cellWt c.1) else 0 := by
    rw [qChar, Finset.sum_filter]
    exact (Finset.sum_coe_sort μ.cells fun c => if P c then ex (cellWt c) else 0).symm
  rw [hS, hB, mul_assoc, Finset.sum_mul_sum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : P c.1
  · rw [if_pos h, if_pos h, conj_ex', ex_mul', ex_mul', sub_eq_add_neg, add_assoc]
  · rw [if_neg h, if_neg h, zero_mul, mul_zero]

theorem eSpace_eq (μ lam : YoungDiagram) :
    eSpace μ lam = coordSpan ((Finset.univ.filter fun v : Skew μ lam × Cell μ =>
      step .x (step .y v.2.1) ∉ μ.cells : Finset (Skew μ lam × Cell μ)) :
        Set (Skew μ lam × Cell μ)) := by
  ext ρ
  rw [mem_coordSpan]
  constructor
  · intro h v hv
    refine h v.1 v.2 ?_
    by_contra hc
    exact hv (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩))
  · intro h k c hc
    exact h (k, c) fun hmem => (Finset.mem_filter.1 (Finset.mem_coe.1 hmem)).2 hc

/-- The character of the coordinates on `𝔈` is `uv Q_{B^∂} conj(Q_S)`. -/
theorem coordChar_eSpace (μ lam : YoungDiagram) :
    coordChar (eWt μ lam) (eSpace μ lam) =
      ex (wt2 1 0) * ex (wt2 0 1) * qChar (bdCells μ) * conj (qChar (lam.cells \ μ.cells)) := by
  have e : wt2 1 0 + wt2 0 1 = wt2 1 1 := by simp [wt2]
  rw [eSpace_eq, coordChar_coordSpan, Finset.sum_filter, Fintype.sum_prod_type, ex_mul', e]
  exact sum_skew_cell μ lam (fun c => step .x (step .y c) ∉ μ.cells) (wt2 1 1)

/-- The character of the coordinates on `Nm_PQ` is `(u Q_{E_x} + v Q_{E_y}) conj(Q_S)`. -/
theorem sum_pqWt (μ lam : YoungDiagram) :
    ∑ j : PQVar μ lam, ex (pqWt μ lam j) =
      (ex (wt2 1 0) * qChar (exCells μ .x) + ex (wt2 0 1) * qChar (exCells μ .y)) *
        conj (qChar (lam.cells \ μ.cells)) := by
  have h := Finset.sum_subtype
    (p := fun v : Dir × Skew μ lam × Cell μ => step v.1 v.2.2.1 ∉ μ.cells)
    (F := inferInstanceAs (Fintype (PQVar μ lam)))
    (Finset.univ.filter fun v : Dir × Skew μ lam × Cell μ => step v.1 v.2.2.1 ∉ μ.cells)
    (fun x => by
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩)
    (fun v => ex (dirWt v.1 + cellWt v.2.2.1 - cellWt v.2.1.1))
  have hex : wt2 1 0 = dirWt .x := by simp [wt2, dirWt]
  have hey : wt2 0 1 = dirWt .y := by simp [wt2, dirWt]
  rw [show (∑ j : PQVar μ lam, ex (pqWt μ lam j)) = _ from h.symm, Finset.sum_filter,
    Fintype.sum_prod_type, sum_dir, Fintype.sum_prod_type, Fintype.sum_prod_type, add_mul, hex,
    hey]
  congr 1
  · exact sum_skew_cell μ lam (fun c => step .x c ∉ μ.cells) (dirWt .x)
  · exact sum_skew_cell μ lam (fun c => step .y c ∉ μ.cells) (dirWt .y)

/-! ## Proposition 3.2 -/

/- Proof (source). `stanley/hidden_structure_2/window_germ_algebraic.tex`, lines 415–460:

415 \begin{proposition}\label{prop:onto}
416 $\Lambda$ maps $T\oplus\mathrm{Nm}_{PQ}$ onto $\mathfrak E$. Its kernel $K$ has dimension
417 $2m+n$, and the degrees of the coordinates on $K$ are the exponents of \eqref{eq:free}.
418 \end{proposition}
419
420 \begin{proof}
421 The image lies in $\mathfrak E$ by Lemma~\ref{lem:trivial}. Put
422 $d(p,q):=X_Tq-qX_1-Y_Tp+pY_1$ for arbitrary matrices $p,q$ from $\CC^{B_\mu}$ to $\CC^S$.
423
424 \emph{Step 1: $(a,b,p,q)\mapsto d(p,q)+\Pt_Tb-\Qt_Ta$, for $(a,b)\in T$ and arbitrary $p,q$,
425 is onto all matrices from $\CC^{B_\mu}$ to $\CC^S$.} Let $h$ be a matrix from $\CC^S$ to
426 $\CC^{B_\mu}$ with $\tr(h\rho)=0$ for all $\rho$ in the image. Since
427 $\tr(h\,d(p,q))=\tr((hX_T-X_1h)q)-\tr((hY_T-Y_1h)p)$, we get $hX_T=X_1h$ and $hY_T=Y_1h$.
428 Put $a_h:=h\Pt_T$ and $b_h:=h\Qt_T$. Then $(a_h,b_h)\in\mathrm{Nm}$, and
429 \[
430   [a_h,Y_1]+[X_1,b_h]=h\big(\Pt_TY_1-Y_T\Pt_T+X_T\Qt_T-\Qt_TX_1\big)=h\,\cE(p)=0,
431 \]
432 so $(a_h,b_h)\in T$. For $(a,b)\in T$, $0=\tr(h(\Pt_Tb-\Qt_Ta))=\omega((a_h,b_h),(a,b))$. By
433 Lemma~\ref{lem:T}, $h\Pt_T=0=h\Qt_T$. So $h$ kills $e_k$ for every $k\in S$ of the form $xc$
434 or $yc$ with $c\in B_\mu$. These $e_k$ generate $\CC^S$ under $X_T$ and $Y_T$: for
435 $k=(r,c)\in S$, if row $r$ of $\mu$ is not empty then $e_k=X_T^{c-\mu_r}e_{(r,\mu_r)}$ and
436 $(r,\mu_r)=x(r,\mu_r-1)$; if it is empty and column $c$ of $\mu$ has $r_0\ge1$ cells then
437 $e_k=Y_T^{r-r_0}e_{(r_0,c)}$ and $(r_0,c)=y(r_0-1,c)$; if both are empty then
438 $e_k=X_T^cY_T^{r-\ell}e_{(\ell,0)}$ and $(\ell,0)=y(\ell-1,0)$, where $\ell\ge1$ because
439 $\mu\ne\varnothing$. Since $h$ commutes with the actions, $h=0$.
440
441 \emph{Step 2.} Let $\rho\in\mathfrak E$, and $(a,b)\in T$, $p,q$ with
442 $d(p,q)+\Pt_Tb-\Qt_Ta=\rho$. For $c\in B^\circ$: $\rho e_c=0$ and $ae_c=be_c=0$, so
443 $d(p,q)e_c=0$. Define $s$ from $\CC^{B_\mu}$ to $\CC^S$ by $se_0:=0$,
444 $se_{xc}:=X_Tse_c-pe_c$ for $xc\in B_\mu$, $se_{yc}:=Y_Tse_c-qe_c$ for $yc\in B_\mu$. It is
445 consistent, because for $c\in B^\circ$ the two values of $se_{xyc}$ differ by $d(p,q)e_c$.
446 Put $p':=p-(X_Ts-sX_1)$ and $q':=q-(Y_Ts-sY_1)$. Then $(p',q')\in\mathrm{Nm}_{PQ}$, and
447 $d(p',q')=d(p,q)$ because $d(X_Ts-sX_1,Y_Ts-sY_1)=[X_T,Y_T]s-s[X_1,Y_1]=0$. So
448 $\Lambda(a,b,p',q')=\rho$.
449
450 \emph{The kernel.} Its dimension is $2m+n(\ell+\mu_0)-n(\ell+\mu_0-1)$. $\Lambda$ is
451 homogeneous for $\TT$, the entry $(k,c)$ of the target having the degree
452 $\eo+\et+d(c)-d(k)$. So the character of the coordinates on $K$ is the character of $T$
453 plus $\big(u\,Q_{E_x}+v\,Q_{E_y}-uv\,Q_{B^\partial}\big)\conj(Q_S)$. The first is
454 \eqref{eq:chT}, which is $\sum_b(e^{U_b}+e^{-L_b})$ by (E5). For the second,
455 $(1-u)Q_\mu=\sum_{r<\ell}v^r-uQ_{E_x}$, so
456 $1-(1-u)(1-v)Q_\mu=v^\ell+uQ_{E_x}-uvQ_{E_x}$, and
457 $u(Q_{B^\partial}-Q_{E_x})=Q_{E_y}-v^{\ell-1}$, because $c\mapsto xc$ is a bijection from
458 the cells of $B^\partial\setminus E_x$ onto the cells of $E_y$ outside column $0$. The two
459 together give $u\,Q_{E_x}+v\,Q_{E_y}-uv\,Q_{B^\partial}=1-(1-u)(1-v)Q_\mu$.
460 \end{proof}

The Lean proof follows the note, with these departures.

* Line 421: `Lam_mem_eSpace` proves that the image lies in `𝔈` directly from the columns of the
  six terms of `Λ` (the argument of Lemma 2.1 at the point `p`).
* Step 1 (`lamRange_eq_top`): the matrix `h` is obtained from a nonzero linear functional that
  vanishes on the image (`Submodule.exists_le_ker_of_lt_top`). The identity `ℰ(p) = 0` is
  `ptRel`, proved entry by entry. Lines 434–439 are replaced by an induction on `r + c` for the
  cell `k = (r, c) ∈ S` (the three cases of the note are not used). The cell `k` is not `(0, 0)`,
  because `(0, 0) ∈ μ`, so `k = xk'` or `k = yk'` with `k' ∈ λ`. If `k' ∈ μ`, then
  `h e_k = 0` by `h P̃_T = 0` or `h Q̃_T = 0`. If `k' ∈ S`, then
  `h e_k = h X_T e_{k'} = X_1 h e_{k'} = 0` (or with `Y`) by induction.
* Step 2 (`eSpace_le_map`): the matrix `s` is the one of the hypothesis `PathLift`
  (lines 443–445). The hypothesis `μ ⊂ λ` is not used in this file.
* The kernel: the dimension is not computed from line 450. It is the sum of the coefficients of
  the character (`tot_coordChar`). The identity of lines 455–459 is the hypothesis
  `BorderCharIdentity`, and (E5) is `TanChar.tanChar_eq`. -/
/-- **Proposition 3.2** (`prop:onto`, note lines 415–460), from Lemma 3.1 (`TangentChart`), the
construction of `s` in Step 2 (`PathLift`) and the identity of characters of lines 455–459
(`BorderCharIdentity`). -/
theorem derivativeOnto_of (hT : TangentChart) (hP : PathLift) (hB : BorderCharIdentity) :
    DerivativeOnto := by
  intro μ lam _ h0
  have hmap : (tanPQ μ lam).map (Lam μ lam) = eSpace μ lam := by
    apply le_antisymm
    · rintro _ ⟨y, _, rfl⟩
      exact Lam_mem_eSpace μ lam y
    · exact eSpace_le_map hT hP μ lam h0
  have hTP : IsWtHom (tpqWt μ lam) (tanPQ μ lam) :=
    (hT μ).2.2.1.comap (isWtMap_funLeft_inl (chartWt μ) (pqWt μ lam))
  have hL := isWtMap_Lam μ lam
  have hK : IsWtHom (tpqWt μ lam) (kerLam μ lam) := hTP.inf hL.ker
  have hch : coordChar (tpqWt μ lam) (kerLam μ lam) =
      tanChar μ + (1 - (1 - ex (wt2 1 0)) * (1 - ex (wt2 0 1)) * qChar μ.cells) *
        conj (qChar (lam.cells \ μ.cells)) := by
    have h1 := coordChar_ker_add_map hTP hL
    have h2 : coordChar (tpqWt μ lam) (tanPQ μ lam) =
        coordChar (chartWt μ) (tanSpace μ) + ∑ j, ex (pqWt μ lam j) :=
      coordChar_comap_inl (chartWt μ) (pqWt μ lam) (hT μ).2.2.1
    rw [hmap, coordChar_eSpace, h2, (hT μ).2.2.2, ← TanChar.tanChar_eq, sum_pqWt] at h1
    have h3 := hB μ h0
    show coordChar (tpqWt μ lam) (tanPQ μ lam ⊓ LinearMap.ker (Lam μ lam)) = _
    linear_combination h1 + conj (qChar (lam.cells \ μ.cells)) * h3
  refine ⟨hmap, ?_, hK, hch⟩
  have h4 := congrArg tot hch
  rw [tot_coordChar hK] at h4
  simp only [map_add, map_mul, map_sub, map_one, tot_ex, tot_tanChar, tot_conj_qChar,
    tot_qChar] at h4
  have h5 : (Module.finrank ℂ (kerLam μ lam) : ℤ) =
      ((2 * μ.cells.card + (lam.cells \ μ.cells).card : ℕ) : ℤ) := by
    rw [h4]
    push_cast
    ring
  exact Nat.cast_injective h5

end

end Onto

end WGA

end UnionCorr
