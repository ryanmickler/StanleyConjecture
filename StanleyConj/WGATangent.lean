import StanleyConj.WGAGraded

/-!
# Lemma 3.1 of the algebraic window germ note: the space `T`

Proves `tangentChart_of`: the statement `TangentChart` of `WGADefs.lean` follows from `PathLift` and
`BorderCharIdentity`. It is Lemma 3.1 (`lem:T`) of `window_germ_algebraic.tex` (version of
8 December 2026, ours, unpublished, called the note below; lines 348–354, proof lines 356–401).

The notation is that of the module docstring of `WGADefs.lean`: `B_μ` is the set of the cells of
`μ`, `d(b) = cellWt b`, `Nm = (ChartVar μ → ℂ)` is the tangent space of `𝔸_μ` at `0` with the pair
`(a, b)` of a tangent vector, `X_1 = X_μ(0)` and `Y_1 = Y_μ(0)` (`mat0`),
`δ(a, b) = [a, Y_1] + [X_1, b]` (`delta`), `T = ker δ` (`tanSpace`), `ω` is `symp`, and `Q_A`,
`conj`, `u = e^{ε₁}`, `v = e^{ε₂}` are as there. `𝔈_μ` is the space of the matrices `M` on
`ℂ^{B_μ}` with `M e_c = 0` for the cells `c` with `xyc ∈ B_μ` (`bdPairs`).
-/

open MvPolynomial

namespace UnionCorr

namespace WGA

namespace Tangent

noncomputable section

variable {μ : YoungDiagram}

/-! ## The matrices `m_e(X_1, Y_1)` -/

/-- The matrix `m_e(X_1, Y_1) = X_1^{e_2} Y_1^{e_1}` for a pair `e = (e_1, e_2)`: it sends `e_b` to
`e_{b + e}` if `b + e` is a cell of `μ`, and to `0` otherwise. -/
def sh (μ : YoungDiagram) (e : ℕ × ℕ) : Matrix (Cell μ) (Cell μ) ℂ :=
  fun c b => if c.1 = b.1 + e then 1 else 0

/-- A Young diagram that contains the cell `c` contains every cell `c'` with `c'.1 ≤ c.1` and
`c'.2 ≤ c.2`. -/
theorem mem_of_le {c c' : ℕ × ℕ} (h : c ∈ μ.cells) (h1 : c'.1 ≤ c.1) (h2 : c'.2 ≤ c.2) :
    c' ∈ μ.cells := by
  rw [YoungDiagram.mem_cells] at h ⊢
  exact μ.up_left_mem (i1 := c'.1) (j1 := c'.2) (i2 := c.1) (j2 := c.2) h1 h2 h

theorem step_x (c : ℕ × ℕ) : step .x c = c + (0, 1) := by
  ext <;> simp [step]

theorem step_y (c : ℕ × ℕ) : step .y c = c + (1, 0) := by
  ext <;> simp [step]

theorem mat0_eq_sh (d : Dir) : mat0 μ d = sh μ (step d (0, 0)) := by
  ext b c
  have hs : step d c.1 = c.1 + step d (0, 0) := by
    cases d
    · rw [step_x, step_x]; simp
    · rw [step_y, step_y]; simp
  simp only [mat0, mulMat, sh]
  by_cases h : step d c.1 ∈ μ.cells
  · rw [dif_neg (not_not.2 h), hs]
  · rw [dif_pos h, if_neg]
    intro hb
    apply h
    rw [hs, ← hb]
    exact b.2

theorem mat0_x : mat0 μ .x = sh μ (0, 1) := mat0_eq_sh .x

theorem mat0_y : mat0 μ .y = sh μ (1, 0) := mat0_eq_sh .y

theorem sh_mul (e e' : ℕ × ℕ) : sh μ e * sh μ e' = sh μ (e + e') := by
  ext c b
  rw [Matrix.mul_apply]
  simp only [sh]
  by_cases h : c.1 = b.1 + (e + e')
  · have hk : b.1 + e' ∈ μ.cells := by
      have hc := c.2
      rw [h] at hc
      exact mem_of_le hc (by simp) (by simp)
    rw [if_pos h, Finset.sum_eq_single ⟨b.1 + e', hk⟩]
    · rw [if_pos (by rw [h, add_assoc, add_comm e' e]), if_pos rfl, mul_one]
    · intro k _ hk'
      rw [if_neg (fun h' => hk' (Subtype.ext h')), mul_zero]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h1 : k.1 = b.1 + e'
    · rw [if_neg, zero_mul]
      intro h2
      apply h
      rw [h2, h1, add_assoc, add_comm e' e]
    · rw [if_neg h1, mul_zero]

theorem sh_comm (e e' : ℕ × ℕ) : sh μ e * sh μ e' = sh μ e' * sh μ e := by
  rw [sh_mul, sh_mul, add_comm]

theorem sh_zero : sh μ 0 = 1 := by
  ext c b
  simp only [sh, add_zero, Matrix.one_apply, Subtype.ext_iff]

/-- The column `c` of `A · m_e(X_1, Y_1)` is the column `c + e` of `A` if `c + e` is a cell of
`μ`, and `0` otherwise. -/
theorem mul_sh_apply {N : Type*} (A : Matrix N (Cell μ) ℂ) (e : ℕ × ℕ) (k : N) (c : Cell μ) :
    (A * sh μ e) k c = if h : c.1 + e ∈ μ.cells then A k ⟨c.1 + e, h⟩ else 0 := by
  rw [Matrix.mul_apply]
  simp only [sh]
  by_cases h : c.1 + e ∈ μ.cells
  · rw [dif_pos h, Finset.sum_eq_single ⟨c.1 + e, h⟩]
    · rw [if_pos rfl, mul_one]
    · intro b _ hb
      rw [if_neg (fun h' => hb (Subtype.ext h')), mul_zero]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg, mul_zero]
    intro hb
    apply h
    rw [← hb]
    exact b.2

/-! ## The centralizer -/

/-- Let `ζ X_1 e_c = X_1 ζ e_c` for the cells `c` with `xc ∈ B_μ` and `ζ Y_1 e_c = Y_1 ζ e_c` for
the cells `c` with `yc ∈ B_μ`. Then `ζ e_b = m_b(X_1, Y_1) ζ e_0` for every cell `b`. -/
theorem col_of_comm (h0 : (0, 0) ∈ μ.cells) (ζ : Matrix (Cell μ) (Cell μ) ℂ)
    (hx : ∀ (k c : Cell μ), c.1 + (0, 1) ∈ μ.cells →
      (ζ * sh μ (0, 1)) k c = (sh μ (0, 1) * ζ) k c)
    (hy : ∀ (k c : Cell μ), c.1 + (1, 0) ∈ μ.cells →
      (ζ * sh μ (1, 0)) k c = (sh μ (1, 0) * ζ) k c) :
    ∀ (r c : ℕ) (h : (r, c) ∈ μ.cells) (k : Cell μ),
      ζ k ⟨(r, c), h⟩ = (sh μ (r, c) * ζ) k ⟨(0, 0), h0⟩ := by
  intro r c
  induction c with
  | zero =>
    induction r with
    | zero =>
      intro h k
      have : sh μ (0, 0) = 1 := sh_zero
      rw [this, one_mul]
    | succ r ih =>
      intro h k
      have hb' : (r, 0) ∈ μ.cells := mem_of_le h (by simp) (by simp)
      have hmem : (⟨(r, 0), hb'⟩ : Cell μ).1 + (1, 0) ∈ μ.cells := by simpa using h
      have h1 := hy k ⟨(r, 0), hb'⟩ hmem
      rw [mul_sh_apply, dif_pos hmem] at h1
      have e1 : (⟨(⟨(r, 0), hb'⟩ : Cell μ).1 + (1, 0), hmem⟩ : Cell μ) = ⟨(r + 1, 0), h⟩ :=
        Subtype.ext (by simp)
      rw [e1] at h1
      rw [h1, Matrix.mul_apply]
      simp_rw [ih hb' _]
      show (sh μ (1, 0) * (sh μ (r, 0) * ζ)) k _ = _
      rw [← Matrix.mul_assoc, sh_mul]
      simp [add_comm]
  | succ c ih =>
    intro h k
    have hb' : (r, c) ∈ μ.cells := mem_of_le h (by simp) (by simp)
    have hmem : (⟨(r, c), hb'⟩ : Cell μ).1 + (0, 1) ∈ μ.cells := by simpa using h
    have h1 := hx k ⟨(r, c), hb'⟩ hmem
    rw [mul_sh_apply, dif_pos hmem] at h1
    have e1 : (⟨(⟨(r, c), hb'⟩ : Cell μ).1 + (0, 1), hmem⟩ : Cell μ) = ⟨(r, c + 1), h⟩ :=
      Subtype.ext (by simp)
    rw [e1] at h1
    rw [h1, Matrix.mul_apply]
    simp_rw [ih hb' _]
    show (sh μ (0, 1) * (sh μ (r, c) * ζ)) k _ = _
    rw [← Matrix.mul_assoc, sh_mul]
    simp [add_comm]

/-- Under the hypotheses of `col_of_comm`, `ζ = Σ_{e ∈ B_μ} ζ_{e,0} m_e(X_1, Y_1)`. -/
theorem eq_sum_sh_of_comm (h0 : (0, 0) ∈ μ.cells) (ζ : Matrix (Cell μ) (Cell μ) ℂ)
    (hx : ∀ (k c : Cell μ), c.1 + (0, 1) ∈ μ.cells →
      (ζ * sh μ (0, 1)) k c = (sh μ (0, 1) * ζ) k c)
    (hy : ∀ (k c : Cell μ), c.1 + (1, 0) ∈ μ.cells →
      (ζ * sh μ (1, 0)) k c = (sh μ (1, 0) * ζ) k c) :
    ζ = ∑ e : Cell μ, ζ e ⟨(0, 0), h0⟩ • sh μ e.1 := by
  ext k b
  have h := col_of_comm h0 ζ hx hy b.1.1 b.1.2 b.2 k
  change ζ k b = (sh μ b.1 * ζ) k _ at h
  rw [Matrix.mul_apply] at h
  rw [h, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
  simp only [sh, add_comm]

/-- A sum of the matrices `m_e(X_1, Y_1)` commutes with each of them. -/
theorem sum_sh_comm (f : Cell μ → ℂ) (e' : ℕ × ℕ) :
    (∑ e : Cell μ, f e • sh μ e.1) * sh μ e' = sh μ e' * ∑ e : Cell μ, f e • sh μ e.1 := by
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, sh_comm]

/-! ## The trace form -/

/-- `tr(ζ δ(a, b)) = tr([Y_1, ζ] a) + tr([ζ, X_1] b)` (note line 366). -/
theorem trace_id {n : Type*} [Fintype n] (ζ a b X Y : Matrix n n ℂ) :
    Matrix.trace (ζ * ((a * Y - Y * a) + (X * b - b * X))) =
      Matrix.trace ((Y * ζ - ζ * Y) * a) + Matrix.trace ((ζ * X - X * ζ) * b) := by
  have h1 : Matrix.trace (ζ * (a * Y)) = Matrix.trace (Y * ζ * a) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 : Matrix.trace (ζ * (b * X)) = Matrix.trace (X * ζ * b) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp only [mul_sub, mul_add, sub_mul, Matrix.trace_sub, Matrix.trace_add, h1, h2,
    Matrix.mul_assoc]

/-- Every linear form on the matrices is `N ↦ tr(ζ N)`. -/
theorem dual_repr {n : Type*} [Fintype n] [DecidableEq n] (φ : Matrix n n ℂ →ₗ[ℂ] ℂ) :
    ∃ ζ : Matrix n n ℂ, ∀ N, φ N = Matrix.trace (ζ * N) := by
  refine ⟨fun c b => φ (Matrix.single b c 1), fun N => ?_⟩
  conv_lhs => rw [Matrix.matrix_eq_sum_single N]
  simp only [map_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  have : Matrix.single b c (N b c) = N b c • Matrix.single b c (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul, mul_comm]

/-- `tr(A E_{ji}) = A_{ij}`, where `E_{ji} = Matrix.single j i 1` is the matrix unit with `1` in
position `(j, i)`. It is the step of the nondegeneracy of the trace form (`eq_zero_of_trace_mul`). -/
theorem trace_mul_std {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (i j : n) :
    Matrix.trace (A * Matrix.single j i 1) = A i j := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single, ite_and]

/-- The trace form is nondegenerate: a square matrix `A` with `tr(A N) = 0` for every `N` is `0`. -/
theorem eq_zero_of_trace_mul {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (h : ∀ N, Matrix.trace (A * N) = 0) : A = 0 := by
  ext i j
  have := trace_mul_std A i j
  rw [h] at this
  exact this.symm

/-! ## `δ` on all pairs of matrices -/

/-- `δ(a, b) = [a, Y_1] + [X_1, b]` on all pairs of matrices (note line 357). -/
def dAll (μ : YoungDiagram) :
    (Matrix (Cell μ) (Cell μ) ℂ × Matrix (Cell μ) (Cell μ) ℂ) →ₗ[ℂ] Matrix (Cell μ) (Cell μ) ℂ where
  toFun p := (p.1 * sh μ (1, 0) - sh μ (1, 0) * p.1) + (sh μ (0, 1) * p.2 - p.2 * sh μ (0, 1))
  map_add' := fun p p' => by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul, Matrix.mul_add]
    abel
  map_smul' := fun a p => by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply,
      smul_sub, smul_add]

theorem dAll_apply (a b : Matrix (Cell μ) (Cell μ) ℂ) :
    dAll μ (a, b) = (a * sh μ (1, 0) - sh μ (1, 0) * a) + (sh μ (0, 1) * b - b * sh μ (0, 1)) :=
  rfl

theorem delta_eq (z : ChartVar μ → ℂ) : delta μ z = dAll μ (tanMat μ .x z, tanMat μ .y z) := by
  rw [dAll_apply, ← mat0_x, ← mat0_y]
  rfl

/-- `tr(m_e(X_1, Y_1) δ(a, b)) = 0`. -/
theorem trace_sh_dAll (e : ℕ × ℕ) (p : Matrix (Cell μ) (Cell μ) ℂ × Matrix (Cell μ) (Cell μ) ℂ) :
    Matrix.trace (sh μ e * dAll μ p) = 0 := by
  obtain ⟨a, b⟩ := p
  rw [dAll_apply, trace_id, sh_comm (1, 0) e, sh_comm e (0, 1), sub_self, sub_self, zero_mul,
    zero_mul, Matrix.trace_zero, add_zero]

/-- The image of `δ` on all pairs is the orthogonal of the centralizer for the trace form: a
matrix `M` with `tr(m_e(X_1, Y_1) M) = 0` for every cell `e` of `μ` is `δ(a, b)` for a pair
`(a, b)` (note lines 366–368). -/
theorem mem_range_dAll (h0 : (0, 0) ∈ μ.cells) (M : Matrix (Cell μ) (Cell μ) ℂ)
    (hM : ∀ e : Cell μ, Matrix.trace (sh μ e.1 * M) = 0) : M ∈ LinearMap.range (dAll μ) := by
  by_contra hx
  obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  obtain ⟨ζ, hζ⟩ := dual_repr φ
  have hr : ∀ p, Matrix.trace (ζ * dAll μ p) = 0 := by
    intro p
    rw [← hζ]
    have : φ (dAll μ p) ∈ (LinearMap.range (dAll μ)).map φ :=
      Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
    rw [hmap] at this
    exact this
  have hY : sh μ (1, 0) * ζ - ζ * sh μ (1, 0) = 0 := by
    apply eq_zero_of_trace_mul
    intro a
    have := hr (a, 0)
    rw [dAll_apply, trace_id] at this
    simpa using this
  have hX : ζ * sh μ (0, 1) - sh μ (0, 1) * ζ = 0 := by
    apply eq_zero_of_trace_mul
    intro b
    have := hr (0, b)
    rw [dAll_apply, trace_id] at this
    simpa using this
  have hsum := eq_sum_sh_of_comm h0 ζ (fun k c _ => by rw [sub_eq_zero.1 hX])
    (fun k c _ => by rw [← sub_eq_zero.1 hY])
  apply hφ
  rw [hζ, hsum, Finset.sum_mul, Matrix.trace_sum]
  apply Finset.sum_eq_zero
  intro e _
  rw [Matrix.smul_mul, Matrix.trace_smul, hM e, smul_zero]

/-! ## The pairs of `Nm` -/

/-- The entry `(i, c)` of `tanMat μ d z` (the matrix `a` of the tangent vector `z` of `𝔸_μ` for
`.x`, `b` for `.y`) is the coordinate `z^d_{i,c}` when `step d c ∉ B_μ`, and `0` otherwise. -/
theorem tanMat_apply (d : Dir) (z : ChartVar μ → ℂ) (b c : Cell μ) :
    tanMat μ d z b c = if h : step d c.1 ∉ μ.cells then z ⟨(d, b, c), h⟩ else 0 := rfl

theorem tanMat_of_mem (d : Dir) (z : ChartVar μ → ℂ) (b c : Cell μ) (h : step d c.1 ∈ μ.cells) :
    tanMat μ d z b c = 0 := by
  rw [tanMat_apply, dif_neg (not_not.2 h)]

/-- A pair `(a, b)` with `a e_c = 0` for `xc ∈ B_μ` and `b e_c = 0` for `yc ∈ B_μ` is the pair of
a tangent vector of `𝔸_μ` at `0`. -/
theorem exists_tan (a b : Matrix (Cell μ) (Cell μ) ℂ)
    (ha : ∀ (k c : Cell μ), step .x c.1 ∈ μ.cells → a k c = 0)
    (hb : ∀ (k c : Cell μ), step .y c.1 ∈ μ.cells → b k c = 0) :
    ∃ z : ChartVar μ → ℂ, tanMat μ .x z = a ∧ tanMat μ .y z = b := by
  refine ⟨fun v => match v.1.1 with
    | .x => a v.1.2.1 v.1.2.2
    | .y => b v.1.2.1 v.1.2.2, ?_, ?_⟩
  · ext k c
    rw [tanMat_apply]
    by_cases h : step .x c.1 ∈ μ.cells
    · rw [dif_neg (not_not.2 h), ha k c h]
    · rw [dif_pos h]
  · ext k c
    rw [tanMat_apply]
    by_cases h : step .y c.1 ∈ μ.cells
    · rw [dif_neg (not_not.2 h), hb k c h]
    · rw [dif_pos h]

/-- A tangent vector is determined by its pair. -/
theorem tan_inj (z : ChartVar μ → ℂ) (hx : tanMat μ .x z = 0) (hy : tanMat μ .y z = 0) : z = 0 := by
  funext ⟨⟨d, b, c⟩, h⟩
  cases d
  · have := congrFun (congrFun hx b) c
    rw [tanMat_apply, dif_pos h] at this
    exact this
  · have := congrFun (congrFun hy b) c
    rw [tanMat_apply, dif_pos h] at this
    exact this

theorem comm_ring_id {R : Type*} [Ring R] (a b s X Y : R) :
    ((a - (X * s - s * X)) * Y - Y * (a - (X * s - s * X))) +
        (X * (b - (Y * s - s * Y)) - (b - (Y * s - s * Y)) * X) =
      (a * Y - Y * a) + (X * b - b * X) + (s * (X * Y - Y * X) + (Y * X - X * Y) * s) := by
  noncomm_ring

/-- `δ(a - [X_1, s], b - [Y_1, s]) = δ(a, b)`. -/
theorem dAll_sub_comm (a b s : Matrix (Cell μ) (Cell μ) ℂ) :
    dAll μ (a - (sh μ (0, 1) * s - s * sh μ (0, 1)), b - (sh μ (1, 0) * s - s * sh μ (1, 0))) =
      dAll μ (a, b) := by
  rw [dAll_apply, dAll_apply, comm_ring_id, sh_comm (0, 1) (1, 0), sub_self, mul_zero, zero_mul,
    add_zero, add_zero]

/-- The use of `PathLift`: a pair `(a, b)` such that `δ(a, b) e_c = 0` for the cells `c` with
`xyc ∈ B_μ` differs from the pair of a tangent vector `z` by a pair `([X_1, s], [Y_1, s])`, and
`δ` has the same value on the two pairs. -/
theorem exists_tan_of_dAll (hP : PathLift) (a b : Matrix (Cell μ) (Cell μ) ℂ)
    (h : ∀ (k c : Cell μ), step .x (step .y c.1) ∈ μ.cells → dAll μ (a, b) k c = 0) :
    ∃ (z : ChartVar μ → ℂ) (s : Matrix (Cell μ) (Cell μ) ℂ),
      tanMat μ .x z = a - (sh μ (0, 1) * s - s * sh μ (0, 1)) ∧
      tanMat μ .y z = b - (sh μ (1, 0) * s - s * sh μ (1, 0)) ∧
      delta μ z = dAll μ (a, b) := by
  obtain ⟨s, hs1, hs2⟩ := hP μ (Cell μ) (sh μ (0, 1)) (sh μ (1, 0)) a b (sh_comm _ _)
    (fun k c hc => by
      have e : sh μ (0, 1) * b - b * mat0 μ .x - sh μ (1, 0) * a + a * mat0 μ .y =
          dAll μ (a, b) := by
        rw [dAll_apply, mat0_x, mat0_y]
        abel
      rw [e]
      exact h k c hc)
  rw [mat0_x] at hs1
  rw [mat0_y] at hs2
  obtain ⟨z, hz1, hz2⟩ := exists_tan _ _ hs1 hs2
  refine ⟨z, s, hz1, hz2, ?_⟩
  rw [delta_eq, hz1, hz2, dAll_sub_comm]

/-! ## The image of `δ` on `Nm` -/

theorem step_xy (c : ℕ × ℕ) : step .x (step .y c) = c + (1, 1) := by
  ext <;> simp [step]

/-- `δ(a, b) e_c = 0` for `(a, b) ∈ Nm` and `xyc ∈ B_μ` (the computation of note lines 200–209 for
the linear parts). -/
theorem delta_apply_of_mem (z : ChartVar μ → ℂ) (k c : Cell μ)
    (hc : step .x (step .y c.1) ∈ μ.cells) : delta μ z k c = 0 := by
  have hcx : step .x c.1 ∈ μ.cells := mem_of_le hc (by simp [step]) (by simp [step])
  have hcy : step .y c.1 ∈ μ.cells := mem_of_le hc (by simp [step]) (by simp [step])
  have haY : (if h : c.1 + (1, 0) ∈ μ.cells then tanMat μ .x z k ⟨c.1 + (1, 0), h⟩ else 0) = 0 := by
    split_ifs with h
    · exact tanMat_of_mem _ _ _ _ (by
        show step .x (c.1 + (1, 0)) ∈ μ.cells
        rw [← step_y]
        exact hc)
    · rfl
  have hbX : (if h : c.1 + (0, 1) ∈ μ.cells then tanMat μ .y z k ⟨c.1 + (0, 1), h⟩ else 0) = 0 := by
    split_ifs with h
    · exact tanMat_of_mem _ _ _ _ (by
        show step .y (c.1 + (0, 1)) ∈ μ.cells
        rw [← step_x]
        exact hc)
    · rfl
  rw [delta_eq, dAll_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, mul_sh_apply,
    mul_sh_apply, haY, hbX, Matrix.mul_apply, Matrix.mul_apply]
  simp only [tanMat_of_mem _ z _ c hcx, tanMat_of_mem _ z _ c hcy, mul_zero,
    Finset.sum_const_zero, sub_self, add_zero]

/-- The image of `δ` on `Nm` (with `PathLift`): a matrix `M` with `M e_c = 0` for the cells `c`
with `xyc ∈ B_μ` and `tr(m_e(X_1, Y_1) M) = 0` for every cell `e` of `μ` is `δ(a, b)` for a pair
`(a, b)` of `Nm`. -/
theorem exists_delta_eq (hP : PathLift) (h0 : (0, 0) ∈ μ.cells) (M : Matrix (Cell μ) (Cell μ) ℂ)
    (hE : ∀ (k c : Cell μ), step .x (step .y c.1) ∈ μ.cells → M k c = 0)
    (hM : ∀ e : Cell μ, Matrix.trace (sh μ e.1 * M) = 0) : ∃ z, delta μ z = M := by
  obtain ⟨⟨a, b⟩, hab⟩ := mem_range_dAll h0 M hM
  obtain ⟨z, s, -, -, hz⟩ := exists_tan_of_dAll hP a b (fun k c hc => by rw [hab]; exact hE k c hc)
  exact ⟨z, by rw [hz, hab]⟩

/-! ## The matrices of `𝔈_μ` with given traces -/

theorem exists_diag (e : ℕ × ℕ) (he : e ∈ μ.cells) :
    ∃ k : ℕ, e + (k, k) ∈ μ.cells ∧ e + (k + 1, k + 1) ∉ μ.cells := by
  have key : ∀ N : ℕ, e + (N, N) ∉ μ.cells →
      ∃ k : ℕ, e + (k, k) ∈ μ.cells ∧ e + (k + 1, k + 1) ∉ μ.cells := by
    intro N
    induction N with
    | zero =>
      intro h
      exact absurd (by rw [Prod.mk_zero_zero, add_zero]; exact he) h
    | succ N ih =>
      intro h
      by_cases hN : e + (N, N) ∈ μ.cells
      · exact ⟨N, hN, h⟩
      · exact ih hN
  apply key (μ.rowLen 0 + 1)
  intro h
  have h' : (0, μ.rowLen 0 + 1) ∈ μ.cells := mem_of_le h (by simp) (by simp)
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at h'
  omega

/-- For a cell `e` of `μ` there is a matrix unit `M` with `M e_c = 0` for `xyc ∈ B_μ` and
`tr(m_{e'}(X_1, Y_1) M) = [e' = e]`. -/
theorem exists_E_basis (e : Cell μ) :
    ∃ M : Matrix (Cell μ) (Cell μ) ℂ,
      (∀ (k c : Cell μ), step .x (step .y c.1) ∈ μ.cells → M k c = 0) ∧
      ∀ e' : Cell μ, Matrix.trace (sh μ e'.1 * M) = if e' = e then 1 else 0 := by
  obtain ⟨k, hk, hk'⟩ := exists_diag e.1 e.2
  have hb : (k, k) ∈ μ.cells := mem_of_le hk (by simp) (by simp)
  refine ⟨Matrix.single ⟨(k, k), hb⟩ ⟨e.1 + (k, k), hk⟩ 1, ?_, ?_⟩
  · intro k' c hc
    rw [Matrix.single, Matrix.of_apply, if_neg]
    rintro ⟨-, rfl⟩
    apply hk'
    rw [step_xy] at hc
    simpa [add_assoc] using hc
  · intro e'
    rw [trace_mul_std, sh]
    have : (e.1 + (k, k) = (k, k) + e'.1) ↔ e' = e := by
      rw [add_comm, add_right_inj, Subtype.ext_iff, eq_comm]
    simp only [this]

theorem exists_E_trace (f : Cell μ → ℂ) :
    ∃ M : Matrix (Cell μ) (Cell μ) ℂ,
      (∀ (k c : Cell μ), step .x (step .y c.1) ∈ μ.cells → M k c = 0) ∧
      ∀ e' : Cell μ, Matrix.trace (sh μ e'.1 * M) = f e' := by
  choose Me h1 h2 using exists_E_basis (μ := μ)
  refine ⟨∑ e, f e • Me e, ?_, ?_⟩
  · intro k c hc
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro e _
    rw [Matrix.smul_apply, h1 e k c hc, smul_zero]
  · intro e'
    rw [Finset.mul_sum, Matrix.trace_sum]
    simp only [Matrix.mul_smul, Matrix.trace_smul, h2, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-! ## The form `ω` -/

/-- **`ω` is nondegenerate on `T`** (with `PathLift`). -/
theorem symp_nondeg (hP : PathLift) (h0 : (0, 0) ∈ μ.cells) (z : ChartVar μ → ℂ)
    (hz : z ∈ tanSpace μ) (h : ∀ z' ∈ tanSpace μ, symp μ z z' = 0) : z = 0 := by
  have hzd : dAll μ (tanMat μ .x z, tanMat μ .y z) = 0 := by
    rw [← delta_eq]
    exact hz
  set a := tanMat μ .x z with ha
  set b := tanMat μ .y z with hb
  -- `ω((a, b), ·)` vanishes on the kernel of `δ` on all pairs
  have H1 : ∀ a' b' : Matrix (Cell μ) (Cell μ) ℂ, dAll μ (a', b') = 0 →
      Matrix.trace (a * b' - b * a') = 0 := by
    intro a' b' hp
    obtain ⟨z', s, hz1, hz2, hz3⟩ := exists_tan_of_dAll hP a' b' (fun k c _ => by rw [hp]; rfl)
    have hS := h z' (by rw [tanSpace, LinearMap.mem_ker, hz3, hp])
    rw [symp, hz1, hz2, ← ha, ← hb] at hS
    have hA := Matrix.trace_mul_comm a (sh μ (1, 0) * s - s * sh μ (1, 0))
    have hB := Matrix.trace_mul_comm b (sh μ (0, 1) * s - s * sh μ (0, 1))
    have hT : Matrix.trace ((sh μ (1, 0) * s - s * sh μ (1, 0)) * a) +
        Matrix.trace ((s * sh μ (0, 1) - sh μ (0, 1) * s) * b) = 0 := by
      rw [← trace_id, ← dAll_apply, hzd, mul_zero, Matrix.trace_zero]
    have hneg : Matrix.trace ((s * sh μ (0, 1) - sh μ (0, 1) * s) * b) =
        -Matrix.trace ((sh μ (0, 1) * s - s * sh μ (0, 1)) * b) := by
      rw [← neg_sub, neg_mul, Matrix.trace_neg]
    rw [hneg] at hT
    rw [Matrix.mul_sub a b' _, Matrix.mul_sub b a' _, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, hA, hB] at hS
    rw [Matrix.trace_sub]
    linear_combination hS + hT
  -- so it is `tr(ζ δ(·))` for a matrix `ζ`
  let ψ : Module.Dual ℂ (Matrix (Cell μ) (Cell μ) ℂ × Matrix (Cell μ) (Cell μ) ℂ) :=
    { toFun := fun p => Matrix.trace (a * p.2 - b * p.1)
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, mul_add, Matrix.trace_sub, Matrix.trace_add]
        ring
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, Matrix.trace_sub,
          Matrix.trace_smul, RingHom.id_apply, smul_eq_mul]
        ring }
  have hψ : ψ ∈ (LinearMap.ker (dAll μ)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    rintro ⟨a', b'⟩ hp
    exact H1 a' b' hp
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hψ
  obtain ⟨φ, hφ⟩ := hψ
  obtain ⟨ζ, hζ⟩ := dual_repr φ
  have H2 : ∀ a' b' : Matrix (Cell μ) (Cell μ) ℂ,
      Matrix.trace ((sh μ (1, 0) * ζ - ζ * sh μ (1, 0)) * a') +
        Matrix.trace ((ζ * sh μ (0, 1) - sh μ (0, 1) * ζ) * b') =
      Matrix.trace (a * b' - b * a') := by
    intro a' b'
    rw [← trace_id, ← dAll_apply, ← hζ]
    exact LinearMap.congr_fun hφ (a', b')
  have ha0 : ζ * sh μ (0, 1) - sh μ (0, 1) * ζ - a = 0 := by
    apply eq_zero_of_trace_mul
    intro N
    have := H2 0 N
    rw [sub_mul, Matrix.trace_sub]
    simpa [sub_eq_zero] using this
  have hb0 : sh μ (1, 0) * ζ - ζ * sh μ (1, 0) + b = 0 := by
    apply eq_zero_of_trace_mul
    intro N
    have := H2 N 0
    rw [add_mul, Matrix.trace_add]
    simpa [eq_neg_iff_add_eq_zero] using this
  -- `ζ` commutes with `X_1` and `Y_1`
  have hsum := eq_sum_sh_of_comm h0 ζ
    (fun k c hc => by
      have h1 : a k c = 0 := tanMat_of_mem _ _ _ _ (by rw [step_x]; exact hc)
      have h2 := congrFun (congrFun ha0 k) c
      rw [Matrix.sub_apply, Matrix.sub_apply, h1] at h2
      simpa [sub_eq_zero] using h2)
    (fun k c hc => by
      have h1 : b k c = 0 := tanMat_of_mem _ _ _ _ (by rw [step_y]; exact hc)
      have h2 := congrFun (congrFun hb0 k) c
      rw [Matrix.add_apply, Matrix.sub_apply, h1] at h2
      rw [add_zero] at h2
      exact (sub_eq_zero.1 h2).symm)
  have hcx : ζ * sh μ (0, 1) = sh μ (0, 1) * ζ := by
    rw [hsum]
    exact sum_sh_comm _ _
  have hcy : ζ * sh μ (1, 0) = sh μ (1, 0) * ζ := by
    rw [hsum]
    exact sum_sh_comm _ _
  apply tan_inj
  · rw [hcx, sub_self, zero_sub, neg_eq_zero] at ha0
    exact ha0
  · rw [hcy, sub_self, zero_add] at hb0
    exact hb0

/-! ## Matrices as vectors with coordinates, and the degrees -/

/-- A matrix as a vector with the coordinates `(b, c)`, its entries. -/
def unc (μ : YoungDiagram) : Matrix (Cell μ) (Cell μ) ℂ →ₗ[ℂ] (Cell μ × Cell μ → ℂ) where
  toFun M := fun p => M p.1 p.2
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- `δ` on `Nm`, with values in the vectors with the coordinates `(b, c)`. -/
def deltaC (μ : YoungDiagram) : (ChartVar μ → ℂ) →ₗ[ℂ] (Cell μ × Cell μ → ℂ) :=
  (unc μ).comp (delta μ)

/-- The linear forms `M ↦ tr(m_e(X_1, Y_1) M)`, `e ∈ B_μ`, on the matrices. -/
def tauC (μ : YoungDiagram) : (Cell μ × Cell μ → ℂ) →ₗ[ℂ] (Cell μ → ℂ) where
  toFun f := fun e => ∑ p : Cell μ × Cell μ, sh μ e.1 p.2 p.1 * f p
  map_add' := fun f g => by
    funext e
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := fun a f => by
    funext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring

theorem tauC_unc (M : Matrix (Cell μ) (Cell μ) ℂ) (e : Cell μ) :
    tauC μ (unc μ M) e = Matrix.trace (sh μ e.1 * M) := by
  show ∑ p : Cell μ × Cell μ, sh μ e.1 p.2 p.1 * M p.1 p.2 = _
  rw [Fintype.sum_prod_type, Finset.sum_comm, Matrix.trace]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]

/-- The degree of the entry `(b, c)` of the target of `δ` (note line 387):
`ε₁ + ε₂ + d(c) - d(b)`. -/
def wM (μ : YoungDiagram) (p : Cell μ × Cell μ) : TBasis →₀ ℤ :=
  wt2 1 1 + cellWt p.2.1 - cellWt p.1.1

/-- The degree of the linear form `M ↦ tr(m_e(X_1, Y_1) M)` (note line 389): `ε₁ + ε₂ + d(e)`. -/
def wE (μ : YoungDiagram) (e : Cell μ) : TBasis →₀ ℤ := wt2 1 1 + cellWt e.1

/-- The nonzero entries `(b, c)` of the matrix `A` have `d(c) - d(b) = w`. -/
def HomDeg (w : TBasis →₀ ℤ) (A : Matrix (Cell μ) (Cell μ) ℂ) : Prop :=
  ∀ b c : Cell μ, A b c ≠ 0 → cellWt c.1 - cellWt b.1 = w

/-- If `A` has the degree `w` and `B` has the degree `w'` (`HomDeg`), then `A B` has the degree
`w + w'`. -/
theorem HomDeg.mul {w w' : TBasis →₀ ℤ} {A B : Matrix (Cell μ) (Cell μ) ℂ} (hA : HomDeg w A)
    (hB : HomDeg w' B) : HomDeg (w + w') (A * B) := by
  intro b c h
  rw [Matrix.mul_apply] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [← hA b j (left_ne_zero_of_mul hj), ← hB j c (right_ne_zero_of_mul hj)]
  abel

/-- The difference of two matrices of the degree `w` (`HomDeg`) has the degree `w`. -/
theorem HomDeg.sub {w : TBasis →₀ ℤ} {A B : Matrix (Cell μ) (Cell μ) ℂ} (hA : HomDeg w A)
    (hB : HomDeg w B) : HomDeg w (A - B) := by
  intro b c h
  by_cases h1 : A b c = 0
  · apply hB b c
    intro h2
    apply h
    rw [Matrix.sub_apply, h1, h2, sub_zero]
  · exact hA b c h1

theorem cellWt_add (b e : ℕ × ℕ) : cellWt (b + e) = cellWt b + cellWt e := by
  simp only [cellWt, Prod.fst_add, Prod.snd_add, Nat.cast_add, Finsupp.single_add]
  abel

theorem homDeg_sh (e : ℕ × ℕ) : HomDeg (-cellWt e) (sh μ e) := by
  intro c b h
  have : c.1 = b.1 + e := by
    by_contra h'
    exact h (if_neg h')
  rw [this, cellWt_add]
  abel

theorem tanMat_single (d : Dir) (v : ChartVar μ) (b c : Cell μ)
    (hne : tanMat μ d (Pi.single v 1) b c ≠ 0) : v.1 = (d, b, c) := by
  rw [tanMat_apply] at hne
  split_ifs at hne with h
  · exact absurd rfl hne
  · by_contra hv
    apply hne
    refine Pi.single_eq_of_ne ?_ _
    intro heq
    apply hv
    rw [← heq]

/-- `δ` of a basis vector of `Nm` is a matrix whose nonzero entries have one degree. -/
theorem homDeg_delta_single (v : ChartVar μ) :
    HomDeg (chartWt μ v - wt2 1 1) (delta μ (Pi.single v 1)) := by
  have hx1 : cellWt (1, 0) = wt2 1 1 - dirWt .x := by simp [cellWt, dirWt, wt2]
  have hy1 : cellWt (0, 1) = wt2 1 1 - dirWt .y := by simp [cellWt, dirWt, wt2]
  rw [delta_eq, dAll_apply]
  have hd : ∀ d, HomDeg (cellWt v.1.2.2.1 - cellWt v.1.2.1.1) (tanMat μ d (Pi.single v 1)) := by
    intro d b c h
    rw [tanMat_single d v b c h]
  have hz : ∀ d, d ≠ v.1.1 → tanMat μ d (Pi.single v 1) = 0 := by
    intro d hd'
    ext b c
    by_contra h
    apply hd'
    rw [tanMat_single d v b c h]
  cases hdv : v.1.1
  · rw [hz .y (by rw [hdv]; simp), mul_zero, zero_mul, sub_self, add_zero]
    have e : chartWt μ v - wt2 1 1 = (cellWt v.1.2.2.1 - cellWt v.1.2.1.1) + -cellWt (1, 0) := by
      rw [chartWt, hdv, hx1]
      abel
    have e' : chartWt μ v - wt2 1 1 =
        -cellWt (1, 0) + (cellWt v.1.2.2.1 - cellWt v.1.2.1.1) := by
      rw [e, add_comm]
    refine HomDeg.sub ?_ ?_
    · rw [e]
      exact (hd .x).mul (homDeg_sh _)
    · rw [e']
      exact (homDeg_sh _).mul (hd .x)
  · rw [hz .x (by rw [hdv]; simp), zero_mul, mul_zero, sub_self, zero_add]
    have e : chartWt μ v - wt2 1 1 = (cellWt v.1.2.2.1 - cellWt v.1.2.1.1) + -cellWt (0, 1) := by
      rw [chartWt, hdv, hy1]
      abel
    have e' : chartWt μ v - wt2 1 1 =
        -cellWt (0, 1) + (cellWt v.1.2.2.1 - cellWt v.1.2.1.1) := by
      rw [e, add_comm]
    refine HomDeg.sub ?_ ?_
    · rw [e']
      exact (homDeg_sh _).mul (hd .y)
    · rw [e]
      exact (hd .y).mul (homDeg_sh _)

/-- `δ` is homogeneous (note lines 386–387). -/
theorem isWtMap_deltaC : IsWtMap (chartWt μ) (wM μ) (deltaC μ) := by
  apply isWtMap_of_single
  intro v p hp
  by_contra h
  apply hp
  have := homDeg_delta_single v p.1 p.2 h
  rw [wM, add_sub_assoc, this]
  abel

theorem tauC_single (p : Cell μ × Cell μ) (e : Cell μ) :
    tauC μ (Pi.single p 1) e = sh μ e.1 p.2 p.1 := by
  show ∑ q : Cell μ × Cell μ, sh μ e.1 q.2 q.1 * (Pi.single p (1 : ℂ) : Cell μ × Cell μ → ℂ) q = _
  rw [Finset.sum_eq_single p]
  · rw [Pi.single_eq_same, mul_one]
  · intro q _ hq
    rw [Pi.single_eq_of_ne hq, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The linear form `M ↦ tr(m_e(X_1, Y_1) M)` is homogeneous of the degree `ε₁ + ε₂ + d(e)`
(note lines 388–389). -/
theorem isWtMap_tauC : IsWtMap (wM μ) (wE μ) (tauC μ) := by
  apply isWtMap_of_single
  intro p e he
  rw [tauC_single]
  by_contra h
  apply he
  have : p.2.1 = p.1.1 + e.1 := by
    by_contra h'
    exact h (if_neg h')
  rw [wE, wM, this, cellWt_add]
  abel

/-! ## The image of `δ` on `Nm`, in coordinates -/

/-- The pairs `(b, c)` of cells of `μ` with `xyc ∉ B_μ`: the entries of the matrices of `𝔈_μ`,
the space of the matrices `M` with `M e_c = 0` for `xyc ∈ B_μ`. -/
def bdPairs (μ : YoungDiagram) : Finset (Cell μ × Cell μ) :=
  Finset.univ.filter fun p => step .x (step .y p.2.1) ∉ μ.cells

theorem ker_deltaC : LinearMap.ker (deltaC μ) = tanSpace μ := by
  ext z
  rw [tanSpace, LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    ext b c
    exact congrFun h (b, c)
  · intro h
    show unc μ (delta μ z) = 0
    rw [h, map_zero]

/-- `δ(Nm) = 𝔈_μ ∩ ker τ`, where `τ(M) = (tr(m_e(X_1, Y_1) M))_e` (with `PathLift`). -/
theorem map_deltaC (hP : PathLift) (h0 : (0, 0) ∈ μ.cells) :
    (⊤ : Submodule ℂ (ChartVar μ → ℂ)).map (deltaC μ) =
      coordSpan (bdPairs μ : Set (Cell μ × Cell μ)) ⊓ LinearMap.ker (tauC μ) := by
  apply le_antisymm
  · rintro _ ⟨z, -, rfl⟩
    refine ⟨fun p hp => ?_, ?_⟩
    · have hp' : step .x (step .y p.2.1) ∈ μ.cells := by
        by_contra h
        exact hp (by simpa [bdPairs] using h)
      exact delta_apply_of_mem z p.1 p.2 hp'
    · show tauC μ (deltaC μ z) = 0
      funext e
      show tauC μ (unc μ (delta μ z)) e = 0
      rw [tauC_unc, delta_eq, trace_sh_dAll]
  · rintro f ⟨hf1, hf2⟩
    obtain ⟨z, hz⟩ := exists_delta_eq hP h0 (fun b c => f (b, c))
      (fun k c hc => hf1 (k, c) (by simpa [bdPairs] using hc))
      (fun e => by
        refine (tauC_unc _ e).symm.trans ?_
        exact congrFun (LinearMap.mem_ker.1 hf2) e)
    refine ⟨z, Submodule.mem_top, ?_⟩
    show unc μ (delta μ z) = f
    rw [hz]
    rfl

/-- The map `τ(M) = (tr(m_e(X_1, Y_1) M))_{e ∈ B_μ}` sends `𝔈_μ` onto `ℂ^{B_μ}`. -/
theorem map_tauC :
    (coordSpan (bdPairs μ : Set (Cell μ × Cell μ))).map (tauC μ) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨M, h1, h2⟩ := exists_E_trace g
  refine ⟨unc μ M, fun p hp => ?_, ?_⟩
  · apply h1
    by_contra h
    exact hp (by simpa [bdPairs] using h)
  · funext e
    rw [tauC_unc, h2]

/-! ## Sums of characters -/

/-- The involution `conj` of characters sends `e^w` to `e^{-w}`. -/
theorem conj_ex' (w : TBasis →₀ ℤ) : conj (ex w) = ex (-w) := by
  simp [conj, ex, Finsupp.mapDomain_single]

theorem sum_pairs (P : ℕ × ℕ → Prop) [DecidablePred P] (w : TBasis →₀ ℤ) :
    ∑ b : Cell μ, ∑ c : Cell μ, (if P c.1 then ex (w + cellWt c.1 - cellWt b.1) else 0) =
      ex w * qChar (μ.cells.filter P) * conj (qChar μ.cells) := by
  rw [qChar, qChar, Table.conj_sum, Finset.sum_filter,
    ← Finset.sum_coe_sort μ.cells (fun c => if P c then ex (cellWt c) else 0),
    ← Finset.sum_coe_sort μ.cells (fun b => conj (ex (cellWt b))), mul_assoc,
    Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [conj_ex', Table.ex_mul, Table.ex_mul]
    congr 1
    abel
  · rw [zero_mul, mul_zero]

theorem ex_uv : ex (wt2 1 0) * ex (wt2 0 1) = ex (wt2 1 1) := by
  rw [Table.ex_mul]
  congr 1
  simp [wt2]

/-- A sum over the two directions is `g(.x) + g(.y)`. -/
theorem sum_dir {A : Type*} [AddCommMonoid A] (g : Dir → A) : ∑ d, g d = g .x + g .y := by
  have : (Finset.univ : Finset Dir) = {.x, .y} := by decide
  rw [this, Finset.sum_pair (by decide)]

/-- The character of `Nm`: `(u Q_{E_x} + v Q_{E_y}) conj(Q_μ)`. -/
theorem sum_chartWt :
    ∑ v : ChartVar μ, ex (chartWt μ v) =
      (ex (wt2 1 0) * qChar (exCells μ .x) + ex (wt2 0 1) * qChar (exCells μ .y)) *
        conj (qChar μ.cells) := by
  have hF : ∑ v : ChartVar μ, ex (chartWt μ v) =
      ∑ t ∈ (Finset.univ.filter fun t : Dir × Cell μ × Cell μ => step t.1 t.2.2.1 ∉ μ.cells),
        ex (dirWt t.1 + cellWt t.2.2.1 - cellWt t.2.1.1) :=
    (Finset.sum_subtype (p := fun t : Dir × Cell μ × Cell μ => step t.1 t.2.2.1 ∉ μ.cells)
      (Finset.univ.filter fun t : Dir × Cell μ × Cell μ => step t.1 t.2.2.1 ∉ μ.cells)
      (fun t => by simp) (fun t => ex (dirWt t.1 + cellWt t.2.2.1 - cellWt t.2.1.1))).symm
  have hx : dirWt .x = wt2 1 0 := by simp [dirWt, wt2]
  have hy : dirWt .y = wt2 0 1 := by simp [dirWt, wt2]
  have s1 := sum_pairs (μ := μ) (fun c => step .x c ∉ μ.cells) (dirWt .x)
  have s2 := sum_pairs (μ := μ) (fun c => step .y c ∉ μ.cells) (dirWt .y)
  rw [hF, Finset.sum_filter, Fintype.sum_prod_type, sum_dir]
  simp only [Fintype.sum_prod_type]
  rw [add_mul, ← hx, ← hy]
  exact congrArg₂ (· + ·) s1 s2

/-- The character of `ℂ^{B_μ}` with the degrees `ε₁ + ε₂ + d(e)`: `uv Q_μ`. -/
theorem sum_wE :
    ∑ e : Cell μ, ex (wE μ e) = ex (wt2 1 0) * ex (wt2 0 1) * qChar μ.cells := by
  rw [qChar, Finset.mul_sum, ← Finset.sum_coe_sort μ.cells
    (fun e => ex (wt2 1 0) * ex (wt2 0 1) * ex (cellWt e))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ex_uv, Table.ex_mul, wE]

/-- The character of `𝔈_μ`: `uv Q_{B^∂} conj(Q_μ)`. -/
theorem sum_bdPairs :
    ∑ p ∈ bdPairs μ, ex (wM μ p) =
      ex (wt2 1 0) * ex (wt2 0 1) * qChar (bdCells μ) * conj (qChar μ.cells) := by
  have s := sum_pairs (μ := μ) (fun c => step .x (step .y c) ∉ μ.cells) (wt2 1 1)
  rw [bdPairs, Finset.sum_filter, Fintype.sum_prod_type, ex_uv]
  simp only [wM]
  exact s

/-- The sum of the coefficients of `Q_S = Σ_{b ∈ S} e^{d(b)}` is `|S|`. -/
theorem tot_qChar (S : Finset (ℕ × ℕ)) : tot (qChar S) = S.card := by
  rw [qChar, map_sum]
  simp

/-- The sum of the coefficients of `conj(Q_S)` is `|S|`. -/
theorem tot_conj_qChar (S : Finset (ℕ × ℕ)) : tot (conj (qChar S)) = S.card := by
  rw [qChar, Table.conj_sum, map_sum]
  simp [conj_ex']

/-! ## Lemma 3.1 -/

/- Proof (source). `stanley/hidden_structure_2/window_germ_algebraic.tex`, lines 348–400:

348: \begin{lemma}\label{lem:T}
349: $\dim T=2m$, the form $\omega\big((a,b),(a',b')\big):=\tr(ab'-ba')$ is nondegenerate on $T$,
350: and the character of the coordinates on $T$ is
351: \begin{equation}\label{eq:chT}
352:   \conj(Q_\mu)+uv\,Q_\mu-(1-u)(1-v)\,Q_\mu\conj(Q_\mu).
353: \end{equation}
354: \end{lemma}
355:
356: \begin{proof}
357: Let $C$ be the space of all pairs $(a,b)$ of matrices with
358: $\delta(a,b):=[a,Y_1]+[X_1,b]=0$, and $O$ the space of the pairs $([\zeta,X_1],[\zeta,Y_1])$
359: with $\zeta e_0=0$.
360:
361: \emph{The centralizer.} A matrix that commutes with $X_1$ and $Y_1$ and kills $e_0$ is
362: $0$, because $e_0$ is cyclic. So the centralizer is the space of the $f(X_1,Y_1)$, of
363: dimension $m$, and every matrix is the sum of an element of the centralizer and a matrix
364: that kills $e_0$.
365:
366: \emph{$\dim C=m^2+m$ and $\dim O=m^2-m$.} For every matrix $\zeta$,
367: $\tr(\zeta\,\delta(a,b))=\tr([Y_1,\zeta]a)+\tr([\zeta,X_1]b)$. So the orthogonal of the
368: image of $\delta$ for the trace form is the centralizer, the rank of $\delta$ is
369: $m^2-m$, and $\dim C=m^2+m$. The map $\zeta\mapsto([\zeta,X_1],[\zeta,Y_1])$ is injective
370: on the matrices that kill $e_0$.
371:
372: \emph{$C=T\oplus O$.} $O\subset C$ by the Jacobi identity. If
373: $([\zeta,X_1],[\zeta,Y_1])\in\mathrm{Nm}$ and $\zeta e_0=0$, then
374: $\zeta e_{xc}=X_1\zeta e_c$ when $xc\in B_\mu$ and $\zeta e_{yc}=Y_1\zeta e_c$ when
375: $yc\in B_\mu$, so $\zeta=0$: $T\cap O=0$. Let $(a,b)\in C$. Define $\zeta$ by
376: $\zeta e_0:=0$, $\zeta e_{xc}:=X_1\zeta e_c+ae_c$ for $xc\in B_\mu$, and
377: $\zeta e_{yc}:=Y_1\zeta e_c+be_c$ for $yc\in B_\mu$. This is consistent: for
378: $c\in B^\circ$ the two values of $\zeta e_{xyc}$ differ by
379: $(Y_1a+bX_1-X_1b-aY_1)e_c=-\delta(a,b)e_c=0$, and two paths in $B_\mu$ from $(0,0)$ to a
380: cell that go right and down differ by exchanges at such squares. Then
381: $(a,b)-([\zeta,X_1],[\zeta,Y_1])$ lies in $\mathrm{Nm}$ and in $C$. So $\dim T=2m$.
382:
383: \emph{The form.} For every matrix $\zeta$,
384: $\omega\big(([\zeta,X_1],[\zeta,Y_1]),(a',b')\big)=\tr\big(\zeta\,\delta(a',b')\big)$. So $O$,
385: which is also the space of the $([\zeta,X_1],[\zeta,Y_1])$ for all $\zeta$, lies in the
386: orthogonal $C^\omega$ of $C$ for $\omega$ on the space of all pairs, and
387: $\dim C^\omega=2m^2-\dim C=\dim O$: $C^\omega=O$. If $t\in T$ is orthogonal to $T$, it is
388: orthogonal to $C=T\oplus O$, so $t\in O\cap T=0$.
389:
390: \emph{The character.} Write $Q:=Q_\mu$ and $\bar Q:=\conj(Q_\mu)$. The entries $a_{bc}$ and
391: $b_{bc}$ have the degrees $\eo+d(c)-d(b)$ and $\et+d(c)-d(b)$, so the coordinates on the
392: space of all pairs have the character $(u+v)Q\bar Q$. The map $\delta$ is homogeneous when
393: the entry $(b,c)$ of its target has the degree $\eo+\et+d(c)-d(b)$; its image is the
394: orthogonal of the centralizer, which has the basis $m_e(X_1,Y_1)$, $e\in B_\mu$, and the
395: linear form $M\mapsto\tr(m_e(X_1,Y_1)M)$ has the degree $\eo+\et+d(e)$. So the coordinates
396: on the image have the character $uvQ\bar Q-uvQ$, and those on $C$ have
397: $(u+v)Q\bar Q-uvQ\bar Q+uvQ$. The space $O$ is isomorphic, by a homogeneous map, to the space
398: of the matrices $\zeta$ with $\zeta e_0=0$, whose entries $\zeta_{bc}$, $c\ne(0,0)$, have the
399: degrees $d(c)-d(b)$: character $Q\bar Q-\bar Q$. The difference is \eqref{eq:chT}.
400: \end{proof}

Where the Lean proof follows the note, and where it departs from it.

* Followed. The matrices `m_e(X_1, Y_1)` are `sh μ e`, with `X_1 = sh μ (0, 1)` and
  `Y_1 = sh μ (1, 0)` (`mat0_x`, `mat0_y`). The trace identity of line 367 is `trace_id`. The image
  of `δ` on all pairs is the orthogonal of the centralizer (lines 367–368): `trace_sh_dAll` and
  `mem_range_dAll`. The degrees of lines 390–395 are `chartWt μ`, `wM μ` and `wE μ`, and `δ` and
  the forms `M ↦ tr(m_e(X_1, Y_1) M)` are homogeneous (`isWtMap_deltaC`, `isWtMap_tauC`).
* The centralizer (lines 361–364). The Lean statement is `eq_sum_sh_of_comm`: a matrix `ζ` with
  `ζ X_1 e_c = X_1 ζ e_c` for `xc ∈ B_μ` and `ζ Y_1 e_c = Y_1 ζ e_c` for `yc ∈ B_μ` is
  `Σ_e ζ_{e,0} m_e(X_1, Y_1)`. It contains the description of the centralizer and the argument of
  lines 372–375 for `T ∩ O = 0`. The dimension `m` of the centralizer is not used.
* The spaces `C` and `O`, the dimensions `m² + m` and `m² - m`, and `C = T ⊕ O` are not
  formalized. The construction of `ζ` of lines 375–381 is the hypothesis `PathLift` (with `N = B_μ`,
  `X_N = X_1`, `Y_N = Y_1`, `s = -ζ`), used in `exists_tan_of_dAll`: a pair `(a, b)` with
  `δ(a, b) e_c = 0` for `xyc ∈ B_μ` differs from a pair of `Nm` by a pair `([X_1, s], [Y_1, s])`,
  on which `δ` vanishes.
* The dimension and the character. The Lean proof computes the image of `δ` on `Nm`, where the
  note computes `C` and `O`: `δ(Nm) = 𝔈_μ ∩ ker τ` (`map_deltaC`), where `𝔈_μ` is the space of
  the matrices `M` with `M e_c = 0` for `xyc ∈ B_μ` and `τ(M) = (tr(m_e(X_1, Y_1) M))_{e ∈ B_μ}`.
  The inclusion `⊂` is the computation of note lines 200–209 (`delta_apply_of_mem`) and
  `trace_sh_dAll`. The inclusion `⊃` is `mem_range_dAll` followed by `PathLift`. The map `τ` sends
  `𝔈_μ` onto `ℂ^{B_μ}` (`map_tauC`): for a cell `e`, with `k` the largest integer such that
  `e + (k, k) ∈ B_μ`, the matrix unit `E_{(k,k), e+(k,k)}` lies in `𝔈_μ` and `τ` sends it to the
  basis vector `e` (`exists_E_basis`). Two uses of `coordChar_ker_add_map` give
  `ch(T) = ch(Nm) - ch(𝔈_μ) + ch(ℂ^{B_μ}) = (u Q_{E_x} + v Q_{E_y}) conj(Q) - uv Q_{B^∂} conj(Q) + uv Q`,
  and the hypothesis `BorderCharIdentity` turns this into (3.1). The note's count
  `(u + v) Q conj(Q) - uv Q conj(Q) + uv Q - (Q conj(Q) - conj(Q))` is not used. The dimension
  `2m` is the sum of the coefficients of the character (`tot_coordChar`).
* The form (lines 383–388). The identity of line 384 is `trace_id` again. Instead of the count
  `dim C^ω = dim O`, the Lean proof (`symp_nondeg`) takes `t = (a, b) ∈ T` orthogonal to `T`. By
  `PathLift` every pair of `C` is a pair of `T` plus a pair `([X_1, s], [Y_1, s])`, and
  `ω(t, ([X_1, s], [Y_1, s])) = tr(s δ(a, b)) = 0`, so `ω(t, ·)` vanishes on `C = ker δ`. Hence
  `ω(t, ·) = φ ∘ δ` for a linear form `φ = tr(ζ ·)`
  (`LinearMap.range_dualMap_eq_dualAnnihilator_ker`, `dual_repr`), which gives `a = [ζ, X_1]` and
  `b = [ζ, Y_1]`. Since `(a, b) ∈ Nm`, `eq_sum_sh_of_comm` shows that `ζ` commutes with `X_1` and
  `Y_1`, so `t = 0`.
* The empty partition. The note has `μ ≠ ∅` in this section. For `(0, 0) ∉ μ` there are no
  coordinates, and the four parts of `TangentChart` hold with `T = 0` and both sides of (3.1)
  equal to `0`. -/

/-- **Lemma 3.1 of the algebraic window germ note** (`TangentChart`), from `PathLift` and
`BorderCharIdentity`: for every `μ`, `dim T = 2|μ|`, the form `ω` is nondegenerate on `T`, `T` is
homogeneous for the degrees of the coordinates, and the character of the coordinates on `T` is
`conj(Q_μ) + uv Q_μ - (1-u)(1-v) Q_μ conj(Q_μ)`. -/
theorem tangentChart_of (hP : PathLift) (hB : BorderCharIdentity) : TangentChart := by
  intro μ
  by_cases h0 : (0, 0) ∈ μ.cells
  · have hδ := isWtMap_deltaC (μ := μ)
    have hT : IsWtHom (chartWt μ) (tanSpace μ) := by
      rw [← ker_deltaC]
      exact hδ.ker
    have c1 := coordChar_ker_add_map (isWtHom_top (chartWt μ)) hδ
    rw [top_inf_eq, ker_deltaC, map_deltaC hP h0, coordChar_top, sum_chartWt] at c1
    have c2 := coordChar_ker_add_map
      (isWtHom_coordSpan (wM μ) (bdPairs μ : Set (Cell μ × Cell μ))) (isWtMap_tauC (μ := μ))
    rw [map_tauC, coordChar_top, coordChar_coordSpan, sum_wE, sum_bdPairs] at c2
    have hB' := hB μ (by simpa using h0)
    have hch : coordChar (chartWt μ) (tanSpace μ) =
        conj (qChar μ.cells) + ex (wt2 1 0) * ex (wt2 0 1) * qChar μ.cells -
          (1 - ex (wt2 1 0)) * (1 - ex (wt2 0 1)) * qChar μ.cells * conj (qChar μ.cells) := by
      linear_combination c1 - c2 + hB' * conj (qChar μ.cells)
    refine ⟨?_, fun z hz h => symp_nondeg hP h0 z hz h, hT, hch⟩
    have ht := tot_coordChar hT
    rw [hch] at ht
    simp only [map_sub, map_add, map_mul, map_one, tot_ex, tot_qChar, tot_conj_qChar] at ht
    show _ = 2 * μ.cells.card
    have : (Module.finrank ℂ (tanSpace μ) : ℤ) = 2 * μ.cells.card := by
      rw [← ht]
      ring
    exact_mod_cast this
  · have hemp : IsEmpty (Cell μ) :=
      ⟨fun c => h0 (mem_of_le c.2 (Nat.zero_le _) (Nat.zero_le _))⟩
    have hemp' : IsEmpty (ChartVar μ) := ⟨fun v => hemp.false v.1.2.1⟩
    have hcells : μ.cells = ∅ :=
      Finset.eq_empty_of_forall_notMem fun c hc => hemp.false ⟨c, hc⟩
    refine ⟨?_, fun z _ _ => Subsingleton.elim _ _, fun w z _ => ?_, ?_⟩
    · rw [Module.finrank_zero_of_subsingleton]
      show 0 = 2 * μ.cells.card
      rw [hcells]
      rfl
    · rw [Subsingleton.elim (wtProj (chartWt μ) w z) 0]
      exact Submodule.zero_mem _
    · rw [coordChar, hcells]
      simp [qChar, conj]

end

end Tangent

end WGA

end UnionCorr
