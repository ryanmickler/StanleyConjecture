import StanleyConj.WGAGraded

/-!
# Three statements of §3 of the algebraic window germ theorem

Proofs of three statements of `WGADefs.lean`, for §3 of the note
`window_germ_algebraic.tex` (`stanley/hidden_structure_2/`, lines 336–461 of the version of
8 December 2026, ours and unpublished).

* `pathLift : PathLift`: the matrix `s` of Step 2 of the proof of Proposition 3.2
  (lines 441–447), which is also the matrix `ζ` of the proof of Lemma 3.1 (lines 372–378).
* `borderCharIdentity : BorderCharIdentity`: the identity
  `u Q_{E_x} + v Q_{E_y} - uv Q_{B^∂} = 1 - (1-u)(1-v) Q_μ` (lines 455–460).
* `tangentLinearParts : TangentLinearParts`: `T` is the space of the tangent vectors on which the
  linear parts of the elements of `𝔠_μ` vanish (lines 344–346).

Lemmas used in other files: `mat0_apply`, `mul_mat0_apply` (the entries of
`X_1`, `Y_1` and of a product `A X_1`, `A Y_1`), `mat0_comm` (`X_1 Y_1 = Y_1 X_1`), and the
functional `lin1 z` (the linear part of a polynomial evaluated at `z`) with its product rule
`lin1_mul`.
-/

open MvPolynomial

open scoped Matrix

namespace UnionCorr

namespace WGA

open Window Table

noncomputable section

/-! ## The matrices `X_1`, `Y_1` -/

theorem mem_cells' {μ : YoungDiagram} {c : ℕ × ℕ} : c ∈ μ.cells ↔ c ∈ μ :=
  YoungDiagram.mem_cells c

/-- If `xyc` is a cell of `μ`, then `xc`, `yc` and `c` are cells of `μ`. -/
theorem mem_of_step_step {μ : YoungDiagram} {c : ℕ × ℕ}
    (h : step .x (step .y c) ∈ μ.cells) :
    step .x c ∈ μ.cells ∧ step .y c ∈ μ.cells ∧ c ∈ μ.cells := by
  have h' : (c.1 + 1, c.2 + 1) ∈ μ := mem_cells'.1 h
  exact ⟨mem_cells'.2 (μ.up_left_mem (Nat.le_succ _) le_rfl h'),
    mem_cells'.2 (μ.up_left_mem le_rfl (Nat.le_succ _) h'),
    mem_cells'.2 (μ.up_left_mem (Nat.le_succ _) (Nat.le_succ _) h')⟩

/-- The entries of `X_1` (for `.x`) and of `Y_1` (for `.y`): the entry in row `b` and column `c`
is `1` if `b = xc` (or `b = yc`), and `0` otherwise. -/
theorem mat0_apply (μ : YoungDiagram) (d : Dir) (b c : Cell μ) :
    mat0 μ d b c = if b.1 = step d c.1 then 1 else 0 := by
  unfold mat0 mulMat
  by_cases h : step d c.1 ∈ μ.cells
  · simp [h]
  · have hb : b.1 ≠ step d c.1 := fun e => h (e ▸ b.2)
    simp [h, hb]

/-- The column `c` of `A X_1` is the column `xc` of `A` if `xc ∈ B_μ`, and `0` otherwise. The same
holds for `A Y_1` and `yc`. -/
theorem mul_mat0_apply {N : Type*} (μ : YoungDiagram) (A : Matrix N (Cell μ) ℂ) (d : Dir) (k : N)
    (c : Cell μ) :
    (A * mat0 μ d) k c = if h : step d c.1 ∈ μ.cells then A k ⟨step d c.1, h⟩ else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : step d c.1 ∈ μ.cells
  · rw [dif_pos h, Finset.sum_eq_single (⟨step d c.1, h⟩ : Cell μ)]
    · rw [mat0_apply, if_pos rfl, mul_one]
    · intro b _ hb
      rw [mat0_apply, if_neg fun e => hb (Subtype.ext e), mul_zero]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [mat0_apply, if_neg fun e : b.1 = step d c.1 => h (e ▸ b.2), mul_zero]

/-- `X_1` and `Y_1` commute (note line 338). -/
theorem mat0_comm (μ : YoungDiagram) : mat0 μ .x * mat0 μ .y = mat0 μ .y * mat0 μ .x := by
  ext b c
  rw [mul_mat0_apply, mul_mat0_apply]
  simp only [mat0_apply]
  have hxy : step .y (step .x c.1) = step .x (step .y c.1) := rfl
  simp only [hxy]
  by_cases hb : b.1 = step .x (step .y c.1)
  · have hm : step .x (step .y c.1) ∈ μ.cells := hb ▸ b.2
    obtain ⟨h1, h2, -⟩ := mem_of_step_step hm
    rw [dif_pos h2, dif_pos h1]
  · simp only [if_neg hb]
    split_ifs <;> rfl

/-! ## The construction of `s` -/

section PathLift

variable {N : Type} [Fintype N] (μ : YoungDiagram)

/-- The column of the cell `(r, c)` of a matrix from `ℂ^{B_μ}` to `ℂ^N`, and `0` if `(r, c)` is
not a cell of `μ`. -/
def colExt (A : Matrix N (Cell μ) ℂ) (r c : ℕ) : N → ℂ :=
  fun k => if h : (r, c) ∈ μ.cells then A k ⟨(r, c), h⟩ else 0

omit [Fintype N] in
theorem colExt_of_mem (A : Matrix N (Cell μ) ℂ) {r c : ℕ} (h : (r, c) ∈ μ.cells) (k : N) :
    colExt μ A r c k = A k ⟨(r, c), h⟩ := dif_pos h

theorem mul_colExt (B : Matrix N N ℂ) (A : Matrix N (Cell μ) ℂ) {r c : ℕ} (h : (r, c) ∈ μ.cells)
    (k : N) : (B * A) k ⟨(r, c), h⟩ = (B *ᵥ colExt μ A r c) k := by
  show ∑ j, B k j * A j ⟨(r, c), h⟩ = ∑ j, B k j * colExt μ A r c j
  exact Finset.sum_congr rfl fun j _ => by rw [colExt_of_mem μ A h]

/-- The column `s e_{(r, 0)}`: `s e_{(0,0)} = 0` and `s e_{(r+1, 0)} = Y_N s e_{(r,0)} - q e_{(r,0)}`. -/
def liftCol0 (YN : Matrix N N ℂ) (q : Matrix N (Cell μ) ℂ) : ℕ → N → ℂ
  | 0 => 0
  | r + 1 => YN *ᵥ liftCol0 YN q r - colExt μ q r 0

/-- The column `s e_{(r, c)}`: `s e_{(r, c+1)} = X_N s e_{(r,c)} - p e_{(r,c)}`, starting from
`liftCol0` in column `0`. It is defined for all `(r, c)`, with the columns of `p`, `q` at the
places outside `μ` equal to `0`. -/
def liftCol (XN YN : Matrix N N ℂ) (p q : Matrix N (Cell μ) ℂ) (r : ℕ) : ℕ → N → ℂ
  | 0 => liftCol0 μ YN q r
  | c + 1 => XN *ᵥ liftCol XN YN p q r c - colExt μ p r c

/-- The matrix `s` from `ℂ^{B_μ}` to `ℂ^N` with the columns `liftCol`. -/
def liftMat (XN YN : Matrix N N ℂ) (p q : Matrix N (Cell μ) ℂ) : Matrix N (Cell μ) ℂ :=
  fun k c => liftCol μ XN YN p q c.1.1 c.1.2 k

/-- The relation `s e_{yc} = Y_N s e_c - q e_c` for `yc ∈ B_μ`, by induction on the column. -/
theorem liftCol_succ_row (XN YN : Matrix N N ℂ) (p q : Matrix N (Cell μ) ℂ)
    (hXY : XN * YN = YN * XN)
    (hd : ∀ (k : N) (c : Cell μ), step .x (step .y c.1) ∈ μ.cells →
      (XN * q - q * mat0 μ .x - YN * p + p * mat0 μ .y) k c = 0)
    (r c : ℕ) (h : (r + 1, c) ∈ μ.cells) :
    liftCol μ XN YN p q (r + 1) c =
      YN *ᵥ liftCol μ XN YN p q r c - colExt μ q r c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    obtain ⟨h2, h1, h0⟩ := mem_of_step_step (μ := μ) (c := (r, c)) h
    have h1' : (r + 1, c) ∈ μ.cells := h1
    have h2' : (r, c + 1) ∈ μ.cells := h2
    have key : XN *ᵥ colExt μ q r c + colExt μ p (r + 1) c =
        YN *ᵥ colExt μ p r c + colExt μ q r (c + 1) := by
      funext k
      have hk := hd k ⟨(r, c), h0⟩ h
      have e1 : (q * mat0 μ .x) k ⟨(r, c), h0⟩ = q k ⟨(r, c + 1), h2'⟩ := by
        rw [mul_mat0_apply]
        exact dif_pos h2'
      have e2 : (p * mat0 μ .y) k ⟨(r, c), h0⟩ = p k ⟨(r + 1, c), h1'⟩ := by
        rw [mul_mat0_apply]
        exact dif_pos h1'
      rw [Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, mul_colExt, mul_colExt, e1,
        e2] at hk
      rw [Pi.add_apply, Pi.add_apply, colExt_of_mem μ p h1', colExt_of_mem μ q h2']
      linear_combination hk
    show XN *ᵥ liftCol μ XN YN p q (r + 1) c - colExt μ p (r + 1) c =
      YN *ᵥ (XN *ᵥ liftCol μ XN YN p q r c - colExt μ p r c) - colExt μ q r (c + 1)
    rw [ih h1', Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hXY, sub_sub, sub_sub, key]

end PathLift

/- Proof (source). `window_germ_algebraic.tex`, lines 441–447 (Step 2 of the proof of
Proposition 3.2):

  "Define $s$ from $\CC^{B_\mu}$ to $\CC^S$ by $se_0:=0$,
  $se_{xc}:=X_Tse_c-pe_c$ for $xc\in B_\mu$, $se_{yc}:=Y_Tse_c-qe_c$ for $yc\in B_\mu$. It is
  consistent, because for $c\in B^\circ$ the two values of $se_{xyc}$ differ by $d(p,q)e_c$.
  Put $p':=p-(X_Ts-sX_1)$ and $q':=q-(Y_Ts-sY_1)$. Then $(p',q')\in\mathrm{Nm}_{PQ}$"

and lines 376–378 (proof of Lemma 3.1): "two paths in $B_\mu$ from $(0,0)$ to a cell that go
right and down differ by exchanges at such squares".

Departure. The note defines `s e_c` along any path from `(0,0)` to `c` that goes right and down,
and says that two paths differ by exchanges at squares. The Lean proof fixes one path: down
column `0` to the row of `c`, then right along the row (`liftCol0`, `liftCol`). The relation for
a step to the right then holds by definition, and the relation for a step down
(`liftCol_succ_row`) is proved by induction on the column, with one exchange at a square in each
step. The columns of `p`, `q` are extended by `0` outside `μ`, so that the recursion is defined on
all of `ℕ × ℕ`. -/
/-- **`PathLift`** (Step 2 of the proof of Proposition 3.2 of `window_germ_algebraic.tex`): let
`X_N`, `Y_N` be commuting matrices on `ℂ^N`, and `p`, `q` matrices from `ℂ^{B_μ}` to `ℂ^N` with
`d(p, q) e_c = 0` for every cell `c` with `xyc ∈ B_μ`, where
`d(p, q) = X_N q - q X_1 - Y_N p + p Y_1`, `X_1 = X_μ(0)`, `Y_1 = Y_μ(0)` and `e_c` is the basis
vector of the cell `c`. Then there is `s` from `ℂ^{B_μ}` to `ℂ^N` such that
`(p - (X_N s - s X_1)) e_c = 0` when `xc ∈ B_μ` and `(q - (Y_N s - s Y_1)) e_c = 0` when
`yc ∈ B_μ`. -/
theorem pathLift : PathLift := by
  intro μ N _ _ XN YN p q hXY hd
  refine ⟨liftMat μ XN YN p q, ?_, ?_⟩
  · rintro k ⟨⟨r, c⟩, h0⟩ hc
    rw [Matrix.sub_apply, Matrix.sub_apply, mul_mat0_apply, dif_pos hc]
    have e : (XN * liftMat μ XN YN p q) k ⟨(r, c), h0⟩ =
        (XN *ᵥ liftCol μ XN YN p q r c) k := rfl
    rw [e]
    show p k ⟨(r, c), h0⟩ - ((XN *ᵥ liftCol μ XN YN p q r c) k -
      (XN *ᵥ liftCol μ XN YN p q r c - colExt μ p r c) k) = 0
    rw [Pi.sub_apply, colExt_of_mem μ p h0]
    ring
  · rintro k ⟨⟨r, c⟩, h0⟩ hc
    rw [Matrix.sub_apply, Matrix.sub_apply, mul_mat0_apply, dif_pos hc]
    have e : (YN * liftMat μ XN YN p q) k ⟨(r, c), h0⟩ =
        (YN *ᵥ liftCol μ XN YN p q r c) k := rfl
    rw [e]
    have e2 := liftCol_succ_row μ XN YN p q hXY hd r c hc
    show q k ⟨(r, c), h0⟩ - ((YN *ᵥ liftCol μ XN YN p q r c) k -
      liftCol μ XN YN p q (r + 1) c k) = 0
    rw [e2, Pi.sub_apply, colExt_of_mem μ q h0]
    ring

/-! ## The identity of characters -/

/-- A sum over the cells `c` of `μ` with `e c ∉ μ` is the sum over all cells minus the sum over
the cells with `e c ∈ μ`. -/
theorem sum_filter_not_mem (μ : YoungDiagram) (e : ℕ × ℕ → ℕ × ℕ) (g : ℕ × ℕ → Char) :
    ∑ c ∈ μ.cells.filter (fun c => e c ∉ μ.cells), g (e c) =
      ∑ c ∈ μ.cells, g (e c) - ∑ c ∈ μ.cells.filter (fun c => e c ∈ μ.cells), g (e c) := by
  rw [eq_sub_iff_add_eq']
  exact Finset.sum_filter_add_sum_filter_not μ.cells (fun c => e c ∈ μ.cells) fun c => g (e c)

/-- For an injective map `e` of the cells whose image in `μ` is the set of the cells of `μ` with
the property `P`: the sum of `g (e c)` over the cells `c` of `μ` with `e c ∈ μ` is the sum of
`g` over the cells of `μ` with `P`. -/
theorem sum_shift (μ : YoungDiagram) (e : ℕ × ℕ → ℕ × ℕ) (he : Function.Injective e)
    (P : ℕ × ℕ → Prop) [DecidablePred P] (h1 : ∀ c, P (e c))
    (h2 : ∀ c' ∈ μ.cells, P c' → ∃ c ∈ μ.cells, e c = c') (g : ℕ × ℕ → Char) :
    ∑ c ∈ μ.cells.filter (fun c => e c ∈ μ.cells), g (e c) = ∑ c ∈ μ.cells.filter P, g c := by
  have hset : (μ.cells.filter fun c => e c ∈ μ.cells).image e = μ.cells.filter P := by
    ext c'
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨c, ⟨-, hec⟩, rfl⟩
      exact ⟨hec, h1 c⟩
    · rintro ⟨hc', hP⟩
      obtain ⟨c, hc, rfl⟩ := h2 c' hc' hP
      exact ⟨c, ⟨hc, hc'⟩, rfl⟩
  rw [← hset, Finset.sum_image fun a _ b _ h => he h]

theorem step_x_inj : Function.Injective (step .x) := by
  rintro ⟨r, c⟩ ⟨r', c'⟩ h
  simp only [step, Prod.mk.injEq] at h
  simp only [Prod.mk.injEq]
  omega

theorem step_y_inj : Function.Injective (step .y) := by
  rintro ⟨r, c⟩ ⟨r', c'⟩ h
  simp only [step, Prod.mk.injEq] at h
  simp only [Prod.mk.injEq]
  omega

/-- `u · u^c v^r` is the monomial of the cell `x(r, c)`. -/
theorem u_mul_cell (c : ℕ × ℕ) : M 1 0 * M c.2 c.1 = M (step .x c).2 (step .x c).1 := by
  rw [M_mul]
  refine M_congr ?_ ?_
  · show (1 : ℤ) + c.2 = ((c.2 + 1 : ℕ) : ℤ)
    push_cast
    ring
  · show (0 : ℤ) + c.1 = (c.1 : ℤ)
    ring

/-- `v · u^c v^r` is the monomial of the cell `y(r, c)`. -/
theorem v_mul_cell (c : ℕ × ℕ) : M 0 1 * M c.2 c.1 = M (step .y c).2 (step .y c).1 := by
  rw [M_mul]
  refine M_congr ?_ ?_
  · show (0 : ℤ) + c.2 = (c.2 : ℤ)
    ring
  · show (1 : ℤ) + c.1 = ((c.1 + 1 : ℕ) : ℤ)
    push_cast
    ring

/-- The cells `(r, c)` of `μ` with `r = 0` or `c = 0` excluded, by inclusion and exclusion: the
only cell with `r = 0` and `c = 0` is `(0, 0)`. -/
theorem sum_corner (μ : YoungDiagram) (h00 : (0, 0) ∈ μ) (g : ℕ × ℕ → Char) :
    ∑ c ∈ μ.cells, g c - ∑ c ∈ μ.cells.filter (fun c => c.2 ≠ 0), g c -
        ∑ c ∈ μ.cells.filter (fun c => c.1 ≠ 0), g c +
        ∑ c ∈ μ.cells.filter (fun c => c.1 ≠ 0 ∧ c.2 ≠ 0), g c = g (0, 0) := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have h : ∀ c ∈ μ.cells, (g c - (if c.2 ≠ 0 then g c else 0) - (if c.1 ≠ 0 then g c else 0) +
      if c.1 ≠ 0 ∧ c.2 ≠ 0 then g c else 0) = if c = (0, 0) then g (0, 0) else 0 := by
    rintro ⟨r, c⟩ -
    by_cases hr : r = 0 <;> by_cases hc : c = 0 <;> simp [hr, hc]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq', if_pos (mem_cells'.2 h00)]

/- Proof (source). `window_germ_algebraic.tex`, lines 455–460:

  "For the second,
  $(1-u)Q_\mu=\sum_{r<\ell}v^r-uQ_{E_x}$, so
  $1-(1-u)(1-v)Q_\mu=v^\ell+uQ_{E_x}-uvQ_{E_x}$, and
  $u(Q_{B^\partial}-Q_{E_x})=Q_{E_y}-v^{\ell-1}$, because $c\mapsto xc$ is a bijection from
  the cells of $B^\partial\setminus E_x$ onto the cells of $E_y$ outside column $0$. The two
  together give $u\,Q_{E_x}+v\,Q_{E_y}-uv\,Q_{B^\partial}=1-(1-u)(1-v)Q_\mu$."

Departure. The Lean proof does not use the number `ℓ` of the rows or the two intermediate
identities. With `g(c) = u^c v^r` for `c = (r, c)`, it writes
`u Q_{E_x} = Σ_{c ∈ μ} g(xc) - Σ_{c ∈ μ, xc ∈ μ} g(xc)` (`sum_filter_not_mem`), and the same for
`v Q_{E_y}` with `yc` and for `uv Q_{B^∂}` with `xyc`. The maps `c ↦ xc`, `c ↦ yc`, `c ↦ xyc`
are bijections from the cells `c` of `μ` with image in `μ` onto the cells of `μ` outside column
`0`, outside row `0`, and outside both (`sum_shift`). Since
`(1-u)(1-v) Q_μ = Σ_{c ∈ μ} (g(c) - g(xc) - g(yc) + g(xyc))`, the identity becomes the inclusion
and exclusion `sum_corner`: the sum of `g` over the cells of `μ`, minus the sum over the cells
outside column `0`, minus the sum over the cells outside row `0`, plus the sum over the cells
outside both, is `g(0, 0) = 1`. This uses `(0, 0) ∈ μ`. -/
/-- **`BorderCharIdentity`**: for every `μ` with `(0, 0) ∈ μ`,
`u Q_{E_x} + v Q_{E_y} - uv Q_{B^∂} = 1 - (1-u)(1-v) Q_μ`, where `u = e^{ε₁}`, `v = e^{ε₂}`,
`Q_S` is the sum of the monomials `u^c v^r` of the cells `(r, c) ∈ S`, `E_x` (`E_y`) is the set of
the cells `c` of `μ` with `xc ∉ μ` (`yc ∉ μ`), and `B^∂` is the set of those with `xyc ∉ μ`. -/
theorem borderCharIdentity : BorderCharIdentity := by
  intro μ h00
  set g : ℕ × ℕ → Char := fun c => M c.2 c.1 with hg
  have hQ : qChar μ.cells = ∑ c ∈ μ.cells, g c := qChar_eq _
  have hu : M 1 0 * ∑ c ∈ μ.cells, g c = ∑ c ∈ μ.cells, g (step .x c) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => u_mul_cell c
  have hv : M 0 1 * ∑ c ∈ μ.cells, g c = ∑ c ∈ μ.cells, g (step .y c) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => v_mul_cell c
  have huv : M 1 0 * M 0 1 * ∑ c ∈ μ.cells, g c = ∑ c ∈ μ.cells, g (step .x (step .y c)) := by
    rw [mul_assoc, hv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => u_mul_cell (step .y c)
  have hEx : M 1 0 * qChar (exCells μ .x) =
      ∑ c ∈ μ.cells, g (step .x c) - ∑ c ∈ μ.cells.filter (fun c => c.2 ≠ 0), g c := by
    rw [qChar_eq, exCells, Finset.mul_sum, Finset.sum_congr rfl fun c _ => u_mul_cell c]
    rw [← sum_shift μ (step .x) step_x_inj (fun c => c.2 ≠ 0) (fun c => Nat.succ_ne_zero _) ?_ g]
    · exact sum_filter_not_mem μ (step .x) g
    · rintro ⟨r, c⟩ hc hP
      obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hP
      exact ⟨(r, c), mem_cells'.2
        (μ.up_left_mem le_rfl (Nat.le_succ _) (mem_cells'.1 hc)), rfl⟩
  have hEy : M 0 1 * qChar (exCells μ .y) =
      ∑ c ∈ μ.cells, g (step .y c) - ∑ c ∈ μ.cells.filter (fun c => c.1 ≠ 0), g c := by
    rw [qChar_eq, exCells, Finset.mul_sum, Finset.sum_congr rfl fun c _ => v_mul_cell c]
    rw [← sum_shift μ (step .y) step_y_inj (fun c => c.1 ≠ 0) (fun c => Nat.succ_ne_zero _) ?_ g]
    · exact sum_filter_not_mem μ (step .y) g
    · rintro ⟨r, c⟩ hc hP
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hP
      exact ⟨(r, c), mem_cells'.2
        (μ.up_left_mem (Nat.le_succ _) le_rfl (mem_cells'.1 hc)), rfl⟩
  have hBd : M 1 0 * M 0 1 * qChar (bdCells μ) =
      ∑ c ∈ μ.cells, g (step .x (step .y c)) -
        ∑ c ∈ μ.cells.filter (fun c => c.1 ≠ 0 ∧ c.2 ≠ 0), g c := by
    rw [qChar_eq, bdCells, mul_assoc, Finset.mul_sum,
      Finset.sum_congr rfl fun c _ => v_mul_cell c, Finset.mul_sum,
      Finset.sum_congr rfl fun c _ => u_mul_cell (step .y c)]
    rw [← sum_shift μ (fun c => step .x (step .y c)) (step_x_inj.comp step_y_inj)
      (fun c => c.1 ≠ 0 ∧ c.2 ≠ 0) (fun c => ⟨Nat.succ_ne_zero _, Nat.succ_ne_zero _⟩) ?_ g]
    · exact sum_filter_not_mem μ (fun c => step .x (step .y c)) g
    · rintro ⟨r, c⟩ hc ⟨hr, hP⟩
      obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hP
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
      exact ⟨(r, c), mem_cells'.2
        (μ.up_left_mem (Nat.le_succ _) (Nat.le_succ _) (mem_cells'.1 hc)), rfl⟩
  have hc := sum_corner μ h00 g
  have h1 : g (0, 0) = 1 := one_eq.symm
  show M 1 0 * qChar (exCells μ .x) + M 0 1 * qChar (exCells μ .y) -
      M 1 0 * M 0 1 * qChar (bdCells μ) = 1 - (1 - M 1 0) * (1 - M 0 1) * qChar μ.cells
  rw [hEx, hEy, hBd, hQ]
  linear_combination -hu - hv + huv + hc + h1

/-! ## The linear part of a polynomial -/

section Lin1

variable {σ : Type*}

/-- The homogeneous component of degree `1` of `q · X_v` is `q(0) X_v`. -/
theorem homogeneousComponent_one_mul_X (q : MvPolynomial σ ℂ) (v : σ) :
    homogeneousComponent 1 (q * X v) = C (constantCoeff q) * X v := by
  have h := sum_homogeneousComponent q
  have h' : homogeneousComponent 1 (q * X v) = homogeneousComponent 1
      ((∑ i ∈ Finset.range (q.totalDegree + 1), homogeneousComponent i q) * X v) := by rw [h]
  rw [h', Finset.sum_mul, map_sum, Finset.sum_eq_single 0]
  · rw [homogeneousComponent_of_mem
      ((homogeneousComponent_isHomogeneous 0 q).mul (isHomogeneous_X ℂ v)), if_pos rfl,
      homogeneousComponent_zero]
    rfl
  · intro i _ hi
    rw [homogeneousComponent_of_mem
      ((homogeneousComponent_isHomogeneous i q).mul (isHomogeneous_X ℂ v)), if_neg]
    omega
  · intro hn
    exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) hn

/-- The linear part of the polynomial `f`, evaluated at `z`: the derivative of `f` at `0` in the
direction `z`. -/
def lin1 (z : σ → ℂ) (f : MvPolynomial σ ℂ) : ℂ := eval z (homogeneousComponent 1 f)

/-- The linear part at `z` of `f + g` is the sum of the linear parts of `f` and `g`. -/
theorem lin1_add (z : σ → ℂ) (f g : MvPolynomial σ ℂ) : lin1 z (f + g) = lin1 z f + lin1 z g := by
  simp only [lin1, map_add]

/-- The linear part at `z` of `f - g` is the difference of the linear parts of `f` and `g`. -/
theorem lin1_sub (z : σ → ℂ) (f g : MvPolynomial σ ℂ) : lin1 z (f - g) = lin1 z f - lin1 z g := by
  simp only [lin1, map_sub]

theorem lin1_zero (z : σ → ℂ) : lin1 z (0 : MvPolynomial σ ℂ) = 0 := by
  simp only [lin1, map_zero]

/-- The linear part at `z` of a finite sum is the sum of the linear parts. -/
theorem lin1_sum {ι : Type*} (z : σ → ℂ) (s : Finset ι) (f : ι → MvPolynomial σ ℂ) :
    lin1 z (∑ i ∈ s, f i) = ∑ i ∈ s, lin1 z (f i) := by
  simp only [lin1, map_sum]

/-- A constant has linear part `0`. -/
theorem lin1_C (z : σ → ℂ) (a : ℂ) : lin1 z (C a : MvPolynomial σ ℂ) = 0 := by
  rw [lin1, homogeneousComponent_of_mem (isHomogeneous_C σ a), if_neg one_ne_zero, map_zero]

/-- The linear part of `q · X_v` at `z` is `q(0) z_v`. -/
theorem lin1_mul_X (z : σ → ℂ) (q : MvPolynomial σ ℂ) (v : σ) :
    lin1 z (q * X v) = constantCoeff q * z v := by
  rw [lin1, homogeneousComponent_one_mul_X, map_mul, eval_C, eval_X]

/-- The linear part of the coordinate `X_v` at `z` is `z_v`. -/
theorem lin1_X (z : σ → ℂ) (v : σ) : lin1 z (X v : MvPolynomial σ ℂ) = z v := by
  have h := lin1_mul_X z 1 v
  rwa [one_mul, map_one, one_mul] at h

/-- The product rule for the linear part: `(hg)_1 = h(0) g_1 + h_1 g(0)`. -/
theorem lin1_mul (z : σ → ℂ) (h g : MvPolynomial σ ℂ) :
    lin1 z (h * g) = constantCoeff h * lin1 z g + lin1 z h * constantCoeff g := by
  induction h using MvPolynomial.induction_on with
  | C a =>
    rw [lin1_C, zero_mul, add_zero, constantCoeff_C, lin1, homogeneousComponent_C_mul, map_mul,
      eval_C]
    rfl
  | add p q hp hq =>
    rw [add_mul, lin1_add, hp, hq, map_add, lin1_add]
    ring
  | mul_X p v _ =>
    rw [show p * X v * g = p * g * X v by ring, lin1_mul_X, lin1_mul_X, map_mul, map_mul,
      constantCoeff_X]
    ring

end Lin1

/-! ## `T` and the linear parts of the elements of `𝔠_μ` -/

/-- The value at `0` of the generic matrix is `X_1` or `Y_1`. -/
theorem constantCoeff_genMat (μ : YoungDiagram) (d : Dir) (b c : Cell μ) :
    constantCoeff (genMat μ d b c) = mat0 μ d b c := by
  unfold genMat mat0 mulMat
  split_ifs <;> first | exact constantCoeff_X (R := ℂ) _ | simp

/-- The entry `(b, c)` of `tanMat μ d z` is the coordinate `z^d_{b,c}` when `dc ∉ B_μ`, and `0`
otherwise. -/
theorem tanMat_apply (μ : YoungDiagram) (d : Dir) (z : ChartVar μ → ℂ) (b c : Cell μ) :
    tanMat μ d z b c = if h : step d c.1 ∉ μ.cells then z ⟨(d, b, c), h⟩ else 0 := rfl

/-- The linear part at `z` of the generic matrix `X_μ` (for `.x`) or `Y_μ` (for `.y`) is the
matrix `tanMat μ .x z` or `tanMat μ .y z`. -/
theorem lin1_genMat (μ : YoungDiagram) (d : Dir) (z : ChartVar μ → ℂ) (b c : Cell μ) :
    lin1 z (genMat μ d b c) = tanMat μ d z b c := by
  have h1 : lin1 z (1 : MvPolynomial (ChartVar μ) ℂ) = 0 := by
    have h := lin1_C z (1 : ℂ)
    rwa [C_1] at h
  rw [tanMat_apply]
  by_cases h : step d c.1 ∉ μ.cells
  · have e : genMat μ d b c = X ⟨(d, b, c), h⟩ := dif_pos h
    rw [e, dif_pos h]
    exact lin1_X z _
  · rw [dif_neg h]
    by_cases hb : b.1 = step d c.1
    · have e : genMat μ d b c = 1 := by
        unfold genMat mulMat
        rw [dif_neg h, if_pos hb]
      rw [e, h1]
    · have e : genMat μ d b c = 0 := by
        unfold genMat mulMat
        rw [dif_neg h, if_neg hb]
      rw [e, lin1_zero]

/-- The generators of `𝔠_μ` vanish at `0`. -/
theorem constantCoeff_chartGen (μ : YoungDiagram) (b c : Cell μ) :
    constantCoeff ((genMat μ .x * genMat μ .y - genMat μ .y * genMat μ .x) b c) = 0 := by
  have h := congrFun (congrFun (mat0_comm μ) b) c
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, map_sub, map_sum, map_sum]
  simp only [map_mul, constantCoeff_genMat]
  rw [h, sub_self]

/-- The linear part at `z` of the generator `(b, c)` of `𝔠_μ` (the entry `(b, c)` of
`[X_μ, Y_μ]`) is the entry `(b, c)` of `δ = [A, Y_1] + [X_1, B]`, with `A = tanMat μ .x z` and
`B = tanMat μ .y z`. -/
theorem lin1_chartGen (μ : YoungDiagram) (z : ChartVar μ → ℂ) (b c : Cell μ) :
    lin1 z ((genMat μ .x * genMat μ .y - genMat μ .y * genMat μ .x) b c) = delta μ z b c := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, lin1_sub, lin1_sum, lin1_sum]
  simp only [lin1_mul, constantCoeff_genMat, lin1_genMat]
  show _ = ((tanMat μ .x z * mat0 μ .y - mat0 μ .y * tanMat μ .x z) +
    (mat0 μ .x * tanMat μ .y z - tanMat μ .y z * mat0 μ .x)) b c
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    Matrix.mul_apply, Matrix.mul_apply, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/- Proof (source). `window_germ_algebraic.tex`, lines 338–346:

  "Write $X_1:=X_\mu(0)$ and $Y_1:=Y_\mu(0)$; they commute, and $e_0$ is cyclic. Let
  $\mathrm{Nm}$ be the space of the pairs $(a,b)$ of matrices on $\CC^{B_\mu}$ with $ae_c=0$
  for $c\notin E_x$ and $be_c=0$ for $c\notin E_y$, and
  \[ T:=\{(a,b)\in\mathrm{Nm}:\ [a,Y_1]+[X_1,b]=0\}. \]
  $\mathrm{Nm}$ is the tangent space of $\AAA_\mu$ at $0$, with $a$ and $b$ the derivatives of
  $X_\mu$ and $Y_\mu$, and $T$ is the space of the tangent vectors on which the linear parts
  of the elements of $\fc_\mu$ vanish."

Departure. The note states this without proof. The Lean proof: the generators of `𝔠_μ` are the
entries of `[X_μ, Y_μ]`, they vanish at `0` because `X_1` and `Y_1` commute
(`constantCoeff_chartGen`), and by the product rule `lin1_mul` their linear parts at `z` are the
entries of `δ(a, b)` (`lin1_chartGen`). Every element of `𝔠_μ` vanishes at `0`, and by the product
rule the linear part of `h g` at `z` is `h(0)` times the linear part of `g` when `g(0) = 0`. So
the linear parts of all elements of `𝔠_μ` vanish at `z` exactly when those of the generators
do. -/
/-- **`TangentLinearParts`**: a tangent vector `z` of `𝔸_μ` at `0` lies in `T` exactly when the
linear part (homogeneous component of degree `1`) of every element of `𝔠_μ` vanishes at `z`. -/
theorem tangentLinearParts : TangentLinearParts := by
  intro μ z
  rw [tanSpace, LinearMap.mem_ker]
  constructor
  · intro hz f hf
    have key : constantCoeff f = 0 ∧ lin1 z f = 0 := by
      refine Submodule.span_induction (p := fun f _ => constantCoeff f = 0 ∧ lin1 z f = 0)
        ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨⟨b, c⟩, rfl⟩
        refine ⟨constantCoeff_chartGen μ b c, ?_⟩
        show lin1 z ((genMat μ .x * genMat μ .y - genMat μ .y * genMat μ .x) b c) = 0
        rw [lin1_chartGen, hz]
        rfl
      · exact ⟨map_zero _, lin1_zero z⟩
      · rintro x y _ _ ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
        exact ⟨by rw [map_add, hx1, hy1, add_zero], by rw [lin1_add, hx2, hy2, add_zero]⟩
      · rintro a x _ ⟨hx1, hx2⟩
        rw [smul_eq_mul]
        exact ⟨by rw [map_mul, hx1, mul_zero], by rw [lin1_mul, hx1, hx2, mul_zero, mul_zero,
          add_zero]⟩
    exact key.2
  · intro h
    ext b c
    rw [← lin1_chartGen]
    exact h _ (Ideal.subset_span ⟨(b, c), rfl⟩)

end

end WGA

end UnionCorr
