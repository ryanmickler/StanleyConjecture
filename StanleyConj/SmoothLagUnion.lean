import StanleyConj.SmoothLagrangian
import StanleyConj.UnionChartBasis
import StanleyConj.WGAOpenPoint
import StanleyConj.WGAIdealMatch
import StanleyConj.WGAChartNum

/-!
# The form `sympT` vanishes on the Zariski tangent spaces of `𝔏` at the points of `unionSet`

This file proves `sympT_eq_zero_of_mem_unionSet`: at every point `p` of `unionSet μ ν lam`, the
form `sympT = ω_μ + ω_ν - ω_λ` vanishes on the tangent space `WGA.tanAt (unionIdeal μ ν lam) p`.
It is a step of the proof of `UnionCorr.StanleySmooth.tangentCone_lagrangian`
(`SmoothOneHook.lean`). The proof is by matrix algebra on the charts, and the statement is ours.

## The matrices

For a point `z` of the chart space of the triple (over any commutative ring `R`):
* `blk z d` is the block diagonal matrix `diag(X_μ(z_1), X_ν(z_2))` (for `d = .x`) or
  `diag(Y_μ(z_1), Y_ν(z_2))` (for `d = .y`), indexed by `Cell μ ⊕ Cell ν`.
* `v00` is the vector `e_{(0,0)} ⊕ e_{(0,0)}` of `R^{Cell μ ⊕ Cell ν}`.
* For a bijection `e : Cell λ ≃ Cell μ ⊕ Cell ν`, `PT e z = WGA.mvOf (blk z) e v00` is the matrix
  whose column `c ∈ λ` is `m_c(blk z) v00`, with rows reindexed by `e`.
* `ET e z d = (blk z d)_e PT e z - PT e z M_λ(z_3)_d`, where `(·)_e` is the reindexing by `e` and
  `M_λ(z_3)_d = mulMat lam (comp3 z) d`.

## The argument

At a point `p` of `unionSet`, `pointIdeal λ (z_3) = I_1 ⊓ I_2` is the annihilator of the pair
`blk p` (`pointIdeal_eq_span_blk`), so `WGA.OpenPoint.mvOf_intertwine` gives `ET e p d = 0`
(`ET_eq_zero`). Since this holds at every point of `unionSet`, the entries of the generic matrix
`ET e X d` lie in `unionIdeal` (`ET_mem_unionIdeal`). The matrix `P_0 = PT e p` is invertible
(`det_PT_ne_zero`). The derivative of `ET e X d` at `p` in the direction of a tangent vector `w`
vanishes, which gives `γ_d = P_0⁻¹ (α_d)_e P_0 + [M_d, A]` (`tanMat_lam_eq_gauge`), with
`γ_d = tanMat lam d (comp3 w)`, `α_d = diag(tanMat μ d (comp1 w), tanMat ν d (comp2 w))`,
`M_d = mulMat lam (comp3 p) d` and `A = P_0⁻¹ D_p(PT e X)(w)`. The pair `P_0⁻¹ (α_d)_e P_0`
satisfies the linearized commutation relation (`gauge_comm`, from `linComm_of_tanAt`), and
`trace_gauge` then gives `ω_λ(γ, γ') = ω_μ + ω_ν`.

## Conventions

* The arguments of `blk`, `PT`, `ET` are the point `z : TVar μ ν lam → R`, not its components,
  because `comp1`, `comp2`, `comp3` are defined only for `ℂ`-valued points. The components are
  `z ∘ Sum.inl`, `z ∘ Sum.inr ∘ Sum.inl`, `z ∘ Sum.inr ∘ Sum.inr`, equal by definition to
  `comp1 z`, `comp2 z`, `comp3 z` for `R = ℂ`.
* `WGA.OpenPoint.mvOf_intertwine` states `(M d)_e N = N M_ν(z_2)_d` for `N = mvOf M e v` and
  `e : Cell ν ≃ S`. Here `ν := λ`, `S := Cell μ ⊕ Cell ν`, `M := blk p`, so the bijection is
  `e : Cell λ ≃ Cell μ ⊕ Cell ν`; it exists by `Fintype.equivOfCardEq` when
  `|λ| = |μ| + |ν|`.
* `dMat_mulMat_rename` is stated for every map `ι : ChartVar ρ → β` of the variables.
* `linComm_of_tanAt` is stated for every map `ι` of the variables with `z ∘ ι ∈ U_ρ` for all
  `z ∈ unionSet`, and needs no hypothesis on `p`. It does not use `chartIdealT_le_unionIdeal`:
  the entries of the generic commutator vanish on `unionSet` directly
  (`mem_unionIdeal_of_map_eval`).
* `sympT_eq_zero_of_equiv` is the statement with a given bijection `e`.
-/

open MvPolynomial Matrix
open scoped Matrix

namespace UnionCorr

namespace SmoothLag

open WGA ChartBasis StanleySmooth

noncomputable section

/-! ## Matrix algebra -/

section MatrixAlgebra

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The commutator `U V - V U`. -/
def cm (U V : Matrix n n R) : Matrix n n R := U * V - V * U

omit [DecidableEq n] in
/-- The trace of a commutator is `0` (`Matrix.trace_mul_comm`). -/
theorem trace_cm (U V : Matrix n n R) : trace (cm U V) = 0 := by
  rw [cm, trace_sub, trace_mul_comm, sub_self]

/- Proof (source). In TeX: with
$[U,V]=UV-VU$, the difference of the two sides is
$h_1A'-Ah_2+[Y,\alpha A']-[X,\beta A']+[X,A\beta']-[Y,A\alpha']+[X,AYA']+[AXA',Y]
+[Y,AA'X]-[X,AA'Y]+AA'[X,Y]-A[X,Y]A'$, with $h_1=[\alpha,Y]+[X,\beta]$ and
$h_2=[\alpha',Y]+[X,\beta']$; this identity holds in every ring (`noncomm_ring`). With
$h_1=h_2=0$, $[X,Y]=0$ and $\operatorname{tr}[U,V]=0$ its trace is $0$. -/
/-- **The trace identity of the gauge relation.** Let `X Y = Y X`, and let `(α, β)` and `(α', β')`
satisfy `[α, Y] + [X, β] = 0` and `[α', Y] + [X, β'] = 0`. Then for all `A`, `A'`,
`tr((α + [X, A])(β' + [Y, A']) - (β + [Y, A])(α' + [X, A'])) = tr(α β' - β α')`.
The proof is an identity in the ring of matrices (`noncomm_ring`) and `trace_cm`. -/
theorem trace_gauge (X Y A A' α β α' β' : Matrix n n R) (hXY : X * Y = Y * X)
    (h₁ : α * Y - Y * α + (X * β - β * X) = 0)
    (h₂ : α' * Y - Y * α' + (X * β' - β' * X) = 0) :
    trace ((α + (X * A - A * X)) * (β' + (Y * A' - A' * Y)) -
        (β + (Y * A - A * Y)) * (α' + (X * A' - A' * X))) = trace (α * β' - β * α') := by
  have key : (α + (X * A - A * X)) * (β' + (Y * A' - A' * Y)) -
        (β + (Y * A - A * Y)) * (α' + (X * A' - A' * X)) - (α * β' - β * α') =
      (α * Y - Y * α + (X * β - β * X)) * A' - A * (α' * Y - Y * α' + (X * β' - β' * X)) +
        cm Y (α * A') - cm X (β * A') + cm X (A * β') - cm Y (A * α') +
        cm X (A * Y * A') + cm (A * X * A') Y + cm Y (A * A' * X) - cm X (A * A' * Y) +
        A * A' * (X * Y - Y * X) - A * (X * Y - Y * X) * A' := by
    simp only [cm]
    noncomm_ring
  rw [← sub_eq_zero, ← trace_sub, key, h₁, h₂, hXY, sub_self]
  simp only [zero_mul, mul_zero, sub_zero, trace_add, trace_sub, trace_cm, trace_zero, add_zero]

omit [DecidableEq n] in
/-- The trace of a block matrix is the sum of the traces of its diagonal blocks
(`Fintype.sum_sum_type`). -/
theorem trace_fromBlocks {m : Type*} [Fintype m] (A : Matrix n n R) (B : Matrix n m R)
    (C : Matrix m n R) (D : Matrix m m R) : trace (fromBlocks A B C D) = trace A + trace D := by
  simp only [trace, diag, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂]

omit [DecidableEq n] in
/-- Reindexing a square matrix by a bijection does not change its trace (`Equiv.sum_comp`). -/
theorem trace_submatrix_equiv {m : Type*} [Fintype m] (M : Matrix n n R) (e : m ≃ n) :
    trace (M.submatrix e e) = trace M := by
  simp only [trace, diag, submatrix_apply]
  exact Equiv.sum_comp e (fun i => M i i)

omit [Fintype n] [DecidableEq n] in
/-- `fromBlocks A B C D - fromBlocks A' B' C' D'` is the block matrix of the differences. -/
theorem fromBlocks_sub' {m : Type*} (A A' : Matrix n n R) (B B' : Matrix n m R)
    (C C' : Matrix m n R) (D D' : Matrix m m R) :
    fromBlocks A B C D - fromBlocks A' B' C' D' =
      fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, ← sub_eq_add_neg, ← sub_eq_add_neg,
    ← sub_eq_add_neg, ← sub_eq_add_neg]

omit [Fintype n] [DecidableEq n] in
/-- Reindexing rows by `r` and columns by `c` commutes with addition of square matrices:
`(A + B)_{r,c} = A_{r,c} + B_{r,c}`. -/
theorem submatrix_add_apply {l m : Type*} (A B : Matrix n n R) (r : l → n) (c : m → n) :
    (A + B).submatrix r c = A.submatrix r c + B.submatrix r c :=
  rfl

omit [Fintype n] [DecidableEq n] in
/-- Reindexing rows by `r` and columns by `c` commutes with subtraction of square matrices:
`(A - B)_{r,c} = A_{r,c} - B_{r,c}`. -/
theorem submatrix_sub_apply {l m : Type*} (A B : Matrix n n R) (r : l → n) (c : m → n) :
    (A - B).submatrix r c = A.submatrix r c - B.submatrix r c :=
  rfl

omit [Fintype n] [DecidableEq n] in
/-- Reindexing the zero matrix gives the zero matrix. -/
theorem submatrix_zero_apply {l m : Type*} (r : l → n) (c : m → n) :
    (0 : Matrix n n R).submatrix r c = 0 :=
  rfl

/-- If `P Q = 1`, then `(Q U P)(Q V P) = Q (U V) P`. -/
theorem conj_mul_conj {P Q : Matrix n n R} (hPQ : P * Q = 1) (U V : Matrix n n R) :
    Q * U * P * (Q * V * P) = Q * (U * V) * P := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P Q, hPQ, Matrix.one_mul]

/-- If `P Q = 1`, then `tr(Q U P) = tr U` (`Matrix.trace_mul_comm`). -/
theorem trace_conj {P Q : Matrix n n R} (hPQ : P * Q = 1) (U : Matrix n n R) :
    trace (Q * U * P) = trace U := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]

end MatrixAlgebra

/-! ## The block matrices and the matrices `PT`, `ET` -/

section Defs

variable {R : Type*} [CommRing R] {μ ν lam : YoungDiagram}

/-- **The block diagonal pair** `diag(X_μ(z_1), X_ν(z_2))` (for `.x`) and
`diag(Y_μ(z_1), Y_ν(z_2))` (for `.y`) at a point `z` of the chart space of the triple, with
`z_1 = z ∘ Sum.inl` and `z_2 = z ∘ Sum.inr ∘ Sum.inl`. -/
def blk (z : TVar μ ν lam → R) (d : Dir) : Matrix (Cell μ ⊕ Cell ν) (Cell μ ⊕ Cell ν) R :=
  fromBlocks (mulMat μ (z ∘ Sum.inl) d) 0 0 (mulMat ν (z ∘ Sum.inr ∘ Sum.inl) d)

/-- **The vector `e_{(0,0)} ⊕ e_{(0,0)}`** of `R^{Cell μ ⊕ Cell ν}`. -/
def v00 : Cell μ ⊕ Cell ν → R :=
  Sum.elim (fun c => if c.1 = (0, 0) then 1 else 0) (fun c => if c.1 = (0, 0) then 1 else 0)

/-- **The matrix `P_T`**: `WGA.mvOf (blk z) e v00`, whose entry `(b, c)` is the component `e b` of
`m_c(blk z) v00`, for a bijection `e : Cell λ ≃ Cell μ ⊕ Cell ν`. -/
def PT (e : Cell lam ≃ Cell μ ⊕ Cell ν) (z : TVar μ ν lam → R) : Matrix (Cell lam) (Cell lam) R :=
  mvOf (blk z) e v00

/-- **The matrix `E_T`**: `(blk z d)_e P_T - P_T M_λ(z_3)_d`, where `(·)_e` is the reindexing by
`e` and `z_3 = z ∘ Sum.inr ∘ Sum.inr`. -/
def ET (e : Cell lam ≃ Cell μ ⊕ Cell ν) (z : TVar μ ν lam → R) (d : Dir) :
    Matrix (Cell lam) (Cell lam) R :=
  (blk z d).submatrix e e * PT e z - PT e z * mulMat lam (z ∘ Sum.inr ∘ Sum.inr) d

/-- **The block diagonal tangent pair** `diag(tanMat μ d (comp1 w), tanMat ν d (comp2 w))` of a
tangent vector `w` of the chart space of the triple. -/
def tanBlk (w : TVar μ ν lam → ℂ) (d : Dir) : Matrix (Cell μ ⊕ Cell ν) (Cell μ ⊕ Cell ν) ℂ :=
  fromBlocks (tanMat μ d (comp1 w)) 0 0 (tanMat ν d (comp2 w))

end Defs

/-! ## 2a: maps of the coefficient ring and derivatives -/

section Maps

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {μ ν lam : YoungDiagram}

/-- `φ(blk z d) = blk (φ ∘ z) d` (`Matrix.fromBlocks_map`, `ChartNum.map_mulMat`). -/
theorem map_blk (z : TVar μ ν lam → R) (d : Dir) : (blk z d).map φ = blk (φ ∘ z) d := by
  rw [blk, blk, fromBlocks_map, ChartNum.map_mulMat, ChartNum.map_mulMat,
    Matrix.map_zero _ (map_zero φ), Matrix.map_zero _ (map_zero φ)]
  rfl

/-- For a ring homomorphism `φ`, a pair of square matrices `M = (A, B)` and a cell `b = (r, c)`,
applying `φ` to the entries of `m_b(M) = A^c B^r` gives `m_b` of the pair `(φ(A), φ(B))`. -/
theorem map_cellPow {n : Type*} [Fintype n] [DecidableEq n] (M : Dir → Matrix n n R)
    (b : ℕ × ℕ) : (cellPow M b).map φ = cellPow (fun d => (M d).map φ) b := by
  simp only [cellPow, ← RingHom.mapMatrix_apply, map_mul, map_pow]

/-- `φ(mvOf M e v) = mvOf (φ(M)) e (φ ∘ v)` (`RingHom.map_mulVec`, `map_cellPow`). -/
theorem map_mvOf {ρ : YoungDiagram} {n : Type*} [Fintype n] [DecidableEq n]
    (M : Dir → Matrix n n R) (e : Cell ρ ≃ n) (v : n → R) :
    (mvOf M e v).map φ = mvOf (fun d => (M d).map φ) e (φ ∘ v) := by
  ext b c
  simp only [Matrix.map_apply, mvOf]
  rw [RingHom.map_mulVec, map_cellPow]

/-- A ring homomorphism `φ`, applied to the entries of the vector `v00 = e_{(0,0)} ⊕ e_{(0,0)}`,
gives the vector `v00` over the target ring. -/
theorem comp_v00 : φ ∘ (v00 : Cell μ ⊕ Cell ν → R) = v00 := by
  funext c
  rcases c with c | c <;> simp only [Function.comp_apply, v00, Sum.elim_inl, Sum.elim_inr] <;>
    split_ifs <;> simp

/-- **`φ(P_T(z)) = P_T(φ ∘ z)`** (`map_mvOf`, `map_blk`, `comp_v00`). -/
theorem map_PT (e : Cell lam ≃ Cell μ ⊕ Cell ν) (z : TVar μ ν lam → R) :
    (PT e z).map φ = PT e (φ ∘ z) := by
  rw [PT, PT, map_mvOf, comp_v00]
  congr 1
  funext d
  exact map_blk φ z d

/-- **`φ(E_T(z)) = E_T(φ ∘ z)`** (`map_blk`, `map_PT`, `ChartNum.map_mulMat`). -/
theorem map_ET (e : Cell lam ≃ Cell μ ⊕ Cell ν) (z : TVar μ ν lam → R) (d : Dir) :
    (ET e z d).map φ = ET e (φ ∘ z) d := by
  rw [ET, ET, Matrix.map_sub _ (map_sub φ), Matrix.map_mul, Matrix.map_mul, ← submatrix_map,
    map_blk, map_PT, ChartNum.map_mulMat]
  rfl

end Maps

section Deriv

variable {β : Type*} [Fintype β]

/-- **The derivative of a generic chart matrix.** For a map `ι` of the variables of `U_ρ` to the
variables `β`, the derivative at `b` in the direction `v` of `mulMat ρ (X ∘ ι) d` is
`tanMat ρ d (v ∘ ι)` (`IdealMatch.derivAt_X`, `IdealMatch.derivAt_C`). -/
theorem dMat_mulMat_rename {ρ : YoungDiagram} (ι : ChartVar ρ → β) (b v : β → ℂ) (d : Dir) :
    IdealMatch.dMat b v (mulMat ρ ((X : β → MvPolynomial β ℂ) ∘ ι) d) = tanMat ρ d (v ∘ ι) := by
  ext i c
  rw [IdealMatch.dMat, Matrix.map_apply]
  by_cases h : step d c.1 ∈ ρ.cells
  · rw [mulMat, dif_neg (not_not.2 h)]
    show _ = if h' : step d c.1 ∉ ρ.cells then _ else 0
    rw [dif_neg (not_not.2 h)]
    split_ifs
    · rw [← C_1, IdealMatch.derivAt_C]
    · rw [← C_0, IdealMatch.derivAt_C]
  · rw [mulMat, dif_pos h]
    show derivAt b (X (ι _)) v = if h' : step d c.1 ∉ ρ.cells then _ else 0
    rw [dif_pos h]
    exact IdealMatch.derivAt_X b v _

variable {μ ν lam : YoungDiagram}

/-- **The derivative of the generic block pair** at `p` in the direction `v` is `tanBlk v d`
(`Matrix.fromBlocks_map`, `dMat_mulMat_rename`). -/
theorem dMat_blk (p v : TVar μ ν lam → ℂ) (d : Dir) :
    IdealMatch.dMat p v (blk (X : TVar μ ν lam → MvPolynomial (TVar μ ν lam) ℂ) d) =
      tanBlk v d := by
  have hf : (fun g => derivAt p g v) (0 : MvPolynomial (TVar μ ν lam) ℂ) = 0 := by
    simp only [map_zero, LinearMap.zero_apply]
  rw [blk, IdealMatch.dMat, fromBlocks_map, tanBlk, Matrix.map_zero _ hf, Matrix.map_zero _ hf]
  congr 1
  · exact dMat_mulMat_rename Sum.inl p v d
  · exact dMat_mulMat_rename (Sum.inr ∘ Sum.inl) p v d

/-- The derivative of a reindexed matrix is the reindexed derivative. -/
theorem dMat_submatrix {l m l' m' : Type*} (b v : β → ℂ) (M : Matrix l m (MvPolynomial β ℂ))
    (r : l' → l) (c : m' → m) :
    IdealMatch.dMat b v (M.submatrix r c) = (IdealMatch.dMat b v M).submatrix r c :=
  rfl

end Deriv

/-! ## 2b: evaluation at a block diagonal pair -/

section Block

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Evaluation at a block diagonal pair.**
`f(diag(A, A'), diag(B, B')) = diag(f(A, B), f(A', B'))` (`Matrix.fromBlocks_diagonal_pow`, `Matrix.fromBlocks_multiply`). -/
theorem evalPair_fromBlocks (A B : Matrix m m ℂ) (A' B' : Matrix n n ℂ) (f : Plane) :
    evalPair (fromBlocks A 0 0 A') (fromBlocks B 0 0 B') f =
      fromBlocks (evalPair A B f) 0 0 (evalPair A' B' f) := by
  refine induction_on' f (fun d a => ?_) (fun p q hp hq => ?_)
  · rw [evalPair_monomial, evalPair_monomial, evalPair_monomial, fromBlocks_diagonal_pow,
      fromBlocks_diagonal_pow, fromBlocks_multiply, fromBlocks_smul]
    simp
  · rw [evalPair_add, evalPair_add, evalPair_add, hp, hq, fromBlocks_add]
    simp only [add_zero]

end Block

section Union

variable {μ ν lam : YoungDiagram}

/-- At a point whose first two components are chart points, the two matrices of `blk` commute
(`Matrix.fromBlocks_multiply`). -/
theorem commute_blk {p : TVar μ ν lam → ℂ} (h1 : IsChartPoint μ (comp1 p))
    (h2 : IsChartPoint ν (comp2 p)) : Commute (blk p .x) (blk p .y) := by
  have h1' : mulMat μ (p ∘ Sum.inl) .x * mulMat μ (p ∘ Sum.inl) .y =
      mulMat μ (p ∘ Sum.inl) .y * mulMat μ (p ∘ Sum.inl) .x := h1
  have h2' : mulMat ν (p ∘ Sum.inr ∘ Sum.inl) .x * mulMat ν (p ∘ Sum.inr ∘ Sum.inl) .y =
      mulMat ν (p ∘ Sum.inr ∘ Sum.inl) .y * mulMat ν (p ∘ Sum.inr ∘ Sum.inl) .x := h2
  show blk p .x * blk p .y = blk p .y * blk p .x
  rw [blk, blk, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h1', h2']

/-- **The ideal of `z_3` is the annihilator of the block pair.** At a point `p` of `unionSet`,
`pointIdeal λ (comp3 p) = I_1 ⊓ I_2` is the ideal of the polynomials `f` with `f(blk p) = 0`
(`OpenPoint.span_eq_ker`, `ChartBasis.pointIdeal_eq_ker`, `evalPair_fromBlocks`). -/
theorem pointIdeal_eq_span_blk {p : TVar μ ν lam → ℂ} (hp : p ∈ unionSet μ ν lam) :
    pointIdeal lam (comp3 p) = Ideal.span {f | evalPair (blk p .x) (blk p .y) f = 0} := by
  obtain ⟨h1, h2, -, -, h5⟩ := hp
  rw [OpenPoint.span_eq_ker (commute_blk h1 h2), h5, pointIdeal_eq_ker h1, pointIdeal_eq_ker h2]
  ext f
  rw [Ideal.mem_inf, RingHom.mem_ker, RingHom.mem_ker, RingHom.mem_ker, evalHom_apply, blk, blk,
    evalPair_fromBlocks, ← fromBlocks_zero, fromBlocks_inj]
  exact ⟨fun ⟨a, b⟩ => ⟨a, rfl, rfl, b⟩, fun ⟨a, _, _, b⟩ => ⟨a, b⟩⟩

/-! ## 2c, 2d: `E_T` vanishes on `unionSet` -/

/-- **`E_T(p) = 0` at the points of `unionSet`** (`OpenPoint.mvOf_intertwine` with `M = blk p`,
`z_2 = comp3 p`, and `pointIdeal_eq_span_blk`). -/
theorem ET_eq_zero (e : Cell lam ≃ Cell μ ⊕ Cell ν) {p : TVar μ ν lam → ℂ}
    (hp : p ∈ unionSet μ ν lam) (d : Dir) : ET e p d = 0 := by
  rw [ET, sub_eq_zero]
  exact OpenPoint.mvOf_intertwine (commute_blk hp.1 hp.2.1) hp.2.2.1 (pointIdeal_eq_span_blk hp)
    e v00 d

/-- A matrix of polynomials whose values at all points of `unionSet` are `0` has its entries in
`unionIdeal` (`MvPolynomial.mem_vanishingIdeal_iff`). -/
theorem mem_unionIdeal_of_map_eval {l m : Type*} (M : Matrix l m (MvPolynomial (TVar μ ν lam) ℂ))
    (hM : ∀ z ∈ unionSet μ ν lam, M.map (eval z) = 0) (b : l) (c : m) :
    M b c ∈ unionIdeal μ ν lam := by
  rw [unionIdeal, mem_vanishingIdeal_iff]
  intro z hz
  have h := congrFun (congrFun (hM z hz) b) c
  rw [Matrix.map_apply] at h
  exact h

/-- **The entries of the generic `E_T` lie in `unionIdeal`** (`map_ET`, `ChartNum.eval_comp_X`,
`ET_eq_zero`). -/
theorem ET_mem_unionIdeal (e : Cell lam ≃ Cell μ ⊕ Cell ν) (d : Dir) (b c : Cell lam) :
    ET e (X : TVar μ ν lam → MvPolynomial (TVar μ ν lam) ℂ) d b c ∈ unionIdeal μ ν lam := by
  refine mem_unionIdeal_of_map_eval _ (fun z hz => ?_) b c
  rw [map_ET, ChartNum.eval_comp_X]
  exact ET_eq_zero e hz d

/-! ## 2e: `P_T` is invertible -/

/-- If `f(X(z), Y(z)) e_{(0,0)} = 0` at a point `z` of `U_ρ`, then `f ∈ I(z)`
(`ChartBasis.mem_pointIdeal_iff`; for `ρ = ∅` the ideal `I(z)` is the whole ring). -/
theorem mem_pointIdeal_of_mulVec {ρ : YoungDiagram} {z : ChartVar ρ → ℂ} (hz : IsChartPoint ρ z)
    {f : Plane}
    (hf : evalPair (mulMat ρ z .x) (mulMat ρ z .y) f *ᵥ
      (fun c : Cell ρ => if c.1 = (0, 0) then (1 : ℂ) else 0) = 0) :
    f ∈ pointIdeal ρ z := by
  by_cases h0 : (0, 0) ∈ ρ.cells
  · rw [mem_pointIdeal_iff hz h0, phi_apply]
    have hs : (Pi.single ⟨(0, 0), h0⟩ 1 : Cell ρ → ℂ) =
        fun c : Cell ρ => if c.1 = (0, 0) then (1 : ℂ) else 0 := by
      funext c
      simp only [Pi.single_apply, Subtype.ext_iff]
    rw [hs]
    exact hf
  · have : IsEmpty (Cell ρ) :=
      ⟨fun c => h0 (ρ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) c.2)⟩
    have h1 : (1 : Plane) ∈ pointIdeal ρ z :=
      Ideal.subset_span (show evalPair _ _ 1 = 0 from Subsingleton.elim _ _)
    rw [← mul_one f]
    exact (pointIdeal ρ z).mul_mem_left f h1

/- Proof (source). The proof of `WGA.OpenPoint.mvOf_det_ne_zero`, with the cyclicity of `v`
replaced by the two components. In TeX: let $P_Tg=0$ and $F=\sum_cg_c\,m_c$. Then
$F(\mathrm{blk})v_{00}=0$ (`mvOf_mulVec`), and $F(\mathrm{blk})=\operatorname{diag}(F(X_1,Y_1),
F(X_2,Y_2))$, so $F(X_i,Y_i)e_{(0,0)}=0$ and $F\in I_1\cap I_2=I_3$. The classes of the $m_c$,
$c\in\lambda$, are linearly independent modulo $I_3$ (`chart_monomialBasis`), so $g=0$. -/
/-- **`det P_T(p) ≠ 0` at the points of `unionSet`**, including the cases `μ = ∅` and `ν = ∅`
(`OpenPoint.mvOf_mulVec`, `evalPair_fromBlocks`, `mem_pointIdeal_of_mulVec`,
`chart_monomialBasis`). -/
theorem det_PT_ne_zero (e : Cell lam ≃ Cell μ ⊕ Cell ν) {p : TVar μ ν lam → ℂ}
    (hp : p ∈ unionSet μ ν lam) : (PT e p).det ≠ 0 := by
  intro h0
  obtain ⟨g, hg0, hg⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hg0
  have hc := commute_blk hp.1 hp.2.1
  set F : Plane := ∑ c : Cell lam, g c • cellMono c.1 with hFdef
  have hFe : evalHom hc F = ∑ c : Cell lam, g c • cellPow (blk p) c.1 := by
    rw [hFdef, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, OpenPoint.evalHom_cellMono]
  have hF : evalHom hc F *ᵥ v00 = 0 := by
    funext k
    obtain ⟨b, rfl⟩ := e.surjective k
    rw [hFe, ← OpenPoint.mvOf_mulVec]
    exact congrFun hg b
  rw [evalHom_apply, blk, blk, evalPair_fromBlocks, fromBlocks_mulVec] at hF
  have hF1 := congrArg (fun w => w ∘ Sum.inl) hF
  have hF2 := congrArg (fun w => w ∘ Sum.inr) hF
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero,
    zero_add] at hF1 hF2
  have hm1 : F ∈ pointIdeal μ (comp1 p) := mem_pointIdeal_of_mulVec hp.1 hF1
  have hm2 : F ∈ pointIdeal ν (comp2 p) := mem_pointIdeal_of_mulVec hp.2.1 hF2
  have hmem : F ∈ pointIdeal lam (comp3 p) := by
    rw [hp.2.2.2.2]
    exact Ideal.mem_inf.mpr ⟨hm1, hm2⟩
  have hli := (chart_monomialBasis lam (comp3 p) hp.2.2.1).1.1
  rw [Fintype.linearIndependent_iff] at hli
  funext c
  exact hli g (by rw [← mk_sum, Ideal.Quotient.eq_zero_iff_mem]; exact hmem) c

/-! ## 2g: the linearized commutation relations -/

/-- **The linearized commutation relation.** Let `ι` map the variables of `U_ρ` to those of the
triple, with `z ∘ ι ∈ U_ρ` for every `z ∈ unionSet`. For a tangent vector `v` of `unionIdeal` at
any point `p`, with `a = tanMat ρ .x (v ∘ ι)`, `b = tanMat ρ .y (v ∘ ι)`, `X = X_ρ(p ∘ ι)`,
`Y = Y_ρ(p ∘ ι)`: `[a, Y] + [X, b] = 0`. The entries of the generic `XY - YX` lie in
`unionIdeal` (`mem_unionIdeal_of_map_eval`), and their derivative at `p` in the direction `v` is
`[a, Y] + [X, b]` (`IdealMatch.dMat_mul`, `dMat_mulMat_rename`). -/
theorem linComm_of_tanAt {ρ : YoungDiagram} (ι : ChartVar ρ → TVar μ ν lam)
    (hι : ∀ z ∈ unionSet μ ν lam, IsChartPoint ρ (z ∘ ι)) {p v : TVar μ ν lam → ℂ}
    (hv : v ∈ tanAt (unionIdeal μ ν lam) p) :
    tanMat ρ .x (v ∘ ι) * mulMat ρ (p ∘ ι) .y - mulMat ρ (p ∘ ι) .y * tanMat ρ .x (v ∘ ι) +
      (mulMat ρ (p ∘ ι) .x * tanMat ρ .y (v ∘ ι) - tanMat ρ .y (v ∘ ι) * mulMat ρ (p ∘ ι) .x) =
      0 := by
  set G : Dir → Matrix (Cell ρ) (Cell ρ) (MvPolynomial (TVar μ ν lam) ℂ) :=
    fun d => mulMat ρ ((X : TVar μ ν lam → MvPolynomial (TVar μ ν lam) ℂ) ∘ ι) d with hG
  have hGe : ∀ z d, (G d).map (eval z) = mulMat ρ (z ∘ ι) d := by
    intro z d
    rw [hG, ChartNum.map_mulMat, ← Function.comp_assoc, ChartNum.eval_comp_X]
  have hmem : ∀ b c, (G .x * G .y - G .y * G .x) b c ∈ unionIdeal μ ν lam := by
    refine mem_unionIdeal_of_map_eval _ (fun z hz => ?_)
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, hGe, hGe]
    exact sub_eq_zero.mpr (hι z hz)
  have hD : IdealMatch.dMat p v (G .x * G .y - G .y * G .x) = 0 := by
    ext b c
    exact mem_tanAt.mp hv _ (hmem b c)
  rw [IdealMatch.dMat_sub, IdealMatch.dMat_mul, IdealMatch.dMat_mul, hGe, hGe, hG,
    dMat_mulMat_rename, dMat_mulMat_rename] at hD
  rw [← hD]
  abel

/-- The linearized commutation relation for the block pair: `[α_x, blk_y] + [blk_x, α_y] = 0`
with `α_d = tanBlk v d` (`linComm_of_tanAt` for `μ` and `ν`, `Matrix.fromBlocks_multiply`). -/
theorem linComm_blk {p v : TVar μ ν lam → ℂ} (hv : v ∈ tanAt (unionIdeal μ ν lam) p) :
    tanBlk v .x * blk p .y - blk p .y * tanBlk v .x +
      (blk p .x * tanBlk v .y - tanBlk v .y * blk p .x) = 0 := by
  have h1 := linComm_of_tanAt (Sum.inl : ChartVar μ → TVar μ ν lam) (fun z hz => hz.1) hv
  have h2 := linComm_of_tanAt (Sum.inr ∘ Sum.inl : ChartVar ν → TVar μ ν lam)
    (fun z hz => hz.2.1) hv
  rw [tanBlk, tanBlk, blk, blk]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    fromBlocks_sub', fromBlocks_add, sub_self]
  rw [← fromBlocks_zero]
  exact congrArg₂ (fun A D => fromBlocks A 0 0 D) h1 h2

/-! ## 2h: the gauge relation and isotropy -/

/- Proof (source). Plan, step 2h. In TeX: with $P_0=P_T(p)$, $Q=P_0^{-1}$,
$B'_d=(\mathrm{blk}\,p)_{d,e}$, $M_d=M_\lambda(z_3)_d$, $\Pi=D_p P_T(w)$, the derivative of $E_T$ at $p$ in the direction $w$ is
$B'_d\Pi+(\alpha_d)_eP_0-P_0\gamma_d-\Pi M_d=0$ (`ET_mem_unionIdeal`, `IdealMatch.dMat_mul`).
From $E_T(p)=0$, $B'_dP_0=P_0M_d$, so $QB'_d=QB'_dP_0Q=M_dQ$. Then
$\gamma_d=QP_0\gamma_d=QB'_d\Pi+Q(\alpha_d)_eP_0-Q\Pi M_d=Q(\alpha_d)_eP_0+M_dA-AM_d$ with
$A=Q\Pi$. -/
/-- **The gauge relation.** At a point `p` of `unionSet`, for a tangent vector `w` of `unionIdeal`
at `p`, with `P_0 = P_T(p)`, `A = P_0⁻¹ D_p(P_T)(w)` and `M_d = mulMat lam (comp3 p) d`:
`tanMat lam d (comp3 w) = P_0⁻¹ (tanBlk w d)_e P_0 + (M_d A - A M_d)`
(`ET_mem_unionIdeal`, `ET_eq_zero`, `det_PT_ne_zero`, `IdealMatch.dMat_mul`, `dMat_blk`,
`dMat_mulMat_rename`). -/
theorem tanMat_lam_eq_gauge (e : Cell lam ≃ Cell μ ⊕ Cell ν) {p w : TVar μ ν lam → ℂ}
    (hp : p ∈ unionSet μ ν lam) (hw : w ∈ tanAt (unionIdeal μ ν lam) p) (d : Dir) :
    tanMat lam d (comp3 w) =
      (PT e p)⁻¹ * (tanBlk w d).submatrix e e * PT e p +
        (mulMat lam (comp3 p) d *
            ((PT e p)⁻¹ * IdealMatch.dMat p w
              (PT e (X : TVar μ ν lam → MvPolynomial (TVar μ ν lam) ℂ))) -
          ((PT e p)⁻¹ * IdealMatch.dMat p w
              (PT e (X : TVar μ ν lam → MvPolynomial (TVar μ ν lam) ℂ))) *
            mulMat lam (comp3 p) d) := by
  set Xg : TVar μ ν lam → MvPolynomial (TVar μ ν lam) ℂ := X with hXg
  set P₀ := PT e p with hP₀
  set Q := P₀⁻¹ with hQ
  set Dp := IdealMatch.dMat p w (PT e Xg) with hDp
  have hU : IsUnit P₀.det := isUnit_iff_ne_zero.mpr (det_PT_ne_zero e hp)
  have hQP : Q * P₀ = 1 := Matrix.nonsing_inv_mul P₀ hU
  have hPQ : P₀ * Q = 1 := Matrix.mul_nonsing_inv P₀ hU
  have hev : (eval p : MvPolynomial (TVar μ ν lam) ℂ →+* ℂ) ∘ Xg = p := ChartNum.eval_comp_X p
  have hD : IdealMatch.dMat p w (ET e Xg d) = 0 := by
    ext b c
    exact mem_tanAt.mp hw _ (ET_mem_unionIdeal e d b c)
  have hB : ((blk Xg d).submatrix e e).map (eval p) = (blk p d).submatrix e e := by
    rw [← submatrix_map, map_blk, hev]
  have hP : (PT e Xg).map (eval p) = P₀ := by rw [map_PT, hev]
  have hM : (mulMat lam (Xg ∘ Sum.inr ∘ Sum.inr) d).map (eval p) = mulMat lam (comp3 p) d := by
    rw [ChartNum.map_mulMat, ← Function.comp_assoc, hev]
    rfl
  have hdM : IdealMatch.dMat p w (mulMat lam (Xg ∘ Sum.inr ∘ Sum.inr) d) =
      tanMat lam d (comp3 w) :=
    dMat_mulMat_rename (Sum.inr ∘ Sum.inr) p w d
  rw [ET, IdealMatch.dMat_sub, IdealMatch.dMat_mul, IdealMatch.dMat_mul, hB, hP, hM, hdM,
    dMat_submatrix, dMat_blk] at hD
  have hE : (blk p d).submatrix e e * P₀ = P₀ * mulMat lam (comp3 p) d :=
    sub_eq_zero.mp (ET_eq_zero e hp d)
  have hPγ : P₀ * tanMat lam d (comp3 w) = (blk p d).submatrix e e * Dp +
      (tanBlk w d).submatrix e e * P₀ - Dp * mulMat lam (comp3 p) d := by
    rw [hDp, sub_eq_zero.mp hD, add_sub_cancel_right]
  have hQB : Q * (blk p d).submatrix e e = mulMat lam (comp3 p) d * Q := by
    calc Q * (blk p d).submatrix e e = Q * ((blk p d).submatrix e e * P₀) * Q := by
          rw [Matrix.mul_assoc Q, Matrix.mul_assoc, hPQ, Matrix.mul_one]
      _ = mulMat lam (comp3 p) d * Q := by
          rw [hE, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  calc tanMat lam d (comp3 w) = Q * (P₀ * tanMat lam d (comp3 w)) := by
        rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
    _ = _ := by
        rw [hPγ, Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc Q, hQB]
        simp only [Matrix.mul_assoc]
        abel

/- Proof (source). In TeX: $M_d=QB'_dP_0$ (from $B'_dP_0=P_0M_d$), and
$(QUP_0)(QVP_0)=Q\,UV\,P_0$ (`conj_mul_conj`). So the left side is
$Q\,([\alpha_x,\mathrm{blk}_y]+[\mathrm{blk}_x,\alpha_y])_e\,P_0$, which is $0$ by
`linComm_blk` (`Matrix.submatrix_mul_equiv`). -/
/-- **The conjugated tangent pair satisfies the linearized commutation relation** with respect to
`M_d = mulMat lam (comp3 p) d`: with `α̃_d = P_0⁻¹ (tanBlk w d)_e P_0`,
`[α̃_x, M_y] + [M_x, α̃_y] = 0` (`ET_eq_zero`, `det_PT_ne_zero`, `linComm_blk`,
`conj_mul_conj`). -/
theorem gauge_comm (e : Cell lam ≃ Cell μ ⊕ Cell ν) {p w : TVar μ ν lam → ℂ}
    (hp : p ∈ unionSet μ ν lam) (hw : w ∈ tanAt (unionIdeal μ ν lam) p) :
    (PT e p)⁻¹ * (tanBlk w .x).submatrix e e * PT e p * mulMat lam (comp3 p) .y -
        mulMat lam (comp3 p) .y * ((PT e p)⁻¹ * (tanBlk w .x).submatrix e e * PT e p) +
      (mulMat lam (comp3 p) .x * ((PT e p)⁻¹ * (tanBlk w .y).submatrix e e * PT e p) -
        (PT e p)⁻¹ * (tanBlk w .y).submatrix e e * PT e p * mulMat lam (comp3 p) .x) = 0 := by
  set P₀ := PT e p with hP₀
  set Q := P₀⁻¹ with hQ
  have hU : IsUnit P₀.det := isUnit_iff_ne_zero.mpr (det_PT_ne_zero e hp)
  have hQP : Q * P₀ = 1 := Matrix.nonsing_inv_mul P₀ hU
  have hPQ : P₀ * Q = 1 := Matrix.mul_nonsing_inv P₀ hU
  have hM : ∀ d, mulMat lam (comp3 p) d = Q * (blk p d).submatrix e e * P₀ := by
    intro d
    have hE : (blk p d).submatrix e e * P₀ = P₀ * mulMat lam (comp3 p) d :=
      sub_eq_zero.mp (ET_eq_zero e hp d)
    rw [Matrix.mul_assoc, hE, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  rw [hM .x, hM .y, conj_mul_conj hPQ, conj_mul_conj hPQ, conj_mul_conj hPQ, conj_mul_conj hPQ,
    submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv]
  have h := linComm_blk (p := p) hw
  have h' : Q * ((tanBlk w .x * blk p .y - blk p .y * tanBlk w .x +
      (blk p .x * tanBlk w .y - tanBlk w .y * blk p .x)).submatrix e e) * P₀ = 0 := by
    rw [h, submatrix_zero_apply, Matrix.mul_zero, Matrix.zero_mul]
  rw [← h', submatrix_add_apply, submatrix_sub_apply, submatrix_sub_apply]
  noncomm_ring

/-- `tr(α_x α'_y - α_y α'_x) = ω_μ(w_1, w'_1) + ω_ν(w_2, w'_2)` for the block diagonal tangent
pairs `α = tanBlk w`, `α' = tanBlk w'` (`Matrix.fromBlocks_multiply`, `trace_fromBlocks`). -/
theorem trace_tanBlk (w w' : TVar μ ν lam → ℂ) :
    trace (tanBlk w .x * tanBlk w' .y - tanBlk w .y * tanBlk w' .x) =
      symp μ (comp1 w) (comp1 w') + symp ν (comp2 w) (comp2 w') := by
  rw [tanBlk, tanBlk, tanBlk, tanBlk]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [trace_sub, trace_fromBlocks, trace_fromBlocks, symp, symp, trace_sub, trace_sub]
  ring

/-- **Isotropy at the points of `unionSet`, for a given bijection `e`.** At a point `p` of
`unionSet μ ν lam`, `sympT μ ν lam v v' = 0` for all `v`, `v'` in the tangent space
`tanAt (unionIdeal μ ν lam) p`. The proof applies `trace_gauge` to `X = M_x`, `Y = M_y`,
`α = α̃_x(v)`, `β = α̃_y(v)`, `α' = α̃_x(v')`, `β' = α̃_y(v')` (`tanMat_lam_eq_gauge`,
`gauge_comm`), then `conj_mul_conj`, `trace_conj`, `trace_submatrix_equiv` and
`trace_tanBlk`. -/
theorem sympT_eq_zero_of_equiv (e : Cell lam ≃ Cell μ ⊕ Cell ν) {p v v' : TVar μ ν lam → ℂ}
    (hp : p ∈ unionSet μ ν lam) (hv : v ∈ tanAt (unionIdeal μ ν lam) p)
    (hv' : v' ∈ tanAt (unionIdeal μ ν lam) p) : sympT μ ν lam v v' = 0 := by
  set Xg : TVar μ ν lam → MvPolynomial (TVar μ ν lam) ℂ := X with hXg
  set P₀ := PT e p with hP₀
  set Q := P₀⁻¹ with hQ
  have hU : IsUnit P₀.det := isUnit_iff_ne_zero.mpr (det_PT_ne_zero e hp)
  have hPQ : P₀ * Q = 1 := Matrix.mul_nonsing_inv P₀ hU
  have hT := trace_gauge (mulMat lam (comp3 p) .x) (mulMat lam (comp3 p) .y)
    (Q * IdealMatch.dMat p v (PT e Xg)) (Q * IdealMatch.dMat p v' (PT e Xg))
    (Q * (tanBlk v .x).submatrix e e * P₀) (Q * (tanBlk v .y).submatrix e e * P₀)
    (Q * (tanBlk v' .x).submatrix e e * P₀) (Q * (tanBlk v' .y).submatrix e e * P₀)
    hp.2.2.1 (gauge_comm e hp hv) (gauge_comm e hp hv')
  rw [← tanMat_lam_eq_gauge e hp hv .x, ← tanMat_lam_eq_gauge e hp hv .y,
    ← tanMat_lam_eq_gauge e hp hv' .x, ← tanMat_lam_eq_gauge e hp hv' .y,
    conj_mul_conj hPQ, conj_mul_conj hPQ, ← Matrix.sub_mul, ← Matrix.mul_sub, trace_conj hPQ,
    submatrix_mul_equiv, submatrix_mul_equiv, ← submatrix_sub_apply, trace_submatrix_equiv,
    trace_tanBlk] at hT
  rw [sympT]
  show symp μ (comp1 v) (comp1 v') + symp ν (comp2 v) (comp2 v') -
    trace (tanMat lam .x (comp3 v) * tanMat lam .y (comp3 v') -
      tanMat lam .y (comp3 v) * tanMat lam .x (comp3 v')) = 0
  rw [hT, sub_self]

/-- **Isotropy at the points of `unionSet`.** If `|λ| = |μ| + |ν|`, then at every point `p` of
`unionSet μ ν lam` the form `sympT = ω_μ + ω_ν - ω_λ` vanishes on the tangent space
`tanAt (unionIdeal μ ν lam) p`. The bijection `e : Cell λ ≃ Cell μ ⊕ Cell ν` is
`Fintype.equivOfCardEq`, and the statement is `sympT_eq_zero_of_equiv`. -/
theorem sympT_eq_zero_of_mem_unionSet (hs : lam.size = μ.size + ν.size)
    {p v v' : TVar μ ν lam → ℂ} (hp : p ∈ unionSet μ ν lam)
    (hv : v ∈ tanAt (unionIdeal μ ν lam) p) (hv' : v' ∈ tanAt (unionIdeal μ ν lam) p) :
    sympT μ ν lam v v' = 0 := by
  have hcard : Fintype.card (Cell lam) = Fintype.card (Cell μ ⊕ Cell ν) := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
    exact hs
  exact sympT_eq_zero_of_equiv (Fintype.equivOfCardEq hcard) hp hv hv'

end Union

end

end SmoothLag

end UnionCorr
