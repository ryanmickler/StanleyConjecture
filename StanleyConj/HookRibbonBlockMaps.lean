import StanleyConj.HookRibbonBlock
import StanleyConj.HookRibbonGerm
import StanleyConj.GenTCCharts
import StanleyConj.WGAChartGen

/-!
# The rank reduction of `Y_{a,b}` as polynomial maps, and the tangent cone at a base point

Let `Y_{a+m₁, b+m₂}` have matrices of size `k = (a + m₁) + (b + m₂) + 1`, and let `eR`, `eC` be
bijections of `Fin k` with `Fin m₁ ⊕ (Fin m₂ ⊕ Fin p)`, `p = a + b + 1`, which put the rows and
the columns of `A` in three blocks (the rows of `B` are ordered by `eC` and its columns by `eR`).
A base point is a point `z` with `U = V = 0` whose matrices in blocks are

`A = diag(1, 0, 0)`, `B = diag(0, 1, 0)`.

This file proves that the tangent cone of `Y_{a+m₁, b+m₂} × ℂ^γ` at `(z, 0)` is, after a linear
substitution `psi` of the coordinates, the tangent cone of `Y_{a,b} × ℂ^γ × ℂ^d` at `0`, where
`d = k² - p²` is the number of free coordinates `FreeIdx` (`BasePt.tc_comap`). It is the rank
reduction of Codex, `bdd_hook_germ.md`, §4 (`52e4bc7`, 13 December 2026, unpublished and ours),
for tangent cones. The note states an isomorphism of the open subset `det A₀ ≠ 0`, `det B₀ ≠ 0`
of `Y` with a product and does not state the consequence for tangent cones.

The Lean proof does not use germs or localizations. It follows the proof of
`UnionCorr.KTT.BasePt.schurTC_comap` for the family `(2, 1^k)`:

* `fwd`: the two eliminations of §4 composed with the scaling of `Y_{a,b}` by
  `t = det A₁₁ det B₂₂`, so that all coordinates are polynomials (`IsY.fwd`); `fwd_mem`: it maps
  the part of the open part of `Y_{a+m₁, b+m₂}` with `t ≠ 0` into the open part of `Y_{a,b}`;
* `bwd`: the inverse construction with denominators cleared in the same way (`IsY.bwd`);
  `bwd_mem`;
* `phi`, `psi`: their linear parts at the base point and at `0`, which are substitutions of
  coordinates;
* `BasePt.tc_comap`: the comparison, by `UnionCorr.tcAt_eq_comap_of_charts`. The coordinates of
  the blocks `A₂₂`, `A₂₃`, `A₃₂`, `B₁₁`, `B₁₃`, `B₃₁` and the sums `B₁₂ + A₁₂`, `B₂₁ + A₂₁` lie in
  the tangent cone ideal at the base point, by the linear parts of the equations `AB = UV` and
  `BA = UV` (`BasePt.bad_AB`, `BasePt.bad_BA`).
-/

open Matrix MvPolynomial Geo

noncomputable section

namespace SymFun.HookRibbon

open UnionCorr StairTC

/-! ## Degrees of the entries of a matrix of polynomials -/

section Deg

variable {σ : Type*} {k l o : Type*}

/-- All entries of `M` lie in `degGe d`. -/
def InDeg (d : ℕ) (M : Matrix k l (MvPolynomial σ ℂ)) : Prop :=
  ∀ i j, M i j ∈ (degGe d : Ideal (MvPolynomial σ ℂ))

theorem InDeg.mono {d e : ℕ} {M : Matrix k l (MvPolynomial σ ℂ)} (h : InDeg e M)
    (hde : d ≤ e) : InDeg d M :=
  fun i j => degGe_mono hde (h i j)

theorem inDeg_zero (M : Matrix k l (MvPolynomial σ ℂ)) : InDeg 0 M :=
  fun _ _ _ _ => Nat.zero_le _

theorem inDeg_zero_matrix (d : ℕ) : InDeg d (0 : Matrix k l (MvPolynomial σ ℂ)) :=
  fun _ _ => zero_mem _

theorem InDeg.mul [Fintype l] {d e : ℕ} {M : Matrix k l (MvPolynomial σ ℂ)}
    {N : Matrix l o (MvPolynomial σ ℂ)} (hM : InDeg d M) (hN : InDeg e N) :
    InDeg (d + e) (M * N) := fun i j => by
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun c _ => mul_mem_degGe (hM i c) (hN c j)

theorem InDeg.add {d : ℕ} {M N : Matrix k l (MvPolynomial σ ℂ)} (hM : InDeg d M)
    (hN : InDeg d N) : InDeg d (M + N) :=
  fun i j => add_mem (hM i j) (hN i j)

theorem InDeg.sub {d : ℕ} {M N : Matrix k l (MvPolynomial σ ℂ)} (hM : InDeg d M)
    (hN : InDeg d N) : InDeg d (M - N) :=
  fun i j => sub_mem (hM i j) (hN i j)

theorem InDeg.neg {d : ℕ} {M : Matrix k l (MvPolynomial σ ℂ)} (hM : InDeg d M) :
    InDeg d (-M) :=
  fun i j => neg_mem (hM i j)

theorem InDeg.smul {d e : ℕ} {c : MvPolynomial σ ℂ} {M : Matrix k l (MvPolynomial σ ℂ)}
    (hc : c ∈ (degGe e : Ideal (MvPolynomial σ ℂ))) (hM : InDeg d M) :
    InDeg (e + d) (c • M) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_mem_degGe hc (hM i j)

theorem InDeg.fromBlocks {m n m' n' : Type*} {d : ℕ} {A : Matrix m m' (MvPolynomial σ ℂ)}
    {B : Matrix m n' (MvPolynomial σ ℂ)} {C' : Matrix n m' (MvPolynomial σ ℂ)}
    {D : Matrix n n' (MvPolynomial σ ℂ)} (hA : InDeg d A) (hB : InDeg d B) (hC : InDeg d C')
    (hD : InDeg d D) : InDeg d (Matrix.fromBlocks A B C' D) := by
  rintro (i | i) (j | j)
  exacts [hA i j, hB i j, hC i j, hD i j]

/-- If `u ≡ 1` modulo `degGe 1` and `x ≡ ℓ` modulo `degGe 2` with `ℓ` in `degGe 1`, then
`u x ≡ ℓ` modulo `degGe 2`. -/
theorem unit_mul_sub_mem {u x ℓ : MvPolynomial σ ℂ}
    (hu : u - 1 ∈ (degGe 1 : Ideal (MvPolynomial σ ℂ)))
    (hℓ : ℓ ∈ (degGe 1 : Ideal (MvPolynomial σ ℂ)))
    (hx : x - ℓ ∈ (degGe 2 : Ideal (MvPolynomial σ ℂ))) :
    u * x - ℓ ∈ (degGe 2 : Ideal (MvPolynomial σ ℂ)) := by
  have e : u * x - ℓ = u * (x - ℓ) + (u - 1) * ℓ := by ring
  rw [e]
  exact add_mem (Ideal.mul_mem_left _ _ hx) (mul_mem_degGe hu hℓ)

/-- A product of powers of two polynomials with constant coefficient `1` is `≡ 1` modulo
`degGe 1`. -/
theorem pow_mul_pow_sub_one {x y : MvPolynomial σ ℂ} (hx : constantCoeff x = 1)
    (hy : constantCoeff y = 1) (i j : ℕ) :
    x ^ i * y ^ j - 1 ∈ (degGe 1 : Ideal (MvPolynomial σ ℂ)) := by
  apply mem_degGe_one
  rw [map_sub, _root_.map_mul, map_pow, map_pow, hx, hy, one_pow, one_pow, mul_one, map_one,
    sub_self]

/-- The determinant of `1 + N` has constant coefficient `1` when the entries of `N` have
constant coefficient `0`. -/
theorem constantCoeff_det_one_add {m : Type*} [Fintype m] [DecidableEq m]
    (N : Matrix m m (MvPolynomial σ ℂ)) (hN : InDeg 1 N) : constantCoeff (1 + N).det = 1 := by
  have h0 : N.map (constantCoeff : MvPolynomial σ ℂ →+* ℂ) = 0 := by
    ext i j
    exact constantCoeff_of_mem_degGe_one (hN i j)
  rw [mm_det, mm_add, mm_one, h0, add_zero, det_one]

/-- `schurNum M ≡ M₂₂` modulo `degGe 2` when `det M₁₁ ≡ 1` modulo `degGe 1` and the entries of
`M₁₂`, `M₂₁`, `M₂₂` lie in `degGe 1`. -/
theorem schurNum_sub_inDeg {m n : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix (m ⊕ n) (m ⊕ n) (MvPolynomial σ ℂ))
    (h11 : M.toBlocks₁₁.det - 1 ∈ (degGe 1 : Ideal (MvPolynomial σ ℂ)))
    (h12 : InDeg 1 M.toBlocks₁₂) (h21 : InDeg 1 M.toBlocks₂₁) (h22 : InDeg 1 M.toBlocks₂₂) :
    InDeg 2 (schurNum M - M.toBlocks₂₂) := by
  have e : schurNum M - M.toBlocks₂₂ = (M.toBlocks₁₁.det - 1) • M.toBlocks₂₂ -
      M.toBlocks₂₁ * M.toBlocks₁₁.adjugate * M.toBlocks₁₂ := by
    rw [schurNum, sub_smul, one_smul]
    abel
  rw [e]
  exact (InDeg.smul h11 h22).sub ((h21.mul (inDeg_zero _)).mul h12)

end Deg

/-! ## Coordinates -/

/-- The index type of the three blocks. -/
abbrev Blk (m₁ m₂ p : ℕ) := Fin m₁ ⊕ (Fin m₂ ⊕ Fin p)

/-- The index type of the free coordinates: the entries of `A₁₁ - 1`, `(A₁₂, A₁₃)`,
`(A₂₁; A₃₁)`, `B₂₂ - 1`, `B₂₃` and `B₃₂`. -/
abbrev FreeIdx (m₁ m₂ p : ℕ) :=
  ((Fin m₁ × Fin m₁) ⊕ (Fin m₁ × (Fin m₂ ⊕ Fin p)) ⊕ ((Fin m₂ ⊕ Fin p) × Fin m₁)) ⊕
    ((Fin m₂ × Fin m₂) ⊕ (Fin m₂ × Fin p) ⊕ (Fin p × Fin m₂))

/-- The coordinates of `Y_{a+m₁, b+m₂} × ℂ^γ`. -/
abbrev SrcV (a b m₁ m₂ : ℕ) (γ : Type*) := YCoord (a + m₁ + (b + m₂) + 1) ⊕ γ

/-- The coordinates of `Y_{a,b} × ℂ^γ × ℂ^d`. -/
abbrev TgtV (a b m₁ m₂ : ℕ) (γ : Type*) :=
  YCoord (a + b + 1) ⊕ (γ ⊕ FreeIdx m₁ m₂ (a + b + 1))

/-- The cylinder `S × ℂ^β` over a set `S`. -/
abbrev cyl {α β : Type*} (S : Set (α → ℂ)) : Set (α ⊕ β → ℂ) :=
  {z | (fun v => z (Sum.inl v)) ∈ S}

/-- The open part of `Y_{a,b}` in terms of `IsY`. -/
theorem mem_Yopen_iff {a b : ℕ} (z : YCoord (a + b + 1) → ℂ) :
    z ∈ Yopen a b ↔ IsY b (ymatA z) (ymatB z) (z .U) (z .V) := by
  simp only [Yopen, IsY, Set.mem_ofPred_eq, Fintype.card_fin]

variable {a b m₁ m₂ : ℕ} (γ : Type*)
  (eR eC : Fin (a + m₁ + (b + m₂) + 1) ≃ Blk m₁ m₂ (a + b + 1))

/-! ## Points in blocks -/

/-- The matrix `A` of a point in blocks: rows by `eR`, columns by `eC`. -/
def blkA (z : YCoord (a + m₁ + (b + m₂) + 1) → ℂ) :
    Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1)) ℂ :=
  (ymatA z).submatrix eR.symm eC.symm

/-- The matrix `B` of a point in blocks: rows by `eC`, columns by `eR`. -/
def blkB (z : YCoord (a + m₁ + (b + m₂) + 1) → ℂ) :
    Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1)) ℂ :=
  (ymatB z).submatrix eC.symm eR.symm

/-- The sign of the permutation `eC⁻¹ eR`. -/
def eps : ℂ := ((Equiv.Perm.sign (eR.trans eC.symm) : ℤ) : ℂ)

theorem eps_mul_self : eps eR eC * eps eR eC = 1 := by
  have h1 : ((Equiv.Perm.sign (eR.trans eC.symm) : ℤˣ) : ℤ) *
      (Equiv.Perm.sign (eR.trans eC.symm) : ℤˣ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  rw [eps]
  exact_mod_cast h1

/-- The sign in the coordinates `U`, `V`: `eps` times `(-1)^{m₁ + m₂}`. -/
def sgn : ℂ := eps eR eC * (-1) ^ (m₁ + m₂)

theorem sgn_mul_self : sgn eR eC * sgn eR eC = 1 := by
  have h1 := eps_mul_self eR eC
  have h2 := neg_one_pow_mul_self (m₁ + m₂)
  rw [sgn]
  linear_combination (-1 : ℂ) ^ (m₁ + m₂) * (-1) ^ (m₁ + m₂) * h1 + h2

/-- The open part of `Y_{a+m₁, b+m₂}` in terms of the matrices in blocks. -/
theorem mem_Yopen_iff_blk (z : YCoord (a + m₁ + (b + m₂) + 1) → ℂ) :
    z ∈ Yopen (a + m₁) (b + m₂) ↔
      IsY (b + m₂) (blkA eR eC z) (blkB eR eC z) (eps eR eC * z .U) (eps eR eC * z .V) := by
  have h := isY_submatrix_iff (b := b + m₂) (A := blkA eR eC z) (B := blkB eR eC z)
    (U := eps eR eC * z .U) (V := eps eR eC * z .V) eR eC
  have hA : (blkA eR eC z).submatrix eR eC = ymatA z := by
    ext i j
    simp [blkA]
  have hB : (blkB eR eC z).submatrix eC eR = ymatB z := by
    ext i j
    simp [blkB]
  have hU : eps eR eC * (eps eR eC * z .U) = z .U := by
    rw [← mul_assoc, eps_mul_self, one_mul]
  have hV : eps eR eC * (eps eR eC * z .V) = z .V := by
    rw [← mul_assoc, eps_mul_self, one_mul]
  rw [hA, hB] at h
  change IsY _ _ _ (eps eR eC * (eps eR eC * z .U)) (eps eR eC * (eps eR eC * z .V)) ↔ _ at h
  rw [hU, hV] at h
  rw [mem_Yopen_iff]
  exact h

/-! ## The matrices of coordinates of `Y_{a+m₁, b+m₂}`, in blocks -/

/-- The matrix `A` of coordinates in blocks. -/
def srcA : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
    (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ) :=
  fun x y => X (Sum.inl (.A (eR.symm x) (eC.symm y)))

/-- The matrix `B` of coordinates in blocks. -/
def srcB : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
    (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ) :=
  fun x y => X (Sum.inl (.B (eC.symm x) (eR.symm y)))

local notation "MA" => srcA γ eR eC
local notation "MB" => srcB γ eR eC

/-- `δ_α = det A₁₁`. -/
def srcDα : MvPolynomial (SrcV a b m₁ m₂ γ) ℂ := (MA).toBlocks₁₁.det

/-- `δ_β = det B₂₂`, the determinant of the first block of the second diagonal block of `B`. -/
def srcDβ : MvPolynomial (SrcV a b m₁ m₂ γ) ℂ := (MB).toBlocks₂₂.toBlocks₁₁.det

local notation "δα" => srcDα γ eR eC
local notation "δβ" => srcDβ γ eR eC

theorem srcA_map_eval (z : SrcV a b m₁ m₂ γ → ℂ) :
    (MA).map (eval z) = blkA eR eC (fun c => z (Sum.inl c)) := by
  ext x y
  simp [srcA, blkA, ymatA]

theorem srcB_map_eval (z : SrcV a b m₁ m₂ γ → ℂ) :
    (MB).map (eval z) = blkB eR eC (fun c => z (Sum.inl c)) := by
  ext x y
  simp [srcB, blkB, ymatB]

theorem eval_srcDα (z : SrcV a b m₁ m₂ γ → ℂ) :
    eval z δα = (blkA eR eC (fun c => z (Sum.inl c))).toBlocks₁₁.det := by
  rw [srcDα, mm_det, ← toBlocks₁₁_map, srcA_map_eval]

theorem eval_srcDβ (z : SrcV a b m₁ m₂ γ → ℂ) :
    eval z δβ = (blkB eR eC (fun c => z (Sum.inl c))).toBlocks₂₂.toBlocks₁₁.det := by
  rw [srcDβ, mm_det, ← toBlocks₁₁_map, ← toBlocks₂₂_map, srcB_map_eval]

/-! ## The map `Y_{a+m₁, b+m₂} × ℂ^γ → Y_{a,b} × ℂ^γ × ℂ^d` -/

/-- The free coordinates on `Y_{a+m₁, b+m₂}`: the entries of `A₁₁ - 1`, `(A₁₂, A₁₃)`,
`(A₂₁; A₃₁)`, `B₂₂ - 1`, `B₂₃`, `B₃₂`. -/
def fwdF : FreeIdx m₁ m₂ (a + b + 1) → MvPolynomial (SrcV a b m₁ m₂ γ) ℂ
  | .inl (.inl (i, j)) => MA (.inl i) (.inl j) - C ((1 : Matrix (Fin m₁) (Fin m₁) ℂ) i j)
  | .inl (.inr (.inl (i, y))) => MA (.inl i) (.inr y)
  | .inl (.inr (.inr (x, j))) => MA (.inr x) (.inl j)
  | .inr (.inl (i, j)) =>
    MB (.inr (.inl i)) (.inr (.inl j)) - C ((1 : Matrix (Fin m₂) (Fin m₂) ℂ) i j)
  | .inr (.inr (.inl (i, n))) => MB (.inr (.inl i)) (.inr (.inr n))
  | .inr (.inr (.inr (n, j))) => MB (.inr (.inr n)) (.inr (.inl j))

/-- The two eliminations with denominators cleared (`IsY.fwd`), the coordinates of `ℂ^γ`, and
the free coordinates. -/
def fwd : TgtV a b m₁ m₂ γ → MvPolynomial (SrcV a b m₁ m₂ γ) ℂ
  | .inl (.A i j) => (δα ^ (2 * b) * δβ ^ (2 * b + 1)) * (schurNum MA).toBlocks₂₂ i j
  | .inl (.B j i) => (δα ^ (2 * a + 1) * δβ ^ (2 * a)) * schurNum (MB).toBlocks₂₂ j i
  | .inl .U => (δα ^ (a + b) * δβ ^ (a + b + 2)) * (C (sgn eR eC) * X (.inl .U))
  | .inl .V => (δα ^ (a + b + 2) * δβ ^ (a + b)) * (C (sgn eR eC) * X (.inl .V))
  | .inr (.inl g) => X (.inr g)
  | .inr (.inr f) => fwdF γ eR eC f

theorem fwd_A (i j : Fin (a + b + 1)) : fwd γ eR eC (.inl (.A i j)) =
    (δα ^ (2 * b) * δβ ^ (2 * b + 1)) * (schurNum MA).toBlocks₂₂ i j := rfl

theorem fwd_B (j i : Fin (a + b + 1)) : fwd γ eR eC (.inl (.B j i)) =
    (δα ^ (2 * a + 1) * δβ ^ (2 * a)) * schurNum (MB).toBlocks₂₂ j i := rfl

theorem fwd_U : fwd γ eR eC (.inl .U) =
    (δα ^ (a + b) * δβ ^ (a + b + 2)) * (C (sgn eR eC) * X (.inl .U)) := rfl

theorem fwd_V : fwd γ eR eC (.inl .V) =
    (δα ^ (a + b + 2) * δβ ^ (a + b)) * (C (sgn eR eC) * X (.inl .V)) := rfl

theorem fwd_passive (g : γ) : fwd γ eR eC (.inr (.inl g)) = X (.inr g) := rfl

theorem fwd_free (f : FreeIdx m₁ m₂ (a + b + 1)) :
    fwd γ eR eC (.inr (.inr f)) = fwdF γ eR eC f := rfl

/-- `fwd` maps the part of the open part of `Y_{a+m₁, b+m₂} × ℂ^γ` where `δ_α δ_β ≠ 0` into the
open part of `Y_{a,b}` times the affine space. -/
theorem fwd_mem (z : SrcV a b m₁ m₂ γ → ℂ) (hz : z ∈ cyl (Yopen (a + m₁) (b + m₂)))
    (hδ : eval z (δα * δβ) ≠ 0) :
    (fun v => eval z (fwd γ eR eC v)) ∈ cyl (Yopen a b) := by
  have hz' : (fun c => z (Sum.inl c)) ∈ Yopen (a + m₁) (b + m₂) := hz
  have h := (mem_Yopen_iff_blk eR eC _).1 hz'
  rw [_root_.map_mul, eval_srcDα, eval_srcDβ] at hδ
  have hα := left_ne_zero_of_mul hδ
  have hβ := right_ne_zero_of_mul hδ
  have h' : IsY (b + Fintype.card (Fin m₂)) (blkA eR eC (fun c => z (Sum.inl c)))
      (blkB eR eC (fun c => z (Sum.inl c))) (eps eR eC * z (Sum.inl .U))
      (eps eR eC * z (Sum.inl .V)) := by
    rw [Fintype.card_fin]
    exact h
  have h2 := h'.fwd (a := a) (Fintype.card_fin _) hα hβ
  rw [Fintype.card_fin, Fintype.card_fin] at h2
  show (fun c => eval z (fwd γ eR eC (Sum.inl c))) ∈ Yopen a b
  rw [mem_Yopen_iff]
  have eA : ymatA (fun c => eval z (fwd γ eR eC (Sum.inl c))) =
      ((blkA eR eC (fun c => z (Sum.inl c))).toBlocks₁₁.det ^ (2 * b) *
        (blkB eR eC (fun c => z (Sum.inl c))).toBlocks₂₂.toBlocks₁₁.det ^ (2 * b + 1)) •
          (schurNum (blkA eR eC (fun c => z (Sum.inl c)))).toBlocks₂₂ := by
    ext i j
    have h3 := congrFun (congrFun (schurNum_map (eval z) MA) (Sum.inr i)) (Sum.inr j)
    rw [srcA_map_eval] at h3
    show eval z (fwd γ eR eC (Sum.inl (.A i j))) = _
    rw [fwd_A, _root_.map_mul, _root_.map_mul, map_pow, map_pow, eval_srcDα, eval_srcDβ]
    exact congrArg _ h3
  have eB : ymatB (fun c => eval z (fwd γ eR eC (Sum.inl c))) =
      ((blkA eR eC (fun c => z (Sum.inl c))).toBlocks₁₁.det ^ (2 * a + 1) *
        (blkB eR eC (fun c => z (Sum.inl c))).toBlocks₂₂.toBlocks₁₁.det ^ (2 * a)) •
          schurNum (blkB eR eC (fun c => z (Sum.inl c))).toBlocks₂₂ := by
    ext j i
    have h3 := congrFun (congrFun (schurNum_map (eval z) (MB).toBlocks₂₂) j) i
    rw [← toBlocks₂₂_map, srcB_map_eval] at h3
    show eval z (fwd γ eR eC (Sum.inl (.B j i))) = _
    rw [fwd_B, _root_.map_mul, _root_.map_mul, map_pow, map_pow, eval_srcDα, eval_srcDβ]
    exact congrArg _ h3
  have eU : eval z (fwd γ eR eC (Sum.inl .U)) =
      (-1) ^ (m₁ + m₂) * (blkA eR eC (fun c => z (Sum.inl c))).toBlocks₁₁.det ^ (a + b) *
        (blkB eR eC (fun c => z (Sum.inl c))).toBlocks₂₂.toBlocks₁₁.det ^ (a + b + 2) *
          (eps eR eC * z (Sum.inl .U)) := by
    rw [fwd_U, _root_.map_mul, _root_.map_mul, map_pow, map_pow, eval_srcDα, eval_srcDβ,
      _root_.map_mul, eval_C, eval_X, sgn]
    ring
  have eV : eval z (fwd γ eR eC (Sum.inl .V)) =
      (-1) ^ (m₁ + m₂) * (blkA eR eC (fun c => z (Sum.inl c))).toBlocks₁₁.det ^ (a + b + 2) *
        (blkB eR eC (fun c => z (Sum.inl c))).toBlocks₂₂.toBlocks₁₁.det ^ (a + b) *
          (eps eR eC * z (Sum.inl .V)) := by
    rw [fwd_V, _root_.map_mul, _root_.map_mul, map_pow, map_pow, eval_srcDα, eval_srcDβ,
      _root_.map_mul, eval_C, eval_X, sgn]
    ring
  rw [eA, eB, eU, eV]
  exact h2

/-! ## The coordinates of `Y_{a,b} × ℂ^γ × ℂ^d` -/

section TargetCoords

variable (a b m₁ m₂)

/-- The matrix `A` of coordinates of `Y_{a,b}`. -/
def tgtA : Matrix (Fin (a + b + 1)) (Fin (a + b + 1)) (MvPolynomial (TgtV a b m₁ m₂ γ) ℂ) :=
  fun i j => X (.inl (.A i j))

/-- The matrix `B` of coordinates of `Y_{a,b}`. -/
def tgtB : Matrix (Fin (a + b + 1)) (Fin (a + b + 1)) (MvPolynomial (TgtV a b m₁ m₂ γ) ℂ) :=
  fun j i => X (.inl (.B j i))

/-- The free coordinates in the place of `A₁₁ - 1`. -/
def tgtWα : Matrix (Fin m₁) (Fin m₁) (MvPolynomial (TgtV a b m₁ m₂ γ) ℂ) :=
  fun i j => X (.inr (.inr (.inl (.inl (i, j)))))

/-- The free coordinates in the place of `(A₁₂, A₁₃)`. -/
def tgtP₁ : Matrix (Fin m₁) (Fin m₂ ⊕ Fin (a + b + 1)) (MvPolynomial (TgtV a b m₁ m₂ γ) ℂ) :=
  fun i y => X (.inr (.inr (.inl (.inr (.inl (i, y))))))

/-- The free coordinates in the place of `(A₂₁; A₃₁)`. -/
def tgtQ₁ : Matrix (Fin m₂ ⊕ Fin (a + b + 1)) (Fin m₁) (MvPolynomial (TgtV a b m₁ m₂ γ) ℂ) :=
  fun x j => X (.inr (.inr (.inl (.inr (.inr (x, j))))))

/-- The free coordinates in the place of `B₂₂ - 1`. -/
def tgtWβ : Matrix (Fin m₂) (Fin m₂) (MvPolynomial (TgtV a b m₁ m₂ γ) ℂ) :=
  fun i j => X (.inr (.inr (.inr (.inl (i, j)))))

/-- The free coordinates in the place of `B₂₃`. -/
def tgtP₂ : Matrix (Fin m₂) (Fin (a + b + 1)) (MvPolynomial (TgtV a b m₁ m₂ γ) ℂ) :=
  fun i n => X (.inr (.inr (.inr (.inr (.inl (i, n))))))

/-- The free coordinates in the place of `B₃₂`. -/
def tgtQ₂ : Matrix (Fin (a + b + 1)) (Fin m₂) (MvPolynomial (TgtV a b m₁ m₂ γ) ℂ) :=
  fun n j => X (.inr (.inr (.inr (.inr (.inr (n, j))))))

/-- `α = 1 + W_α`, the block `A₁₁` of `bwd`. -/
def tgtα : Matrix (Fin m₁) (Fin m₁) (MvPolynomial (TgtV a b m₁ m₂ γ) ℂ) :=
  1 + tgtWα a b m₁ m₂ γ

/-- `β = 1 + W_β`, the block `B₂₂` of `bwd`. -/
def tgtβ : Matrix (Fin m₂) (Fin m₂) (MvPolynomial (TgtV a b m₁ m₂ γ) ℂ) :=
  1 + tgtWβ a b m₁ m₂ γ

/-- `det α`. -/
def tgtDα : MvPolynomial (TgtV a b m₁ m₂ γ) ℂ := (tgtα a b m₁ m₂ γ).det

/-- `det β`. -/
def tgtDβ : MvPolynomial (TgtV a b m₁ m₂ γ) ℂ := (tgtβ a b m₁ m₂ γ).det

/-- The product `U V` of coordinates of `Y_{a,b}`. -/
def tgtUV : MvPolynomial (TgtV a b m₁ m₂ γ) ℂ := X (.inl .U) * X (.inl .V)

/-- The matrix `A` of `bwd` in blocks (`IsY.bwd`). -/
def bwdA : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
    (MvPolynomial (TgtV a b m₁ m₂ γ) ℂ) :=
  unA (tgtα a b m₁ m₂ γ) (tgtP₁ a b m₁ m₂ γ) (tgtQ₁ a b m₁ m₂ γ)
    (unB (tgtDα a b m₁ m₂ γ ^ (2 * (a + b + 1)) * tgtDβ a b m₁ m₂ γ ^ (2 * (a + b) + 1) *
        tgtUV a b m₁ m₂ γ)
      (tgtβ a b m₁ m₂ γ) (tgtP₂ a b m₁ m₂ γ) (tgtQ₂ a b m₁ m₂ γ)
      ((tgtDα a b m₁ m₂ γ * tgtDβ a b m₁ m₂ γ) ^ (2 * b + 1) • tgtA a b m₁ m₂ γ))

/-- The matrix `B` of `bwd` in blocks (`IsY.bwd`). -/
def bwdB : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
    (MvPolynomial (TgtV a b m₁ m₂ γ) ℂ) :=
  unB (tgtDα a b m₁ m₂ γ ^ (2 * (a + b) + 1) * tgtDβ a b m₁ m₂ γ ^ (2 * (a + b + 1)) *
      tgtUV a b m₁ m₂ γ)
    (tgtα a b m₁ m₂ γ) (tgtP₁ a b m₁ m₂ γ) (tgtQ₁ a b m₁ m₂ γ)
    (unA (tgtβ a b m₁ m₂ γ) (tgtP₂ a b m₁ m₂ γ) (tgtQ₂ a b m₁ m₂ γ)
      ((tgtDα a b m₁ m₂ γ * tgtDβ a b m₁ m₂ γ) ^ (2 * a + 1) • tgtB a b m₁ m₂ γ))

/-- The linear part of `bwdA` at `0`: `(W_α, P₁; Q₁, diag(0, A))`. -/
def psiA : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
    (MvPolynomial (TgtV a b m₁ m₂ γ) ℂ) :=
  fromBlocks (tgtWα a b m₁ m₂ γ) (tgtP₁ a b m₁ m₂ γ) (tgtQ₁ a b m₁ m₂ γ)
    (fromBlocks 0 0 0 (tgtA a b m₁ m₂ γ))

/-- The linear part of `bwdB` at `0`: `(0, -P₁E; -EQ₁, (W_β, P₂; Q₂, B))` with `E = diag(1, 0)`. -/
def psiB : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
    (MvPolynomial (TgtV a b m₁ m₂ γ) ℂ) :=
  fromBlocks 0 (-(tgtP₁ a b m₁ m₂ γ * fromBlocks 1 0 0 0))
    (-(fromBlocks 1 0 0 0 * tgtQ₁ a b m₁ m₂ γ))
    (fromBlocks (tgtWβ a b m₁ m₂ γ) (tgtP₂ a b m₁ m₂ γ) (tgtQ₂ a b m₁ m₂ γ) (tgtB a b m₁ m₂ γ))

end TargetCoords

/-! ## The map `Y_{a,b} × ℂ^γ × ℂ^d → Y_{a+m₁, b+m₂} × ℂ^γ` -/

/-- The inverse construction with denominators cleared (`IsY.bwd`), and the coordinates of
`ℂ^γ`. -/
def bwd : SrcV a b m₁ m₂ γ → MvPolynomial (TgtV a b m₁ m₂ γ) ℂ
  | .inl (.A i j) => bwdA a b m₁ m₂ γ (eR i) (eC j)
  | .inl (.B j i) => bwdB a b m₁ m₂ γ (eC j) (eR i)
  | .inl .U => (tgtDα a b m₁ m₂ γ ^ (a + b + 2) * tgtDβ a b m₁ m₂ γ ^ (a + b)) *
      (C (sgn eR eC) * X (.inl .U))
  | .inl .V => (tgtDα a b m₁ m₂ γ ^ (a + b) * tgtDβ a b m₁ m₂ γ ^ (a + b + 2)) *
      (C (sgn eR eC) * X (.inl .V))
  | .inr g => X (.inr (.inl g))

theorem bwd_A (i j : Fin (a + m₁ + (b + m₂) + 1)) :
    bwd γ eR eC (.inl (.A i j)) = bwdA a b m₁ m₂ γ (eR i) (eC j) := rfl

theorem bwd_B (j i : Fin (a + m₁ + (b + m₂) + 1)) :
    bwd γ eR eC (.inl (.B j i)) = bwdB a b m₁ m₂ γ (eC j) (eR i) := rfl

theorem bwd_U : bwd γ eR eC (.inl .U) =
    (tgtDα a b m₁ m₂ γ ^ (a + b + 2) * tgtDβ a b m₁ m₂ γ ^ (a + b)) *
      (C (sgn eR eC) * X (.inl .U)) := rfl

theorem bwd_V : bwd γ eR eC (.inl .V) =
    (tgtDα a b m₁ m₂ γ ^ (a + b) * tgtDβ a b m₁ m₂ γ ^ (a + b + 2)) *
      (C (sgn eR eC) * X (.inl .V)) := rfl

theorem bwd_passive (g : γ) : bwd γ eR eC (.inr g) = X (.inr (.inl g)) := rfl

theorem eps_sgn_mul (x : ℂ) : eps eR eC * (sgn eR eC * x) = (-1) ^ (m₁ + m₂) * x := by
  rw [sgn]
  linear_combination ((-1) ^ (m₁ + m₂) * x) * eps_mul_self eR eC

theorem tgtA_map_eval (w : TgtV a b m₁ m₂ γ → ℂ) :
    (tgtA a b m₁ m₂ γ).map (eval w) = ymatA (fun c => w (Sum.inl c)) := by
  ext i j
  simp [tgtA, ymatA]

theorem tgtB_map_eval (w : TgtV a b m₁ m₂ γ → ℂ) :
    (tgtB a b m₁ m₂ γ).map (eval w) = ymatB (fun c => w (Sum.inl c)) := by
  ext i j
  simp [tgtB, ymatB]

/-- `bwd` maps the part of the open part of `Y_{a,b} × ℂ^γ × ℂ^d` where `det α det β ≠ 0` into
the open part of `Y_{a+m₁, b+m₂}` times `ℂ^γ`. -/
theorem bwd_mem (w : TgtV a b m₁ m₂ γ → ℂ) (hw : w ∈ cyl (Yopen a b))
    (hδ : eval w (tgtDα a b m₁ m₂ γ * tgtDβ a b m₁ m₂ γ) ≠ 0) :
    (fun v => eval w (bwd γ eR eC v)) ∈ cyl (Yopen (a + m₁) (b + m₂)) := by
  have hw' : (fun c => w (Sum.inl c)) ∈ Yopen a b := hw
  have h := (mem_Yopen_iff _).1 hw'
  rw [_root_.map_mul, tgtDα, tgtDβ, mm_det, mm_det] at hδ
  have hα := left_ne_zero_of_mul hδ
  have hβ := right_ne_zero_of_mul hδ
  have h2 := h.bwd (a := a) (Fintype.card_fin _) _ _ ((tgtP₁ a b m₁ m₂ γ).map (eval w))
    ((tgtQ₁ a b m₁ m₂ γ).map (eval w)) ((tgtP₂ a b m₁ m₂ γ).map (eval w))
    ((tgtQ₂ a b m₁ m₂ γ).map (eval w)) hα hβ
  rw [Fintype.card_fin, Fintype.card_fin] at h2
  show (fun c => eval w (bwd γ eR eC (Sum.inl c))) ∈ Yopen (a + m₁) (b + m₂)
  rw [mem_Yopen_iff_blk eR eC]
  have eA : blkA eR eC (fun c => eval w (bwd γ eR eC (Sum.inl c))) =
      (bwdA a b m₁ m₂ γ).map (eval w) := by
    ext x y
    simp [blkA, ymatA, bwd_A]
  have eB : blkB eR eC (fun c => eval w (bwd γ eR eC (Sum.inl c))) =
      (bwdB a b m₁ m₂ γ).map (eval w) := by
    ext x y
    simp [blkB, ymatB, bwd_B]
  have eU : eps eR eC * eval w (bwd γ eR eC (Sum.inl .U)) =
      (-1) ^ (m₁ + m₂) * ((tgtα a b m₁ m₂ γ).map (eval w)).det ^ (a + b + 2) *
        ((tgtβ a b m₁ m₂ γ).map (eval w)).det ^ (a + b) * w (Sum.inl .U) := by
    rw [bwd_U, _root_.map_mul, _root_.map_mul, map_pow, map_pow, tgtDα, tgtDβ, mm_det, mm_det,
      _root_.map_mul, eval_C, eval_X, mul_left_comm, eps_sgn_mul]
    ring
  have eV : eps eR eC * eval w (bwd γ eR eC (Sum.inl .V)) =
      (-1) ^ (m₁ + m₂) * ((tgtα a b m₁ m₂ γ).map (eval w)).det ^ (a + b) *
        ((tgtβ a b m₁ m₂ γ).map (eval w)).det ^ (a + b + 2) * w (Sum.inl .V) := by
    rw [bwd_V, _root_.map_mul, _root_.map_mul, map_pow, map_pow, tgtDα, tgtDβ, mm_det, mm_det,
      _root_.map_mul, eval_C, eval_X, mul_left_comm, eps_sgn_mul]
    ring
  have eA' : (bwdA a b m₁ m₂ γ).map (eval w) =
      unA ((tgtα a b m₁ m₂ γ).map (eval w)) ((tgtP₁ a b m₁ m₂ γ).map (eval w))
        ((tgtQ₁ a b m₁ m₂ γ).map (eval w))
        (unB (((tgtα a b m₁ m₂ γ).map (eval w)).det ^ (2 * (a + b + 1)) *
            ((tgtβ a b m₁ m₂ γ).map (eval w)).det ^ (2 * (a + b) + 1) *
            (w (Sum.inl .U) * w (Sum.inl .V)))
          ((tgtβ a b m₁ m₂ γ).map (eval w)) ((tgtP₂ a b m₁ m₂ γ).map (eval w))
          ((tgtQ₂ a b m₁ m₂ γ).map (eval w))
          ((((tgtα a b m₁ m₂ γ).map (eval w)).det * ((tgtβ a b m₁ m₂ γ).map (eval w)).det) ^
            (2 * b + 1) • ymatA (fun c => w (Sum.inl c)))) := by
    rw [bwdA, unA_map, unB_map, mm_smul, tgtA_map_eval]
    simp only [_root_.map_mul, map_pow, tgtDα, tgtDβ, mm_det, tgtUV, eval_X]
  have eB' : (bwdB a b m₁ m₂ γ).map (eval w) =
      unB (((tgtα a b m₁ m₂ γ).map (eval w)).det ^ (2 * (a + b) + 1) *
          ((tgtβ a b m₁ m₂ γ).map (eval w)).det ^ (2 * (a + b + 1)) *
          (w (Sum.inl .U) * w (Sum.inl .V)))
        ((tgtα a b m₁ m₂ γ).map (eval w)) ((tgtP₁ a b m₁ m₂ γ).map (eval w))
        ((tgtQ₁ a b m₁ m₂ γ).map (eval w))
        (unA ((tgtβ a b m₁ m₂ γ).map (eval w)) ((tgtP₂ a b m₁ m₂ γ).map (eval w))
          ((tgtQ₂ a b m₁ m₂ γ).map (eval w))
          ((((tgtα a b m₁ m₂ γ).map (eval w)).det * ((tgtβ a b m₁ m₂ γ).map (eval w)).det) ^
            (2 * a + 1) • ymatB (fun c => w (Sum.inl c)))) := by
    rw [bwdB, unB_map, unA_map, mm_smul, tgtB_map_eval]
    simp only [_root_.map_mul, map_pow, tgtDα, tgtDβ, mm_det, tgtUV, eval_X]
  rw [eA, eB, eU, eV, eA', eB']
  exact h2

/-! ## The linear parts -/

/-- The linear part of `fwd` at a base point, on the free coordinates. -/
def phiF : FreeIdx m₁ m₂ (a + b + 1) → MvPolynomial (SrcV a b m₁ m₂ γ) ℂ
  | .inl (.inl (i, j)) => MA (.inl i) (.inl j)
  | .inl (.inr (.inl (i, y))) => MA (.inl i) (.inr y)
  | .inl (.inr (.inr (x, j))) => MA (.inr x) (.inl j)
  | .inr (.inl (i, j)) => MB (.inr (.inl i)) (.inr (.inl j))
  | .inr (.inr (.inl (i, n))) => MB (.inr (.inl i)) (.inr (.inr n))
  | .inr (.inr (.inr (n, j))) => MB (.inr (.inr n)) (.inr (.inl j))

/-- The linear part of `fwd` at a base point, on the coordinates. -/
def phiV : TgtV a b m₁ m₂ γ → MvPolynomial (SrcV a b m₁ m₂ γ) ℂ
  | .inl (.A i j) => MA (.inr (.inr i)) (.inr (.inr j))
  | .inl (.B j i) => MB (.inr (.inr j)) (.inr (.inr i))
  | .inl .U => C (sgn eR eC) * X (.inl .U)
  | .inl .V => C (sgn eR eC) * X (.inl .V)
  | .inr (.inl g) => X (.inr g)
  | .inr (.inr f) => phiF γ eR eC f

/-- The linear part of `fwd` at a base point. -/
def phi : MvPolynomial (TgtV a b m₁ m₂ γ) ℂ →ₐ[ℂ] MvPolynomial (SrcV a b m₁ m₂ γ) ℂ :=
  aeval (phiV γ eR eC)

/-- The linear part of `bwd` at `0`, on the coordinates. -/
def psiV : SrcV a b m₁ m₂ γ → MvPolynomial (TgtV a b m₁ m₂ γ) ℂ
  | .inl (.A i j) => psiA a b m₁ m₂ γ (eR i) (eC j)
  | .inl (.B j i) => psiB a b m₁ m₂ γ (eC j) (eR i)
  | .inl .U => C (sgn eR eC) * X (.inl .U)
  | .inl .V => C (sgn eR eC) * X (.inl .V)
  | .inr g => X (.inr (.inl g))

/-- The linear part of `bwd` at `0`. -/
def psi : MvPolynomial (SrcV a b m₁ m₂ γ) ℂ →ₐ[ℂ] MvPolynomial (TgtV a b m₁ m₂ γ) ℂ :=
  aeval (psiV γ eR eC)

theorem phi_X (v : TgtV a b m₁ m₂ γ) : phi γ eR eC (X v) = phiV γ eR eC v := by
  rw [phi, aeval_X]

theorem psi_X (v : SrcV a b m₁ m₂ γ) : psi γ eR eC (X v) = psiV γ eR eC v := by
  rw [psi, aeval_X]

theorem phiV_A (i j : Fin (a + b + 1)) :
    phiV γ eR eC (.inl (.A i j)) = MA (.inr (.inr i)) (.inr (.inr j)) := rfl

theorem phiV_B (j i : Fin (a + b + 1)) :
    phiV γ eR eC (.inl (.B j i)) = MB (.inr (.inr j)) (.inr (.inr i)) := rfl

theorem phiV_U : phiV γ eR eC (.inl .U) = C (sgn eR eC) * X (.inl .U) := rfl

theorem phiV_V : phiV γ eR eC (.inl .V) = C (sgn eR eC) * X (.inl .V) := rfl

theorem phiV_passive (g : γ) : phiV γ eR eC (.inr (.inl g)) = X (.inr g) := rfl

theorem phiV_free (f : FreeIdx m₁ m₂ (a + b + 1)) :
    phiV γ eR eC (.inr (.inr f)) = phiF γ eR eC f := rfl

theorem psiV_A (i j : Fin (a + m₁ + (b + m₂) + 1)) :
    psiV γ eR eC (.inl (.A i j)) = psiA a b m₁ m₂ γ (eR i) (eC j) := rfl

theorem psiV_B (j i : Fin (a + m₁ + (b + m₂) + 1)) :
    psiV γ eR eC (.inl (.B j i)) = psiB a b m₁ m₂ γ (eC j) (eR i) := rfl

theorem psiV_U : psiV γ eR eC (.inl .U) = C (sgn eR eC) * X (.inl .U) := rfl

theorem psiV_V : psiV γ eR eC (.inl .V) = C (sgn eR eC) * X (.inl .V) := rfl

theorem psiV_passive (g : γ) : psiV γ eR eC (.inr g) = X (.inr (.inl g)) := rfl

theorem psi_srcA (x y : Blk m₁ m₂ (a + b + 1)) :
    psi γ eR eC (MA x y) = psiA a b m₁ m₂ γ x y := by
  rw [srcA, psi_X, psiV_A, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem psi_srcB (x y : Blk m₁ m₂ (a + b + 1)) :
    psi γ eR eC (MB x y) = psiB a b m₁ m₂ γ x y := by
  rw [srcB, psi_X, psiV_B, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-! ### Products with `diag(1, 0)` -/

section OneZero

variable {R : Type*} [CommRing R] {k n o : Type*} [Fintype k] [DecidableEq k] [Fintype n]

theorem mul_oneZero_inl (P : Matrix o (k ⊕ n) R) (i : o) (j : k) :
    (P * (fromBlocks 1 0 0 0 : Matrix (k ⊕ n) (k ⊕ n) R)) i (.inl j) = P i (.inl j) := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem mul_oneZero_inr (P : Matrix o (k ⊕ n) R) (i : o) (j : n) :
    (P * (fromBlocks 1 0 0 0 : Matrix (k ⊕ n) (k ⊕ n) R)) i (.inr j) = 0 := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem oneZero_mul_inl (Q : Matrix (k ⊕ n) o R) (i : k) (j : o) :
    ((fromBlocks 1 0 0 0 : Matrix (k ⊕ n) (k ⊕ n) R) * Q) (.inl i) j = Q (.inl i) j := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem oneZero_mul_inr (Q : Matrix (k ⊕ n) o R) (i : n) (j : o) :
    ((fromBlocks 1 0 0 0 : Matrix (k ⊕ n) (k ⊕ n) R) * Q) (.inr i) j = 0 := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

end OneZero

/-! ### The base matrices `diag(1, 0, 0)` and `diag(0, 1, 0)` -/

section Base

variable (R : Type*) [CommRing R] (m₁ m₂ p : ℕ)

/-- The matrix `diag(1, 0, 0)` in blocks. -/
def baseA : Matrix (Blk m₁ m₂ p) (Blk m₁ m₂ p) R := fromBlocks 1 0 0 0

/-- The matrix `diag(0, 1, 0)` in blocks. -/
def baseB : Matrix (Blk m₁ m₂ p) (Blk m₁ m₂ p) R := fromBlocks 0 0 0 (fromBlocks 1 0 0 0)

variable {R m₁ m₂ p}

theorem mm_zero {R' : Type*} [CommRing R'] (f : R →+* R') {k l : Type*} :
    (0 : Matrix k l R).map f = 0 := by
  ext i j
  simp

theorem baseA_map {R' : Type*} [CommRing R'] (f : R →+* R') :
    (baseA R m₁ m₂ p).map f = baseA R' m₁ m₂ p := by
  simp only [baseA, fromBlocks_map, mm_one, mm_zero]

theorem baseB_map {R' : Type*} [CommRing R'] (f : R →+* R') :
    (baseB R m₁ m₂ p).map f = baseB R' m₁ m₂ p := by
  simp only [baseB, fromBlocks_map, mm_one, mm_zero]

theorem baseA_mul_baseB : baseA R m₁ m₂ p * baseB R m₁ m₂ p = 0 := by
  simp [baseA, baseB, fromBlocks_multiply]

theorem baseB_mul_baseA : baseB R m₁ m₂ p * baseA R m₁ m₂ p = 0 := by
  simp [baseA, baseB, fromBlocks_multiply]

variable {o : Type*}

theorem baseA_mul_inl (M : Matrix (Blk m₁ m₂ p) o R) (i : Fin m₁) (y : o) :
    (baseA R m₁ m₂ p * M) (.inl i) y = M (.inl i) y :=
  oneZero_mul_inl M i y

theorem baseA_mul_inr (M : Matrix (Blk m₁ m₂ p) o R) (x : Fin m₂ ⊕ Fin p) (y : o) :
    (baseA R m₁ m₂ p * M) (.inr x) y = 0 :=
  oneZero_mul_inr M x y

theorem mul_baseA_inl (M : Matrix o (Blk m₁ m₂ p) R) (x : o) (j : Fin m₁) :
    (M * baseA R m₁ m₂ p) x (.inl j) = M x (.inl j) :=
  mul_oneZero_inl M x j

theorem mul_baseA_inr (M : Matrix o (Blk m₁ m₂ p) R) (x : o) (y : Fin m₂ ⊕ Fin p) :
    (M * baseA R m₁ m₂ p) x (.inr y) = 0 :=
  mul_oneZero_inr M x y

theorem baseB_mul_inl (M : Matrix (Blk m₁ m₂ p) o R) (i : Fin m₁) (y : o) :
    (baseB R m₁ m₂ p * M) (.inl i) y = 0 := by
  simp [baseB, Matrix.mul_apply, Fintype.sum_sum_type]

theorem baseB_mul_mid (M : Matrix (Blk m₁ m₂ p) o R) (i : Fin m₂) (y : o) :
    (baseB R m₁ m₂ p * M) (.inr (.inl i)) y = M (.inr (.inl i)) y := by
  simp [baseB, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem baseB_mul_last (M : Matrix (Blk m₁ m₂ p) o R) (n : Fin p) (y : o) :
    (baseB R m₁ m₂ p * M) (.inr (.inr n)) y = 0 := by
  simp [baseB, Matrix.mul_apply, Fintype.sum_sum_type]

theorem mul_baseB_inl (M : Matrix o (Blk m₁ m₂ p) R) (x : o) (j : Fin m₁) :
    (M * baseB R m₁ m₂ p) x (.inl j) = 0 := by
  simp [baseB, Matrix.mul_apply, Fintype.sum_sum_type]

theorem mul_baseB_mid (M : Matrix o (Blk m₁ m₂ p) R) (x : o) (j : Fin m₂) :
    (M * baseB R m₁ m₂ p) x (.inr (.inl j)) = M x (.inr (.inl j)) := by
  simp [baseB, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem mul_baseB_last (M : Matrix o (Blk m₁ m₂ p) R) (x : o) (n : Fin p) :
    (M * baseB R m₁ m₂ p) x (.inr (.inr n)) = 0 := by
  simp [baseB, Matrix.mul_apply, Fintype.sum_sum_type]

end Base

/-! ## Degrees on the target -/

section DegLemmas

variable {σ : Type*} {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A power of a polynomial with constant coefficient `1` is `≡ 1` modulo `degGe 1`. -/
theorem pow_sub_one_mem {x : MvPolynomial σ ℂ} (hx : constantCoeff x = 1) (i : ℕ) :
    x ^ i - 1 ∈ (degGe 1 : Ideal (MvPolynomial σ ℂ)) := by
  apply mem_degGe_one
  rw [map_sub, map_pow, hx, one_pow, map_one, sub_self]

/-- `u • M ≡ M` modulo `degGe 2` when `u ≡ 1` modulo `degGe 1` and the entries of `M` lie in
`degGe 1`. -/
theorem smul_sub_inDeg {k l : Type*} {u : MvPolynomial σ ℂ} {M : Matrix k l (MvPolynomial σ ℂ)}
    (hu : u - 1 ∈ (degGe 1 : Ideal (MvPolynomial σ ℂ))) (hM : InDeg 1 M) :
    InDeg 2 (u • M - M) := fun i j => by
  have e : (u • M - M) i j = (u - 1) * M i j := by
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact mul_mem_degGe hu (hM i j)

omit [Fintype n] [DecidableEq n] in
/-- The linear part of `unA α P Q S` at `0`, for `α = 1 + W`. -/
theorem unA_sub_inDeg (α W : Matrix m m (MvPolynomial σ ℂ)) (P : Matrix m n (MvPolynomial σ ℂ))
    (Q : Matrix n m (MvPolynomial σ ℂ)) (S S₀ : Matrix n n (MvPolynomial σ ℂ)) (hα : α = 1 + W)
    (hW : InDeg 1 W) (hP : InDeg 1 P) (hQ : InDeg 1 Q) (hS : InDeg 2 (S - S₀)) :
    InDeg 2 (unA α P Q S - fromBlocks 1 0 0 0 - fromBlocks W P Q S₀) := by
  rintro (i | i) (j | j)
  · show α i j - (1 : Matrix m m (MvPolynomial σ ℂ)) i j - W i j ∈ _
    have e : α i j - (1 : Matrix m m (MvPolynomial σ ℂ)) i j - W i j = 0 := by
      rw [hα, Matrix.add_apply]
      ring
    rw [e]
    exact zero_mem _
  · show (α * P) i j - (0 : Matrix m n (MvPolynomial σ ℂ)) i j - P i j ∈ _
    have e : (α * P) i j - (0 : Matrix m n (MvPolynomial σ ℂ)) i j - P i j = (W * P) i j := by
      rw [hα, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.zero_apply]
      ring
    rw [e]
    exact (hW.mul hP) i j
  · show (Q * α) i j - (0 : Matrix n m (MvPolynomial σ ℂ)) i j - Q i j ∈ _
    have e : (Q * α) i j - (0 : Matrix n m (MvPolynomial σ ℂ)) i j - Q i j = (Q * W) i j := by
      rw [hα, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.zero_apply]
      ring
    rw [e]
    exact (hQ.mul hW) i j
  · show (S + Q * α * P) i j - (0 : Matrix n n (MvPolynomial σ ℂ)) i j - S₀ i j ∈ _
    have e : (S + Q * α * P) i j - (0 : Matrix n n (MvPolynomial σ ℂ)) i j - S₀ i j =
        (S - S₀) i j + (Q * α * P) i j := by
      rw [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply]
      ring
    rw [e]
    exact add_mem (hS i j) (((hQ.mul (inDeg_zero α)).mul hP) i j)

omit [DecidableEq n] in
/-- The linear part of `unB c α P Q B` at `0`, when `c` lies in `degGe 2` and `B ≡ E + B₀`. -/
theorem unB_sub_inDeg (c : MvPolynomial σ ℂ) (α : Matrix m m (MvPolynomial σ ℂ))
    (P : Matrix m n (MvPolynomial σ ℂ)) (Q : Matrix n m (MvPolynomial σ ℂ))
    (B E B₀ : Matrix n n (MvPolynomial σ ℂ))
    (hc : c ∈ (degGe 2 : Ideal (MvPolynomial σ ℂ))) (hP : InDeg 1 P) (hQ : InDeg 1 Q)
    (hB : InDeg 2 (B - E - B₀)) (hB₀ : InDeg 1 B₀) :
    InDeg 2 (unB c α P Q B - fromBlocks 0 0 0 E - fromBlocks 0 (-(P * E)) (-(E * Q)) B₀) := by
  have hBE : InDeg 1 (B - E) := by
    have e : B - E = (B - E - B₀) + B₀ := by abel
    rw [e]
    exact (hB.mono (by norm_num)).add hB₀
  rintro (i | i) (j | j)
  · show (c • α.adjugate + P * B * Q) i j - (0 : Matrix m m (MvPolynomial σ ℂ)) i j -
      (0 : Matrix m m (MvPolynomial σ ℂ)) i j ∈ _
    have e : (c • α.adjugate + P * B * Q) i j - (0 : Matrix m m (MvPolynomial σ ℂ)) i j -
        (0 : Matrix m m (MvPolynomial σ ℂ)) i j = (c • α.adjugate) i j + (P * B * Q) i j := by
      rw [Matrix.add_apply, Matrix.zero_apply]
      ring
    rw [e]
    exact add_mem ((InDeg.smul hc (inDeg_zero α.adjugate)) i j)
      (((hP.mul (inDeg_zero B)).mul hQ) i j)
  · show (-(P * B)) i j - (0 : Matrix m n (MvPolynomial σ ℂ)) i j - (-(P * E)) i j ∈ _
    have e : (-(P * B)) i j - (0 : Matrix m n (MvPolynomial σ ℂ)) i j - (-(P * E)) i j =
        -(P * (B - E)) i j := by
      rw [Matrix.mul_sub, Matrix.neg_apply, Matrix.neg_apply, Matrix.sub_apply,
        Matrix.zero_apply]
      ring
    rw [e]
    exact neg_mem ((hP.mul hBE) i j)
  · show (-(B * Q)) i j - (0 : Matrix n m (MvPolynomial σ ℂ)) i j - (-(E * Q)) i j ∈ _
    have e : (-(B * Q)) i j - (0 : Matrix n m (MvPolynomial σ ℂ)) i j - (-(E * Q)) i j =
        -((B - E) * Q) i j := by
      rw [Matrix.sub_mul, Matrix.neg_apply, Matrix.neg_apply, Matrix.sub_apply,
        Matrix.zero_apply]
      ring
    rw [e]
    exact neg_mem ((hBE.mul hQ) i j)
  · exact hB i j

end DegLemmas

section TargetDeg

variable (a b m₁ m₂)

theorem tgtDα_cc : constantCoeff (tgtDα a b m₁ m₂ γ) = 1 :=
  constantCoeff_det_one_add _ fun _ _ => X_mem_degGe_one _

theorem tgtDβ_cc : constantCoeff (tgtDβ a b m₁ m₂ γ) = 1 :=
  constantCoeff_det_one_add _ fun _ _ => X_mem_degGe_one _

theorem tgtUV_mem : tgtUV a b m₁ m₂ γ ∈
    (degGe 2 : Ideal (MvPolynomial (TgtV a b m₁ m₂ γ) ℂ)) :=
  mul_mem_degGe (X_mem_degGe_one _) (X_mem_degGe_one _)

theorem tgtT_cc : constantCoeff (tgtDα a b m₁ m₂ γ * tgtDβ a b m₁ m₂ γ) = 1 := by
  rw [_root_.map_mul, tgtDα_cc, tgtDβ_cc, one_mul]

/-- `bwdA ≡ diag(1, 0, 0) + psiA` modulo `degGe 2`. -/
theorem bwdA_sub : InDeg 2 (bwdA a b m₁ m₂ γ - baseA _ m₁ m₂ (a + b + 1) - psiA a b m₁ m₂ γ) := by
  have hA : InDeg 1 (tgtA a b m₁ m₂ γ) := fun _ _ => X_mem_degGe_one _
  have hS := unB_sub_inDeg
    (tgtDα a b m₁ m₂ γ ^ (2 * (a + b + 1)) * tgtDβ a b m₁ m₂ γ ^ (2 * (a + b) + 1) *
      tgtUV a b m₁ m₂ γ) (tgtβ a b m₁ m₂ γ) (tgtP₂ a b m₁ m₂ γ) (tgtQ₂ a b m₁ m₂ γ)
    ((tgtDα a b m₁ m₂ γ * tgtDβ a b m₁ m₂ γ) ^ (2 * b + 1) • tgtA a b m₁ m₂ γ) 0
    (tgtA a b m₁ m₂ γ) (Ideal.mul_mem_left _ _ (tgtUV_mem a b m₁ m₂ γ))
    (fun _ _ => X_mem_degGe_one _) (fun _ _ => X_mem_degGe_one _)
    (by
      rw [sub_zero]
      exact smul_sub_inDeg (pow_sub_one_mem (tgtT_cc a b m₁ m₂ γ) _) hA) hA
  simp only [Matrix.mul_zero, Matrix.zero_mul, neg_zero, fromBlocks_zero, sub_zero] at hS
  exact unA_sub_inDeg (tgtα a b m₁ m₂ γ) (tgtWα a b m₁ m₂ γ) (tgtP₁ a b m₁ m₂ γ)
    (tgtQ₁ a b m₁ m₂ γ) _ _ rfl (fun _ _ => X_mem_degGe_one _) (fun _ _ => X_mem_degGe_one _) (fun _ _ => X_mem_degGe_one _)
    hS

/-- `bwdB ≡ diag(0, 1, 0) + psiB` modulo `degGe 2`. -/
theorem bwdB_sub : InDeg 2 (bwdB a b m₁ m₂ γ - baseB _ m₁ m₂ (a + b + 1) - psiB a b m₁ m₂ γ) := by
  have hB : InDeg 1 (tgtB a b m₁ m₂ γ) := fun _ _ => X_mem_degGe_one _
  have hS := unA_sub_inDeg (tgtβ a b m₁ m₂ γ) (tgtWβ a b m₁ m₂ γ) (tgtP₂ a b m₁ m₂ γ)
    (tgtQ₂ a b m₁ m₂ γ)
    ((tgtDα a b m₁ m₂ γ * tgtDβ a b m₁ m₂ γ) ^ (2 * a + 1) • tgtB a b m₁ m₂ γ)
    (tgtB a b m₁ m₂ γ) rfl (fun _ _ => X_mem_degGe_one _) (fun _ _ => X_mem_degGe_one _)
    (fun _ _ => X_mem_degGe_one _)
    (smul_sub_inDeg (pow_sub_one_mem (tgtT_cc a b m₁ m₂ γ) _) hB)
  exact unB_sub_inDeg _ (tgtα a b m₁ m₂ γ) (tgtP₁ a b m₁ m₂ γ) (tgtQ₁ a b m₁ m₂ γ) _ _ _
    (Ideal.mul_mem_left _ _ (tgtUV_mem a b m₁ m₂ γ)) (fun _ _ => X_mem_degGe_one _)
    (fun _ _ => X_mem_degGe_one _) hS
    (InDeg.fromBlocks (fun _ _ => X_mem_degGe_one _) (fun _ _ => X_mem_degGe_one _)
      (fun _ _ => X_mem_degGe_one _) hB)

end TargetDeg

/-! ## The base point -/

/-- A base point of `Y_{a+m₁, b+m₂}` for the blocks `eR`, `eC`: `U = V = 0`, `A = diag(1, 0, 0)`
and `B = diag(0, 1, 0)` in blocks. -/
structure BasePt (z : YCoord (a + m₁ + (b + m₂) + 1) → ℂ) : Prop where
  A : blkA eR eC z = baseA ℂ m₁ m₂ (a + b + 1)
  B : blkB eR eC z = baseB ℂ m₁ m₂ (a + b + 1)
  U : z .U = 0
  V : z .V = 0

/-- The translation by the point `(z, 0)` of `Y_{a+m₁, b+m₂} × ℂ^γ`, as a ring homomorphism. -/
def srcTr (z : YCoord (a + m₁ + (b + m₂) + 1) → ℂ) :
    MvPolynomial (SrcV a b m₁ m₂ γ) ℂ →+* MvPolynomial (SrcV a b m₁ m₂ γ) ℂ :=
  (Window.transl (Sum.elim z 0)).toRingHom

theorem srcTr_X (z : YCoord (a + m₁ + (b + m₂) + 1) → ℂ) (v : SrcV a b m₁ m₂ γ) :
    srcTr γ z (X v) = X v + C (Sum.elim z 0 v) := by
  simp [srcTr, Window.transl]

theorem srcTr_C (z : YCoord (a + m₁ + (b + m₂) + 1) → ℂ) (c : ℂ) :
    srcTr γ z (C c : MvPolynomial (SrcV a b m₁ m₂ γ) ℂ) = C c := by
  simp [srcTr, Window.transl]

theorem constantCoeff_srcTr (z : YCoord (a + m₁ + (b + m₂) + 1) → ℂ)
    (f : MvPolynomial (SrcV a b m₁ m₂ γ) ℂ) :
    constantCoeff (srcTr γ z f) = eval (Sum.elim z 0) f :=
  constantCoeff_transl _ f

theorem srcA_inDeg : InDeg 1 MA := fun _ _ => X_mem_degGe_one _

theorem srcB_inDeg : InDeg 1 MB := fun _ _ => X_mem_degGe_one _

variable {γ eR eC} {z : YCoord (a + m₁ + (b + m₂) + 1) → ℂ} (hz : BasePt eR eC z)

include hz

theorem BasePt.srcA_T (x y : Blk m₁ m₂ (a + b + 1)) :
    srcTr γ z (MA x y) = MA x y + C (baseA ℂ m₁ m₂ (a + b + 1) x y) := by
  rw [← hz.A]
  simp [srcA, srcTr_X, blkA, ymatA]

theorem BasePt.srcB_T (x y : Blk m₁ m₂ (a + b + 1)) :
    srcTr γ z (MB x y) = MB x y + C (baseB ℂ m₁ m₂ (a + b + 1) x y) := by
  rw [← hz.B]
  simp [srcB, srcTr_X, blkB, ymatB]

theorem BasePt.srcA_map : (MA).map (srcTr γ z) = MA + baseA _ m₁ m₂ (a + b + 1) := by
  ext x y
  rw [Matrix.map_apply, hz.srcA_T, Matrix.add_apply, ← baseA_map (C : ℂ →+* _)]
  rfl

theorem BasePt.srcB_map : (MB).map (srcTr γ z) = MB + baseB _ m₁ m₂ (a + b + 1) := by
  ext x y
  rw [Matrix.map_apply, hz.srcB_T, Matrix.add_apply, ← baseB_map (C : ℂ →+* _)]
  rfl

theorem BasePt.eval_Dα : eval (Sum.elim z 0) δα = 1 := by
  rw [eval_srcDα]
  show (blkA eR eC z).toBlocks₁₁.det = 1
  rw [hz.A, baseA, toBlocks_fromBlocks₁₁, det_one]

theorem BasePt.eval_Dβ : eval (Sum.elim z 0) δβ = 1 := by
  rw [eval_srcDβ]
  show (blkB eR eC z).toBlocks₂₂.toBlocks₁₁.det = 1
  rw [hz.B, baseB, toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₁₁, det_one]

theorem BasePt.cc_Dα : constantCoeff (srcTr γ z δα) = 1 := by
  rw [constantCoeff_srcTr, hz.eval_Dα]

theorem BasePt.cc_Dβ : constantCoeff (srcTr γ z δβ) = 1 := by
  rw [constantCoeff_srcTr, hz.eval_Dβ]

/-- `fwd`, translated to the base point, agrees with `phi` modulo `degGe 2`. -/
theorem BasePt.fwd_sub_phi (v : TgtV a b m₁ m₂ γ) :
    srcTr γ z (fwd γ eR eC v) - phiV γ eR eC v ∈
      (degGe 2 : Ideal (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ)) := by
  have hcα := hz.cc_Dα (γ := γ)
  have hcβ := hz.cc_Dβ (γ := γ)
  rcases v with (⟨i, j⟩ | ⟨j, i⟩ | _ | _) | g | f
  · -- `A`
    have h3 : srcTr γ z ((schurNum MA).toBlocks₂₂ i j) =
        (schurNum ((MA).map (srcTr γ z))).toBlocks₂₂ i j :=
      congrFun (congrFun (schurNum_map (srcTr γ z) MA) (Sum.inr i)) (Sum.inr j)
    have h11 : ((MA).map (srcTr γ z)).toBlocks₁₁.det - 1 ∈
        (degGe 1 : Ideal (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ)) := by
      apply mem_degGe_one
      have e : ((MA).map (srcTr γ z)).toBlocks₁₁.det = srcTr γ z δα := by
        rw [srcDα, mm_det, toBlocks₁₁_map]
      rw [map_sub, e, hcα, map_one, sub_self]
    have h12 : InDeg 1 ((MA).map (srcTr γ z)).toBlocks₁₂ := fun i y => by
      show srcTr γ z (MA (.inl i) (.inr y)) ∈ _
      rw [hz.srcA_T, baseA, fromBlocks_apply₁₂, Matrix.zero_apply, C_0, add_zero]
      exact X_mem_degGe_one _
    have h21 : InDeg 1 ((MA).map (srcTr γ z)).toBlocks₂₁ := fun x j => by
      show srcTr γ z (MA (.inr x) (.inl j)) ∈ _
      rw [hz.srcA_T, baseA, fromBlocks_apply₂₁, Matrix.zero_apply, C_0, add_zero]
      exact X_mem_degGe_one _
    have h22e : ∀ x y, ((MA).map (srcTr γ z)).toBlocks₂₂ x y = MA (.inr x) (.inr y) := fun x y => by
      show srcTr γ z (MA (.inr x) (.inr y)) = _
      rw [hz.srcA_T, baseA, fromBlocks_apply₂₂, Matrix.zero_apply, C_0, add_zero]
    have h22 : InDeg 1 ((MA).map (srcTr γ z)).toBlocks₂₂ := fun x y => by
      rw [h22e]
      exact X_mem_degGe_one _
    have hs := schurNum_sub_inDeg _ h11 h12 h21 h22 (Sum.inr i) (Sum.inr j)
    rw [Matrix.sub_apply, h22e] at hs
    rw [fwd_A, _root_.map_mul, _root_.map_mul, map_pow, map_pow, h3]
    exact unit_mul_sub_mem (pow_mul_pow_sub_one hcα hcβ _ _) (X_mem_degGe_one _) hs
  · -- `B`
    have h3 : srcTr γ z (schurNum (MB).toBlocks₂₂ j i) =
        schurNum ((MB).map (srcTr γ z)).toBlocks₂₂ j i :=
      congrFun (congrFun (schurNum_map (srcTr γ z) (MB).toBlocks₂₂) j) i
    have h11 : ((MB).map (srcTr γ z)).toBlocks₂₂.toBlocks₁₁.det - 1 ∈
        (degGe 1 : Ideal (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ)) := by
      apply mem_degGe_one
      have e : ((MB).map (srcTr γ z)).toBlocks₂₂.toBlocks₁₁.det = srcTr γ z δβ := by
        rw [srcDβ, mm_det, toBlocks₂₂_map, toBlocks₁₁_map]
      rw [map_sub, e, hcβ, map_one, sub_self]
    have h12 : InDeg 1 ((MB).map (srcTr γ z)).toBlocks₂₂.toBlocks₁₂ := fun i n => by
      show srcTr γ z (MB (.inr (.inl i)) (.inr (.inr n))) ∈ _
      rw [hz.srcB_T, baseB, fromBlocks_apply₂₂, fromBlocks_apply₁₂, Matrix.zero_apply, C_0,
        add_zero]
      exact X_mem_degGe_one _
    have h21 : InDeg 1 ((MB).map (srcTr γ z)).toBlocks₂₂.toBlocks₂₁ := fun n j => by
      show srcTr γ z (MB (.inr (.inr n)) (.inr (.inl j))) ∈ _
      rw [hz.srcB_T, baseB, fromBlocks_apply₂₂, fromBlocks_apply₂₁, Matrix.zero_apply, C_0,
        add_zero]
      exact X_mem_degGe_one _
    have h22e : ∀ n n', ((MB).map (srcTr γ z)).toBlocks₂₂.toBlocks₂₂ n n' =
        MB (.inr (.inr n)) (.inr (.inr n')) := fun n n' => by
      show srcTr γ z (MB (.inr (.inr n)) (.inr (.inr n'))) = _
      rw [hz.srcB_T, baseB, fromBlocks_apply₂₂, fromBlocks_apply₂₂, Matrix.zero_apply, C_0,
        add_zero]
    have h22 : InDeg 1 ((MB).map (srcTr γ z)).toBlocks₂₂.toBlocks₂₂ := fun n n' => by
      rw [h22e]
      exact X_mem_degGe_one _
    have hs := schurNum_sub_inDeg _ h11 h12 h21 h22 j i
    rw [Matrix.sub_apply, h22e] at hs
    rw [fwd_B, _root_.map_mul, _root_.map_mul, map_pow, map_pow, h3]
    exact unit_mul_sub_mem (pow_mul_pow_sub_one hcα hcβ _ _) (X_mem_degGe_one _) hs
  · -- `U`
    rw [fwd_U, _root_.map_mul, _root_.map_mul, map_pow, map_pow, _root_.map_mul, srcTr_C, srcTr_X,
      Sum.elim_inl, hz.U, C_0, add_zero]
    refine unit_mul_sub_mem (pow_mul_pow_sub_one hcα hcβ _ _)
      (Ideal.mul_mem_left _ _ (X_mem_degGe_one _)) ?_
    rw [phiV, sub_self]
    exact zero_mem _
  · -- `V`
    rw [fwd_V, _root_.map_mul, _root_.map_mul, map_pow, map_pow, _root_.map_mul, srcTr_C, srcTr_X,
      Sum.elim_inl, hz.V, C_0, add_zero]
    refine unit_mul_sub_mem (pow_mul_pow_sub_one hcα hcβ _ _)
      (Ideal.mul_mem_left _ _ (X_mem_degGe_one _)) ?_
    rw [phiV, sub_self]
    exact zero_mem _
  · -- the coordinates of `ℂ^γ`
    have e : srcTr γ z (fwd γ eR eC (.inr (.inl g))) - phiV γ eR eC (.inr (.inl g)) = 0 := by
      rw [fwd_passive, srcTr_X]
      simp [phiV]
    rw [e]
    exact zero_mem _
  · -- the free coordinates
    have e : srcTr γ z (fwd γ eR eC (.inr (.inr f))) - phiV γ eR eC (.inr (.inr f)) = 0 := by
      rw [fwd_free]
      show srcTr γ z (fwdF γ eR eC f) - phiF γ eR eC f = 0
      rcases f with ((⟨i, j⟩ | ⟨i, y⟩ | ⟨x, j⟩) | (⟨i, j⟩ | ⟨i, n⟩ | ⟨n, j⟩)) <;>
        simp [fwdF, phiF, hz.srcA_T, hz.srcB_T, srcTr_C, baseA, baseB]
    rw [e]
    exact zero_mem _

/-- `bwd` agrees with the base point plus `psi` modulo `degGe 2`. -/
theorem BasePt.bwd_sub_psi (v : SrcV a b m₁ m₂ γ) :
    bwd γ eR eC v - C (Sum.elim z 0 v) - psiV γ eR eC v ∈
      (degGe 2 : Ideal (MvPolynomial (TgtV a b m₁ m₂ γ) ℂ)) := by
  rcases v with (⟨i, j⟩ | ⟨j, i⟩ | _ | _) | g
  · have h := bwdA_sub a b m₁ m₂ γ (eR i) (eC j)
    have e : (C (Sum.elim z (0 : γ → ℂ) (Sum.inl (YCoord.A i j))) :
        MvPolynomial (TgtV a b m₁ m₂ γ) ℂ) =
        baseA _ m₁ m₂ (a + b + 1) (eR i) (eC j) := by
      rw [← baseA_map (C : ℂ →+* MvPolynomial (TgtV a b m₁ m₂ γ) ℂ), Matrix.map_apply, ← hz.A]
      simp [blkA, ymatA]
    rw [bwd_A, e]
    exact h
  · have h := bwdB_sub a b m₁ m₂ γ (eC j) (eR i)
    have e : (C (Sum.elim z (0 : γ → ℂ) (Sum.inl (YCoord.B j i))) :
        MvPolynomial (TgtV a b m₁ m₂ γ) ℂ) =
        baseB _ m₁ m₂ (a + b + 1) (eC j) (eR i) := by
      rw [← baseB_map (C : ℂ →+* MvPolynomial (TgtV a b m₁ m₂ γ) ℂ), Matrix.map_apply, ← hz.B]
      simp [blkB, ymatB]
    rw [bwd_B, e]
    exact h
  · rw [bwd_U, Sum.elim_inl, hz.U, C_0, sub_zero]
    refine unit_mul_sub_mem (pow_mul_pow_sub_one (tgtDα_cc a b m₁ m₂ γ) (tgtDβ_cc a b m₁ m₂ γ) _ _)
      (Ideal.mul_mem_left _ _ (X_mem_degGe_one _)) ?_
    rw [psiV, sub_self]
    exact zero_mem _
  · rw [bwd_V, Sum.elim_inl, hz.V, C_0, sub_zero]
    refine unit_mul_sub_mem (pow_mul_pow_sub_one (tgtDα_cc a b m₁ m₂ γ) (tgtDβ_cc a b m₁ m₂ γ) _ _)
      (Ideal.mul_mem_left _ _ (X_mem_degGe_one _)) ?_
    rw [psiV, sub_self]
    exact zero_mem _
  · have e : bwd γ eR eC (.inr g) - C (Sum.elim z (0 : γ → ℂ) (Sum.inr g)) -
        psiV γ eR eC (.inr g) = 0 := by
      simp [bwd_passive, psiV]
    rw [e]
    exact zero_mem _

omit hz

/-! ## The equations at the base point -/

variable (γ eR eC)

/-- The entries of `AB - UV` vanish on the open part of `Y_{a+m₁, b+m₂}` times `ℂ^γ`. -/
theorem eqAB_mem (x y : Blk m₁ m₂ (a + b + 1)) :
    (MA * MB) x y - X (.inl .U) * X (.inl .V) *
        (1 : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
          (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ)) x y ∈
      vanishingIdeal ℂ (cyl (Yopen (a + m₁) (b + m₂)) : Set (SrcV a b m₁ m₂ γ → ℂ)) := by
  rw [mem_vanishingIdeal_iff]
  intro w hw
  have hw' : (fun c => w (Sum.inl c)) ∈ Yopen (a + m₁) (b + m₂) := hw
  have h := ((mem_Yopen_iff_blk eR eC _).1 hw').2.1
  have h1 : eval w ((MA * MB) x y) = (blkA eR eC (fun c => w (Sum.inl c)) *
      blkB eR eC (fun c => w (Sum.inl c))) x y := by
    rw [← srcA_map_eval γ, ← srcB_map_eval γ, ← mm_mul]
    rfl
  have h2 : eval w ((1 : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
      (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ)) x y) =
      (1 : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1)) ℂ) x y :=
    congrFun (congrFun (mm_one (eval w)) x) y
  rw [aeval_eq_eval, map_sub, _root_.map_mul, _root_.map_mul, eval_X, eval_X, h1, h2, h,
    Matrix.smul_apply, smul_eq_mul]
  linear_combination (w (Sum.inl .U) * w (Sum.inl .V) *
    (1 : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1)) ℂ) x y) * eps_mul_self eR eC

/-- The entries of `BA - UV` vanish on the open part of `Y_{a+m₁, b+m₂}` times `ℂ^γ`. -/
theorem eqBA_mem (x y : Blk m₁ m₂ (a + b + 1)) :
    (MB * MA) x y - X (.inl .U) * X (.inl .V) *
        (1 : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
          (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ)) x y ∈
      vanishingIdeal ℂ (cyl (Yopen (a + m₁) (b + m₂)) : Set (SrcV a b m₁ m₂ γ → ℂ)) := by
  rw [mem_vanishingIdeal_iff]
  intro w hw
  have hw' : (fun c => w (Sum.inl c)) ∈ Yopen (a + m₁) (b + m₂) := hw
  have h := ((mem_Yopen_iff_blk eR eC _).1 hw').2.2.1
  have h1 : eval w ((MB * MA) x y) = (blkB eR eC (fun c => w (Sum.inl c)) *
      blkA eR eC (fun c => w (Sum.inl c))) x y := by
    rw [← srcA_map_eval γ, ← srcB_map_eval γ, ← mm_mul]
    rfl
  have h2 : eval w ((1 : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
      (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ)) x y) =
      (1 : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1)) ℂ) x y :=
    congrFun (congrFun (mm_one (eval w)) x) y
  rw [aeval_eq_eval, map_sub, _root_.map_mul, _root_.map_mul, eval_X, eval_X, h1, h2, h,
    Matrix.smul_apply, smul_eq_mul]
  linear_combination (w (Sum.inl .U) * w (Sum.inl .V) *
    (1 : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1)) ℂ) x y) * eps_mul_self eR eC

section Hom

variable {σ : Type*} {k l o : Type*} [Fintype l]

/-- The entries of a product of matrices with homogeneous entries are homogeneous. -/
theorem isHomogeneous_mul_apply {K : Matrix k l (MvPolynomial σ ℂ)}
    {M : Matrix l o (MvPolynomial σ ℂ)} {d e : ℕ} (hK : ∀ i j, (K i j).IsHomogeneous d)
    (hM : ∀ i j, (M i j).IsHomogeneous e) (x : k) (y : o) :
    ((K * M) x y).IsHomogeneous (d + e) := by
  rw [Matrix.mul_apply]
  exact IsHomogeneous.sum _ _ _ fun c _ => (hK x c).mul (hM c y)

end Hom

theorem baseA_isHomogeneous {σ : Type*} (m₁ m₂ p : ℕ) (x y : Blk m₁ m₂ p) :
    (baseA (MvPolynomial σ ℂ) m₁ m₂ p x y).IsHomogeneous 0 := by
  rw [← baseA_map (C : ℂ →+* MvPolynomial σ ℂ)]
  exact isHomogeneous_C _ _

theorem baseB_isHomogeneous {σ : Type*} (m₁ m₂ p : ℕ) (x y : Blk m₁ m₂ p) :
    (baseB (MvPolynomial σ ℂ) m₁ m₂ p x y).IsHomogeneous 0 := by
  rw [← baseB_map (C : ℂ →+* MvPolynomial σ ℂ)]
  exact isHomogeneous_C _ _

variable {γ eR eC}

local notation "A₀" => baseA (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ) m₁ m₂ (a + b + 1)
local notation "B₀" => baseB (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ) m₁ m₂ (a + b + 1)

include hz

/-- The linear parts of the equations `AB = UV` at the base point lie in the tangent cone
ideal. -/
theorem BasePt.bad_AB (x y : Blk m₁ m₂ (a + b + 1)) :
    (A₀ * MB + MA * B₀) x y ∈
      tcAt (vanishingIdeal ℂ (cyl (Yopen (a + m₁) (b + m₂)) : Set (SrcV a b m₁ m₂ γ → ℂ)))
        (Sum.elim z 0) := by
  have hT : srcTr γ z ((MA * MB) x y - X (.inl .U) * X (.inl .V) *
      (1 : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
        (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ)) x y) =
      ((MA + A₀) * (MB + B₀)) x y -
        X (.inl .U) * X (.inl .V) *
          (1 : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
            (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ)) x y := by
    have h1 : srcTr γ z ((MA * MB) x y) =
        ((MA).map (srcTr γ z) * (MB).map (srcTr γ z)) x y := by
      rw [← mm_mul]
      rfl
    have h2 : srcTr γ z ((1 : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
        (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ)) x y) =
        (1 : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
          (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ)) x y :=
      congrFun (congrFun (mm_one (srcTr γ z)) x) y
    rw [map_sub, _root_.map_mul, _root_.map_mul, h1, h2, srcTr_X, srcTr_X, hz.srcA_map,
      hz.srcB_map, Sum.elim_inl, Sum.elim_inl, hz.U, hz.V, C_0, add_zero, add_zero]
  refine WGA.linear_mem_tangentConeIdeal _ (srcTr γ z ((MA * MB) x y - X (.inl .U) * X (.inl .V) *
      (1 : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
        (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ)) x y)) _ 1 ?_ ?_ (by simp) ?_
  · rw [Matrix.add_apply]
    exact IsHomogeneous.add
      (isHomogeneous_mul_apply (d := 0) (e := 1) (baseA_isHomogeneous _ _ _)
        (fun _ _ => isHomogeneous_X _ _) x y)
      (isHomogeneous_mul_apply (d := 1) (e := 0) (fun _ _ => isHomogeneous_X _ _)
        (baseB_isHomogeneous _ _ _) x y)
  · have e : srcTr γ z ((MA * MB) x y - X (.inl .U) * X (.inl .V) *
        (1 : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
          (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ)) x y) -
        (A₀ * MB + MA * B₀) x y =
        (MA * MB) x y - X (.inl .U) * X (.inl .V) *
          (1 : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
            (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ)) x y := by
      rw [hT, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, baseA_mul_baseB]
      simp only [Matrix.add_apply, Matrix.zero_apply]
      ring
    rw [e]
    exact sub_mem ((srcA_inDeg γ eR eC).mul (srcB_inDeg γ eR eC) x y)
      (Ideal.mul_mem_right _ _ (mul_mem_degGe (X_mem_degGe_one _) (X_mem_degGe_one _)))
  · rw [one_mul]
    exact Ideal.mem_map_of_mem (Window.transl (Sum.elim z 0)) (eqAB_mem γ eR eC x y)

/-- The linear parts of the equations `BA = UV` at the base point lie in the tangent cone
ideal. -/
theorem BasePt.bad_BA (x y : Blk m₁ m₂ (a + b + 1)) :
    (B₀ * MA + MB * A₀) x y ∈
      tcAt (vanishingIdeal ℂ (cyl (Yopen (a + m₁) (b + m₂)) : Set (SrcV a b m₁ m₂ γ → ℂ)))
        (Sum.elim z 0) := by
  have hT : srcTr γ z ((MB * MA) x y - X (.inl .U) * X (.inl .V) *
      (1 : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
        (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ)) x y) =
      ((MB + B₀) * (MA + A₀)) x y -
        X (.inl .U) * X (.inl .V) *
          (1 : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
            (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ)) x y := by
    have h1 : srcTr γ z ((MB * MA) x y) =
        ((MB).map (srcTr γ z) * (MA).map (srcTr γ z)) x y := by
      rw [← mm_mul]
      rfl
    have h2 : srcTr γ z ((1 : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
        (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ)) x y) =
        (1 : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
          (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ)) x y :=
      congrFun (congrFun (mm_one (srcTr γ z)) x) y
    rw [map_sub, _root_.map_mul, _root_.map_mul, h1, h2, srcTr_X, srcTr_X, hz.srcA_map,
      hz.srcB_map, Sum.elim_inl, Sum.elim_inl, hz.U, hz.V, C_0, add_zero, add_zero]
  refine WGA.linear_mem_tangentConeIdeal _ (srcTr γ z ((MB * MA) x y - X (.inl .U) * X (.inl .V) *
      (1 : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
        (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ)) x y)) _ 1 ?_ ?_ (by simp) ?_
  · rw [Matrix.add_apply]
    exact IsHomogeneous.add
      (isHomogeneous_mul_apply (d := 0) (e := 1) (baseB_isHomogeneous _ _ _)
        (fun _ _ => isHomogeneous_X _ _) x y)
      (isHomogeneous_mul_apply (d := 1) (e := 0) (fun _ _ => isHomogeneous_X _ _)
        (baseA_isHomogeneous _ _ _) x y)
  · have e : srcTr γ z ((MB * MA) x y - X (.inl .U) * X (.inl .V) *
        (1 : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
          (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ)) x y) -
        (B₀ * MA + MB * A₀) x y =
        (MB * MA) x y - X (.inl .U) * X (.inl .V) *
          (1 : Matrix (Blk m₁ m₂ (a + b + 1)) (Blk m₁ m₂ (a + b + 1))
            (MvPolynomial (SrcV a b m₁ m₂ γ) ℂ)) x y := by
      rw [hT, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, baseB_mul_baseA]
      simp only [Matrix.add_apply, Matrix.zero_apply]
      ring
    rw [e]
    exact sub_mem ((srcB_inDeg γ eR eC).mul (srcA_inDeg γ eR eC) x y)
      (Ideal.mul_mem_right _ _ (mul_mem_degGe (X_mem_degGe_one _) (X_mem_degGe_one _)))
  · rw [one_mul]
    exact Ideal.mem_map_of_mem (Window.transl (Sum.elim z 0)) (eqBA_mem γ eR eC x y)

omit hz

local notation "TCz" =>
  tcAt (vanishingIdeal ℂ (cyl (Yopen (a + m₁) (b + m₂)) : Set (SrcV a b m₁ m₂ γ → ℂ)))
    (Sum.elim z 0)

include hz

theorem BasePt.srcA_22_mem (i j : Fin m₂) : MA (.inr (.inl i)) (.inr (.inl j)) ∈ TCz := by
  have h := hz.bad_AB (γ := γ) (.inr (.inl i)) (.inr (.inl j))
  rwa [Matrix.add_apply, baseA_mul_inr, mul_baseB_mid, zero_add] at h

theorem BasePt.srcA_32_mem (n : Fin (a + b + 1)) (j : Fin m₂) :
    MA (.inr (.inr n)) (.inr (.inl j)) ∈ TCz := by
  have h := hz.bad_AB (γ := γ) (.inr (.inr n)) (.inr (.inl j))
  rwa [Matrix.add_apply, baseA_mul_inr, mul_baseB_mid, zero_add] at h

theorem BasePt.srcA_23_mem (i : Fin m₂) (n : Fin (a + b + 1)) :
    MA (.inr (.inl i)) (.inr (.inr n)) ∈ TCz := by
  have h := hz.bad_BA (γ := γ) (.inr (.inl i)) (.inr (.inr n))
  rwa [Matrix.add_apply, baseB_mul_mid, mul_baseA_inr, add_zero] at h

theorem BasePt.srcB_11_mem (i j : Fin m₁) : MB (.inl i) (.inl j) ∈ TCz := by
  have h := hz.bad_AB (γ := γ) (.inl i) (.inl j)
  rwa [Matrix.add_apply, baseA_mul_inl, mul_baseB_inl, add_zero] at h

theorem BasePt.srcB_13_mem (i : Fin m₁) (n : Fin (a + b + 1)) :
    MB (.inl i) (.inr (.inr n)) ∈ TCz := by
  have h := hz.bad_AB (γ := γ) (.inl i) (.inr (.inr n))
  rwa [Matrix.add_apply, baseA_mul_inl, mul_baseB_last, add_zero] at h

theorem BasePt.srcB_31_mem (n : Fin (a + b + 1)) (j : Fin m₁) :
    MB (.inr (.inr n)) (.inl j) ∈ TCz := by
  have h := hz.bad_BA (γ := γ) (.inr (.inr n)) (.inl j)
  rwa [Matrix.add_apply, baseB_mul_last, mul_baseA_inl, zero_add] at h

theorem BasePt.srcBA_12_mem (i : Fin m₁) (j : Fin m₂) :
    MB (.inl i) (.inr (.inl j)) + MA (.inl i) (.inr (.inl j)) ∈ TCz := by
  have h := hz.bad_AB (γ := γ) (.inl i) (.inr (.inl j))
  rwa [Matrix.add_apply, baseA_mul_inl, mul_baseB_mid] at h

theorem BasePt.srcBA_21_mem (i : Fin m₂) (j : Fin m₁) :
    MB (.inr (.inl i)) (.inl j) + MA (.inr (.inl i)) (.inl j) ∈ TCz := by
  have h := hz.bad_BA (γ := γ) (.inr (.inl i)) (.inl j)
  rw [Matrix.add_apply, baseB_mul_mid, mul_baseA_inl] at h
  have e : MB (.inr (.inl i)) (.inl j) + MA (.inr (.inl i)) (.inl j) =
      MA (.inr (.inl i)) (.inl j) + MB (.inr (.inl i)) (.inl j) := add_comm _ _
  rw [e]
  exact h

omit hz

/-! ## The entries of `psiB` and homogeneity -/

variable (γ eR eC)

section PsiB

variable (a b m₁ m₂)

theorem psiB_12_inl (i : Fin m₁) (j : Fin m₂) :
    psiB a b m₁ m₂ γ (.inl i) (.inr (.inl j)) = -tgtP₁ a b m₁ m₂ γ i (.inl j) := by
  show (-(tgtP₁ a b m₁ m₂ γ * (fromBlocks 1 0 0 0 :
    Matrix (Fin m₂ ⊕ Fin (a + b + 1)) (Fin m₂ ⊕ Fin (a + b + 1))
      (MvPolynomial (TgtV a b m₁ m₂ γ) ℂ)))) i (Sum.inl j) = _
  rw [Matrix.neg_apply, mul_oneZero_inl]

theorem psiB_12_inr (i : Fin m₁) (n : Fin (a + b + 1)) :
    psiB a b m₁ m₂ γ (.inl i) (.inr (.inr n)) = 0 := by
  show (-(tgtP₁ a b m₁ m₂ γ * (fromBlocks 1 0 0 0 :
    Matrix (Fin m₂ ⊕ Fin (a + b + 1)) (Fin m₂ ⊕ Fin (a + b + 1))
      (MvPolynomial (TgtV a b m₁ m₂ γ) ℂ)))) i (Sum.inr n) = _
  rw [Matrix.neg_apply, mul_oneZero_inr, neg_zero]

theorem psiB_21_inl (i : Fin m₂) (j : Fin m₁) :
    psiB a b m₁ m₂ γ (.inr (.inl i)) (.inl j) = -tgtQ₁ a b m₁ m₂ γ (.inl i) j := by
  show (-((fromBlocks 1 0 0 0 :
    Matrix (Fin m₂ ⊕ Fin (a + b + 1)) (Fin m₂ ⊕ Fin (a + b + 1))
      (MvPolynomial (TgtV a b m₁ m₂ γ) ℂ)) * tgtQ₁ a b m₁ m₂ γ)) (Sum.inl i) j = _
  rw [Matrix.neg_apply, oneZero_mul_inl]

theorem psiB_21_inr (n : Fin (a + b + 1)) (j : Fin m₁) :
    psiB a b m₁ m₂ γ (.inr (.inr n)) (.inl j) = 0 := by
  show (-((fromBlocks 1 0 0 0 :
    Matrix (Fin m₂ ⊕ Fin (a + b + 1)) (Fin m₂ ⊕ Fin (a + b + 1))
      (MvPolynomial (TgtV a b m₁ m₂ γ) ℂ)) * tgtQ₁ a b m₁ m₂ γ)) (Sum.inr n) j = _
  rw [Matrix.neg_apply, oneZero_mul_inr, neg_zero]

theorem psiA_isHomogeneous (x y : Blk m₁ m₂ (a + b + 1)) :
    (psiA a b m₁ m₂ γ x y).IsHomogeneous 1 := by
  rcases x with i | i | n <;> rcases y with j | j | n' <;>
    first
    | exact isHomogeneous_X _ _
    | exact isHomogeneous_zero _ _ _

theorem psiB_isHomogeneous (x y : Blk m₁ m₂ (a + b + 1)) :
    (psiB a b m₁ m₂ γ x y).IsHomogeneous 1 := by
  rcases x with i | i | n
  · rcases y with j | j | n'
    · exact isHomogeneous_zero _ _ _
    · rw [psiB_12_inl]
      exact (isHomogeneous_X _ _).neg
    · rw [psiB_12_inr]
      exact isHomogeneous_zero _ _ _
  · rcases y with j | j | n'
    · rw [psiB_21_inl]
      exact (isHomogeneous_X _ _).neg
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_X _ _
  · rcases y with j | j | n'
    · rw [psiB_21_inr]
      exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_X _ _

end PsiB

theorem phiV_isHomogeneous (v : TgtV a b m₁ m₂ γ) : (phiV γ eR eC v).IsHomogeneous 1 := by
  rcases v with (⟨i, j⟩ | ⟨j, i⟩ | _ | _) | g | f
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_X _ _
  · exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)
  · exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)
  · exact isHomogeneous_X _ _
  · rcases f with ((⟨i, j⟩ | ⟨i, y⟩ | ⟨x, j⟩) | (⟨i, j⟩ | ⟨i, n⟩ | ⟨n, j⟩)) <;>
      exact isHomogeneous_X _ _

theorem psiV_isHomogeneous (v : SrcV a b m₁ m₂ γ) : (psiV γ eR eC v).IsHomogeneous 1 := by
  rcases v with (⟨i, j⟩ | ⟨j, i⟩ | _ | _) | g
  · exact psiA_isHomogeneous a b m₁ m₂ γ _ _
  · exact psiB_isHomogeneous a b m₁ m₂ γ _ _
  · exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)
  · exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)
  · exact isHomogeneous_X _ _

theorem psi_C (c : ℂ) : psi γ eR eC (C c) = C c := by
  rw [psi, aeval_C]
  rfl

theorem phi_C (c : ℂ) : phi γ eR eC (C c) = C c := by
  rw [phi, aeval_C]
  rfl

/-- `psi ∘ phi` is the identity on the coordinates. -/
theorem psi_phi (v : TgtV a b m₁ m₂ γ) : psi γ eR eC (phi γ eR eC (X v)) = X v := by
  rw [phi_X]
  rcases v with (⟨i, j⟩ | ⟨j, i⟩ | _ | _) | g | f
  · rw [phiV_A, psi_srcA]
    simp [psiA, tgtA]
  · rw [phiV_B, psi_srcB]
    simp [psiB, tgtB]
  · rw [phiV_U, _root_.map_mul, psi_C, psi_X, psiV_U, ← mul_assoc, ← C_mul, sgn_mul_self, C_1,
      one_mul]
  · rw [phiV_V, _root_.map_mul, psi_C, psi_X, psiV_V, ← mul_assoc, ← C_mul, sgn_mul_self, C_1,
      one_mul]
  · rw [phiV_passive, psi_X, psiV_passive]
  · rw [phiV_free]
    rcases f with ((⟨i, j⟩ | ⟨i, y⟩ | ⟨x, j⟩) | (⟨i, j⟩ | ⟨i, n⟩ | ⟨n, j⟩)) <;>
      simp [phiF, psi_srcA, psi_srcB, psiA, psiB, tgtWα, tgtP₁, tgtQ₁, tgtWβ, tgtP₂, tgtQ₂]

variable {γ eR eC}

include hz

/-- The coordinates of `Y_{a+m₁, b+m₂} × ℂ^γ` agree with their images under `phi ∘ psi` modulo
the tangent cone ideal at the base point. -/
theorem BasePt.bad_mem (v : SrcV a b m₁ m₂ γ) :
    X v - phi γ eR eC (psi γ eR eC (X v)) ∈ TCz := by
  rcases v with (⟨i, j⟩ | ⟨j, i⟩ | _ | _) | g
  · have e1 : (X (Sum.inl (YCoord.A i j)) : MvPolynomial (SrcV a b m₁ m₂ γ) ℂ) =
        MA (eR i) (eC j) := by
      simp [srcA]
    rw [e1, psi_srcA]
    generalize eR i = x
    generalize eC j = y
    rcases x with i' | i' | n
    · have e : MA (.inl i') y - phi γ eR eC (psiA a b m₁ m₂ γ (.inl i') y) = 0 := by
        rcases y with j' | y' <;> simp [psiA, tgtWα, tgtP₁, phi_X, phiV, phiF]
      rw [e]
      exact zero_mem _
    · rcases y with j' | j' | n'
      · have e : MA (.inr (.inl i')) (.inl j') -
            phi γ eR eC (psiA a b m₁ m₂ γ (.inr (.inl i')) (.inl j')) = 0 := by
          simp [psiA, tgtQ₁, phi_X, phiV, phiF]
        rw [e]
        exact zero_mem _
      · have e : phi γ eR eC (psiA a b m₁ m₂ γ (.inr (.inl i')) (.inr (.inl j'))) = 0 := by
          simp [psiA]
        rw [e, sub_zero]
        exact hz.srcA_22_mem i' j'
      · have e : phi γ eR eC (psiA a b m₁ m₂ γ (.inr (.inl i')) (.inr (.inr n'))) = 0 := by
          simp [psiA]
        rw [e, sub_zero]
        exact hz.srcA_23_mem i' n'
    · rcases y with j' | j' | n'
      · have e : MA (.inr (.inr n)) (.inl j') -
            phi γ eR eC (psiA a b m₁ m₂ γ (.inr (.inr n)) (.inl j')) = 0 := by
          simp [psiA, tgtQ₁, phi_X, phiV, phiF]
        rw [e]
        exact zero_mem _
      · have e : phi γ eR eC (psiA a b m₁ m₂ γ (.inr (.inr n)) (.inr (.inl j'))) = 0 := by
          simp [psiA]
        rw [e, sub_zero]
        exact hz.srcA_32_mem n j'
      · have e : MA (.inr (.inr n)) (.inr (.inr n')) -
            phi γ eR eC (psiA a b m₁ m₂ γ (.inr (.inr n)) (.inr (.inr n'))) = 0 := by
          simp [psiA, tgtA, phi_X, phiV]
        rw [e]
        exact zero_mem _
  · have e1 : (X (Sum.inl (YCoord.B j i)) : MvPolynomial (SrcV a b m₁ m₂ γ) ℂ) =
        MB (eC j) (eR i) := by
      simp [srcB]
    rw [e1, psi_srcB]
    generalize eC j = x
    generalize eR i = y
    rcases x with i' | i' | n
    · rcases y with j' | j' | n'
      · have e : phi γ eR eC (psiB a b m₁ m₂ γ (.inl i') (.inl j')) = 0 := by
          simp [psiB]
        rw [e, sub_zero]
        exact hz.srcB_11_mem i' j'
      · have e : MB (.inl i') (.inr (.inl j')) -
            phi γ eR eC (psiB a b m₁ m₂ γ (.inl i') (.inr (.inl j'))) =
            MB (.inl i') (.inr (.inl j')) + MA (.inl i') (.inr (.inl j')) := by
          simp only [psiB_12_inl, map_neg, tgtP₁, phi_X, phiV, phiF, sub_neg_eq_add]
        rw [e]
        exact hz.srcBA_12_mem i' j'
      · rw [psiB_12_inr, map_zero, sub_zero]
        exact hz.srcB_13_mem i' n'
    · rcases y with j' | j' | n'
      · have e : MB (.inr (.inl i')) (.inl j') -
            phi γ eR eC (psiB a b m₁ m₂ γ (.inr (.inl i')) (.inl j')) =
            MB (.inr (.inl i')) (.inl j') + MA (.inr (.inl i')) (.inl j') := by
          simp only [psiB_21_inl, map_neg, tgtQ₁, phi_X, phiV, phiF, sub_neg_eq_add]
        rw [e]
        exact hz.srcBA_21_mem i' j'
      · have e : MB (.inr (.inl i')) (.inr (.inl j')) -
            phi γ eR eC (psiB a b m₁ m₂ γ (.inr (.inl i')) (.inr (.inl j'))) = 0 := by
          simp [psiB, tgtWβ, phi_X, phiV, phiF]
        rw [e]
        exact zero_mem _
      · have e : MB (.inr (.inl i')) (.inr (.inr n')) -
            phi γ eR eC (psiB a b m₁ m₂ γ (.inr (.inl i')) (.inr (.inr n'))) = 0 := by
          simp [psiB, tgtP₂, phi_X, phiV, phiF]
        rw [e]
        exact zero_mem _
    · rcases y with j' | j' | n'
      · rw [psiB_21_inr, map_zero, sub_zero]
        exact hz.srcB_31_mem n j'
      · have e : MB (.inr (.inr n)) (.inr (.inl j')) -
            phi γ eR eC (psiB a b m₁ m₂ γ (.inr (.inr n)) (.inr (.inl j'))) = 0 := by
          simp [psiB, tgtQ₂, phi_X, phiV, phiF]
        rw [e]
        exact zero_mem _
      · have e : MB (.inr (.inr n)) (.inr (.inr n')) -
            phi γ eR eC (psiB a b m₁ m₂ γ (.inr (.inr n)) (.inr (.inr n'))) = 0 := by
          simp [psiB, tgtB, phi_X, phiV]
        rw [e]
        exact zero_mem _
  · have e : (X (Sum.inl YCoord.U) : MvPolynomial (SrcV a b m₁ m₂ γ) ℂ) -
        phi γ eR eC (psi γ eR eC (X (Sum.inl YCoord.U))) = 0 := by
      rw [psi_X, psiV_U, _root_.map_mul, phi_C, phi_X, phiV_U, ← mul_assoc, ← C_mul,
        sgn_mul_self, C_1, one_mul, sub_self]
    rw [e]
    exact zero_mem _
  · have e : (X (Sum.inl YCoord.V) : MvPolynomial (SrcV a b m₁ m₂ γ) ℂ) -
        phi γ eR eC (psi γ eR eC (X (Sum.inl YCoord.V))) = 0 := by
      rw [psi_X, psiV_V, _root_.map_mul, phi_C, phi_X, phiV_V, ← mul_assoc, ← C_mul,
        sgn_mul_self, C_1, one_mul, sub_self]
    rw [e]
    exact zero_mem _
  · have e : (X (Sum.inr g) : MvPolynomial (SrcV a b m₁ m₂ γ) ℂ) -
        phi γ eR eC (psi γ eR eC (X (Sum.inr g))) = 0 := by
      rw [psi_X, psiV_passive, phi_X, phiV_passive, sub_self]
    rw [e]
    exact zero_mem _

/-- **Rank reduction for tangent cones.** At a base point `z` of `Y_{a+m₁, b+m₂}` for the blocks
`eR`, `eC`, the tangent cone ideal of `Y_{a+m₁, b+m₂} × ℂ^γ` at `(z, 0)` is the preimage, under
the surjective linear substitution `psi`, of the tangent cone ideal of
`Y_{a,b} × ℂ^γ × ℂ^d` at `0`, where `d = k² - p²` is the number of the free coordinates
`FreeIdx m₁ m₂ p`. Here `Y` is given by the vanishing ideal `Yideal` of its open part, so both
sides are tangent cones of reduced closures.

This is the consequence for tangent cones of the two eliminations of Codex, `bdd_hook_germ.md`,
§4 (`52e4bc7`, 13 December 2026; unpublished and ours). The proof compares the two charts `fwd`
and `bwd` by `UnionCorr.tcAt_eq_comap_of_charts`. -/
theorem BasePt.tc_comap :
    tcAt ((Yideal (a + m₁) (b + m₂)).map (rename (Sum.inl : _ → SrcV a b m₁ m₂ γ)))
        (Sum.elim z 0) =
      (tangentConeIdeal ((Yideal a b).map (rename (Sum.inl : _ → TgtV a b m₁ m₂ γ)))).comap
        (psi γ eR eC) ∧
    Function.Surjective (psi γ eR eC) := by
  have h := tcAt_eq_comap_of_charts
    (cyl (Yopen (a + m₁) (b + m₂)) : Set (SrcV a b m₁ m₂ γ → ℂ))
    (cyl (Yopen a b) : Set (TgtV a b m₁ m₂ γ → ℂ)) (Sum.elim z 0) 0 (fwd γ eR eC) (bwd γ eR eC)
    (phi γ eR eC) (psi γ eR eC) (δα * δβ) (tgtDα a b m₁ m₂ γ * tgtDβ a b m₁ m₂ γ)
    (by rw [_root_.map_mul, hz.eval_Dα, hz.eval_Dβ]; norm_num)
    (by rw [eval_zero, tgtT_cc]; exact one_ne_zero)
    (fun w hw hδ => fwd_mem γ eR eC w hw hδ) (fun w hw hδ => bwd_mem γ eR eC w hw hδ)
    (fun v => by rw [phi_X]; exact phiV_isHomogeneous γ eR eC v)
    (fun v => by rw [psi_X]; exact psiV_isHomogeneous γ eR eC v)
    (fun v => by
      have h := hz.fwd_sub_phi (γ := γ) v
      have e : Window.transl (Sum.elim z 0) (fwd γ eR eC v) -
          C ((0 : TgtV a b m₁ m₂ γ → ℂ) v) - phi γ eR eC (X v) =
          srcTr γ z (fwd γ eR eC v) - phiV γ eR eC v := by
        rw [phi_X, Pi.zero_apply, C_0, sub_zero]
        rfl
      rw [e]
      exact h)
    (fun v => by
      rw [transl_zero', psi_X]
      exact hz.bwd_sub_psi v)
    (psi_phi γ eR eC) hz.bad_mem
  rw [vanishingIdeal_cylinder, vanishingIdeal_cylinder, tcAt_zero] at h
  exact h

end SymFun.HookRibbon
