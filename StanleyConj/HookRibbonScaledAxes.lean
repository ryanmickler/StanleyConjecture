import StanleyConj.HookRibbonScaledMinimum
import StanleyConj.HookRibbonPhysical

/-!
# The scaled chamber of a hook

In the notation of `notes/hook_family/scaled_dilation.md`, (2), (5) and (11)
at `da87d9f`, set `t = su`, `Q = uq`, `S = s`. This is the grading of
the circular section, where both matrix blocks have degree one at fixed
`q,t`. The ordinary tangent grading of the two pivots is a separate issue.
-/

noncomputable section
namespace SymFun.HookRibbon.Scaled

open Characters Circular Finset Geo UnionCorr UnionCorr.StairTC

variable {σ : Type} [Fintype σ] {p : ℕ}

/-- One exponent of a character in the scaled variables. The last alternative
records the ratio of one span or gap to its physical value. -/
inductive Dir (p : ℕ)
  | q | s | u | ratio (v : HookVar p)
  deriving DecidableEq, Fintype

/-- Keep the two plane variables, optionally retaining dilation and the
independent ratios. Omitting an axis sets its character to one. -/
structure Axes (σ : Type) (p : ℕ) where
  /-- Which character each independent variable measures. -/
  dir : σ → Dir p
  /-- The first plane coordinate. -/
  q : σ
  /-- The second plane coordinate. -/
  s : σ
  /-- The first coordinate measures the exponent of `q`. -/
  hq : dir q = .q
  /-- The second coordinate measures the exponent of `s`. -/
  hs : dir s = .s

/-- The physical plane after forgetting every extra character. -/
def plane (p : ℕ) : Axes (Fin 2) p := ⟨![.q,.s], 0, 1, rfl, rfl⟩

/-- The scaled independent variables `q,s,u`. -/
def scaled (p : ℕ) : Axes (Fin 3) p := ⟨![.q,.s,.u], 0, 1, rfl, rfl⟩

/-- All ratios are independent. The two unused plane labels and the final
gap label have no effect on any matrix character. -/
def equivariant (p : ℕ) : Axes (Dir p) p := ⟨id, .q, .s, rfl, rfl⟩

/-- The powers of `q` and `t` in each physical span and gap. The entries
at the plane labels are ignored. -/
abbrev Profile (p : ℕ) := HookVar p → ℕ

/-- Delete the two plane exponents to get the vector of slopes in (5). -/
def slopes (d : HookVar p → ℤ) (v : HookVar p) : ℤ :=
  if v = .q ∨ v = .t then 0 else d v

/-- A span or gap has the same `u` exponent as its physical `t` exponent. -/
def geometry (x y : Profile p) (v : HookVar p) : Dir p → ℕ
  | .q => x v
  | .s | .u => y v
  | .ratio w => if v = w then 1 else 0

/-- The universal variables on one axis. -/
def degree (x y : Profile p) (v : HookVar p) (j : Dir p) : ℕ :=
  if v = .q then (if j = .q ∨ j = .u then 1 else 0)
  else if v = .t then (if j = .s then 1 else 0)
  else geometry x y v j

/-- Exponent of `Q/S`. -/
def loopDegree : Dir p → ℤ
  | .q | .u => 1
  | .s => -1
  | .ratio _ => 0

variable (D : Axes σ p) (x y : Profile p)

/-- The actual chamber of the circular complex at the prescribed physical
spans and gaps. On each diagonal `Q L_i` and each gap `S W_i`, the extra
monomial is ordinary. -/
def chamber : Chamber σ p where
  delta := Finsupp.equivFunOnFinite.symm fun j => loopDegree (D.dir j)
  diag := fun i => Finsupp.equivFunOnFinite.symm fun j =>
    degree x y .q (D.dir j) + geometry x y (.span i) (D.dir j)
  gap := fun i => Finsupp.equivFunOnFinite.symm fun j =>
    degree x y .t (D.dir j) + geometry x y (.gap i) (D.dir j)
  diag_bound := by
    intro i j
    change loopDegree (D.dir j) ≤ ((degree x y .q (D.dir j) + geometry x y (.span i) (D.dir j) : ℕ) : ℤ)
    cases D.dir j <;> simp [loopDegree, degree]
  gap_bound := by
    intro i _ j
    change -loopDegree (D.dir j) ≤ ((degree x y .t (D.dir j) + geometry x y (.gap i) (D.dir j) : ℕ) : ℤ)
    cases D.dir j <;> simp [loopDegree, degree]
  pos := ⟨D.q, by change 0 < loopDegree (D.dir D.q); rw [D.hq]; simp [loopDegree]⟩
  neg := ⟨D.s, by change loopDegree (D.dir D.s) < 0; rw [D.hs]; simp [loopDegree]⟩

/-- The positive and negative parts of the loop exponent recover precisely
`Q` and `S`, leaving the requested span and gap exponents. -/
theorem chamber_degree (v : HookVar p) (j : σ) :
    (chamber D x y).exponent v j = degree x y v (D.dir j) := by
  cases v <;> cases h : D.dir j <;>
    simp [Chamber.exponent, chamber, degree, h, loopDegree, Finsupp.tsub_apply]

/-- Physical exponent of a matrix Laurent monomial after substituting
the span and gap powers along one axis. -/
def valAt (d : HookVar p → ℤ) (v : HookVar p) (x : Profile p) :=
  d v + ∑ i, (x i : ℤ) * slopes d i

/-- The dilation exponent on the scaled section is the exponent of `Q`
plus the extra `t` powers of the spans and gaps. -/
def matrixDegree (d : HookVar p → ℤ) : Dir p → ℤ
  | .q => valAt d .q x
  | .s => valAt d .t y
  | .u => valAt d .q y
  | .ratio w => slopes d w

/-- Evaluation of any Laurent shift in the scaled chamber. -/
theorem chamber_shift (d : HookVar p → ℤ) (j : σ) :
    (chamber D x y).integralWeight d j = matrixDegree x y d (D.dir j) := by
  have h (v : HookVar p) (a : Dir p) :
      (degree x y v a : ℤ) * d v =
        (if v = .q then (degree x y .q a : ℤ) * d .q else 0) +
        (if v = .t then (degree x y .t a : ℤ) * d .t else 0) +
        (geometry x y v a : ℤ) * slopes d v := by
    cases v <;> simp [degree, slopes]
  simp only [Chamber.integralWeight, chamber_degree]
  rw [sum_congr rfl (fun v _ => h v (D.dir j))]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  cases D.dir j <;> simp [matrixDegree, valAt, degree, geometry, ite_mul]

end SymFun.HookRibbon.Scaled
