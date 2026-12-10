import Mathlib.FieldTheory.RatFunc.AsPolynomial
import StanleyConj.Schur

/-!
# Jack symmetric functions

For a field `F` and `α ∈ F`:

* `jackForm α` is the scalar product `⟨p_ρ, p_σ⟩_α = δ_{ρσ} z_ρ α^{ℓ(ρ)}`
  (Macdonald VI (10.1), Stanley (1989) (3)).
* `IsJackP α P` says that `P` satisfies Macdonald VI (10.13) and (10.14): `P λ` is `m_λ` plus
  a combination of `m_μ` with `μ < λ` in dominance order, and the `P λ` are pairwise orthogonal.
* `jackUpper α λ c = l(c) + (a(c) + 1) α` and `jackLower α λ c = l(c) + 1 + a(c) α` are the
  upper and lower hooks (Stanley (1989) §5; staircase.tex, Definition 2.1).
* `jackJ α P λ = c_λ(α) P λ` with `c_λ(α) = Π_{c ∈ λ} (a(c) α + l(c) + 1)`, the integral form
  (Macdonald VI (10.21), (10.22)).
* `jackPair α P μ ν λ = ⟨J_μ J_ν, J_λ⟩_α`, the quantity of Stanley's Conjectures 8.3 and 8.5.
  In staircase.tex and wall_factorization_2.tex it is written `g_T` for `T = (μ, ν; λ)`.

The parameter field of the conjectures is `RatFunc ℚ = ℚ(α)`, with `α = RatFunc.X`.

**Sources.**
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), Chapter VI: (10.1),
  p. 376, (10.13), (10.14), p. 379, (10.16), p. 380, (10.21), (10.22), p. 381.
* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77 (1989),
  76–115: (3), p. 77, and §5.
* `staircase.tex` (file of 5 December 2026), Definitions 2.1 and 2.2, which are ours and
  unpublished.
-/

open MvPolynomial

noncomputable section

namespace SymFun

variable {F : Type*} [Field F]

/-- The weight `z_ρ α^{ℓ(ρ)}` of the Jack scalar product. -/
def jackWeight (α : F) (ρ : PowType) : F := (ρ.zee : F) * α ^ ρ.length

/-- The Jack scalar product `⟨p_ρ, p_σ⟩_α = δ_{ρσ} z_ρ α^{ℓ(ρ)}` (Macdonald VI (10.1)). -/
def jackForm (α : F) (f g : SymFun F) : F := diagForm (jackWeight α) f g

/-- `P` is the family of Jack symmetric functions `P_λ^{(α)}`: Macdonald VI (10.13), (10.14). -/
def IsJackP (α : F) (P : YoungDiagram → SymFun F) : Prop :=
  IsOrthoTriangular (jackForm α) P

/-- The upper hook `h^*_λ(c) = l_λ(c) + (a_λ(c) + 1) α`. -/
def jackUpper (α : F) (lam : YoungDiagram) (c : ℕ × ℕ) : F :=
  (lam.leg c : F) + ((lam.arm c : F) + 1) * α

/-- The lower hook `h_*^λ(c) = l_λ(c) + 1 + a_λ(c) α`. -/
def jackLower (α : F) (lam : YoungDiagram) (c : ℕ × ℕ) : F :=
  (lam.leg c : F) + 1 + (lam.arm c : F) * α

/-- `c_λ(α) = Π_{c ∈ λ} (a(c) α + l(c) + 1)`, the product of the lower hooks
(Macdonald VI (10.21)). -/
def jackC (α : F) (lam : YoungDiagram) : F := ∏ c ∈ lam.cells, jackLower α lam c

/-- `j_λ(α) = Π_{c ∈ λ} h^*_λ(c) h_*^λ(c)`, which equals `⟨J_λ, J_λ⟩_α`
(Macdonald VI (10.16), (10.22)). -/
def jackNorm (α : F) (lam : YoungDiagram) : F :=
  ∏ c ∈ lam.cells, jackUpper α lam c * jackLower α lam c

/-- The integral form `J_λ = c_λ(α) P_λ` (Macdonald VI (10.22)). -/
def jackJ (α : F) (P : YoungDiagram → SymFun F) (lam : YoungDiagram) : SymFun F :=
  jackC α lam • P lam

/-- `⟨J_μ J_ν, J_λ⟩_α`. For the Jack family this is `g^λ_{μν}(α) j_λ(α)`, where
`J_μ J_ν = Σ_λ g^λ_{μν} J_λ`; this is `g_T` of staircase.tex, Definition 2.2. -/
def jackPair (α : F) (P : YoungDiagram → SymFun F) (μ ν lam : YoungDiagram) : F :=
  jackForm α (jackJ α P μ * jackJ α P ν) (jackJ α P lam)

end SymFun

/-- The parameter `α` of the Jack conjectures, the variable of `ℚ(α) = RatFunc ℚ`. -/
abbrev jackAlpha : RatFunc ℚ := RatFunc.X

/- Existence and uniqueness of the Jack symmetric functions over `ℚ(α)`,
`SymFun.macdonald1995_vi_sec_10_jack_exists_unique`, is proved in `JackLimitMain.lean`: existence as the Jack limit of
Macdonald's `P_λ(q, t)`, uniqueness as `JackLimit.jackP_unique`. -/

/- The Jack norm formula `SymFun.jackForm_jackJ_self` (Macdonald VI (10.16), (10.21), (10.22)) is
proved in `JackLimitMain.lean`, as the residue of Macdonald's norm formula at the Jack limit. -/
