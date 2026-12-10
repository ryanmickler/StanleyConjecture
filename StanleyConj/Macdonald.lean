import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.CharP.Algebra
import StanleyConj.Schur

/-!
# Macdonald symmetric functions

This file defines the objects of Macdonald's theory that the library uses, over a field `F` with
parameters `q, t ∈ F`: the scalar product, the characterization of `P_λ`, the hooks, the integral
form `J_λ` and the quantity `g_T`. Existence and uniqueness of `P_λ` over `ℚ(q,t)` are in
`MacdonaldExists.lean` and `MacdonaldUnique.lean`.

**Sources.**
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995): VI (1.5), (4.7),
  (8.1), (8.3), (8.7).
* `staircase.tex` (`stanley/hidden_structure_2/`, version of 5 December 2026), ours and
  unpublished: Definition 2.1 (the hooks), Definition 2.2 (`g_T`).
* H. Ben Dali and M. D'Adderio, arXiv:2404.03904v2: §5.1 and Conjecture 3.

For a field `F` and `q, t ∈ F`:

* `macForm q t` is the scalar product
  `⟨p_ρ, p_σ⟩_{q,t} = δ_{ρσ} z_ρ Π_i (1 - q^{ρ_i}) / (1 - t^{ρ_i})` (Macdonald VI (1.5)).
* `IsMacdonaldP q t P` says that `P` satisfies (a) and (b) of Macdonald VI (4.7).
* `macUpper q t λ c = 1 - q^{a(c)+1} t^{l(c)}` and `macLower q t λ c = 1 - q^{a(c)} t^{l(c)+1}`
  are the Macdonald hooks `h^U`, `h^L` of staircase.tex, Definition 2.1.
* `macJ q t P λ = c_λ(q,t) P λ` with `c_λ(q,t) = Π_{c ∈ λ} (1 - q^{a(c)} t^{l(c)+1})`,
  the integral form (Macdonald VI (8.1), (8.3)).
* `macPair q t P μ ν λ = ⟨J_μ J_ν, J_λ⟩_{q,t}`, written `g_T` in staircase.tex.
* `bddJ q t P λ = J_λ / (1 - t)^{|λ|}`, the normalization `𝔍_λ` of Ben Dali and D'Adderio
  (arXiv:2404.03904 v2, §5.1).

The parameter field of the conjectures is `ℚ(q,t)`, the fraction field of `ℚ[q,t]`.
-/

open MvPolynomial

noncomputable section

namespace SymFun

variable {F : Type*} [Field F]

/-- The weight `z_ρ Π_k ((1 - q^k) / (1 - t^k))^{ρ(k)}` of the Macdonald scalar product. -/
def macWeight (q t : F) (ρ : PowType) : F :=
  (ρ.zee : F) * ρ.prod fun k m => ((1 - q ^ (k : ℕ)) / (1 - t ^ (k : ℕ))) ^ m

/-- The Macdonald scalar product (Macdonald VI (1.5)). -/
def macForm (q t : F) (f g : SymFun F) : F := diagForm (macWeight q t) f g

/-- `P` is the family of Macdonald symmetric functions `P_λ(q,t)`: Macdonald VI (4.7). -/
def IsMacdonaldP (q t : F) (P : YoungDiagram → SymFun F) : Prop :=
  IsOrthoTriangular (macForm q t) P

/-- The upper Macdonald hook `h^U_λ(c) = 1 - q^{a(c)+1} t^{l(c)}`. -/
def macUpper (q t : F) (lam : YoungDiagram) (c : ℕ × ℕ) : F :=
  1 - q ^ (lam.arm c + 1) * t ^ lam.leg c

/-- The lower Macdonald hook `h^L_λ(c) = 1 - q^{a(c)} t^{l(c)+1}`. -/
def macLower (q t : F) (lam : YoungDiagram) (c : ℕ × ℕ) : F :=
  1 - q ^ lam.arm c * t ^ (lam.leg c + 1)

/-- `c_λ(q,t) = Π_{c ∈ λ} (1 - q^{a(c)} t^{l(c)+1})` (Macdonald VI (8.1)). -/
def macC (q t : F) (lam : YoungDiagram) : F := ∏ c ∈ lam.cells, macLower q t lam c

/-- `j_λ(q,t) = Π_{c ∈ λ} h^U_λ(c) h^L_λ(c)`, which equals `⟨J_λ, J_λ⟩_{q,t}`
(Macdonald VI (8.7)). -/
def macNorm (q t : F) (lam : YoungDiagram) : F :=
  ∏ c ∈ lam.cells, macUpper q t lam c * macLower q t lam c

/-- The integral form `J_λ = c_λ(q,t) P_λ` (Macdonald VI (8.3)). -/
def macJ (q t : F) (P : YoungDiagram → SymFun F) (lam : YoungDiagram) : SymFun F :=
  macC q t lam • P lam

/-- `⟨J_μ J_ν, J_λ⟩_{q,t}`, which is `g^λ_{μν}(q,t) j_λ(q,t)`; `g_T` of staircase.tex. -/
def macPair (q t : F) (P : YoungDiagram → SymFun F) (μ ν lam : YoungDiagram) : F :=
  macForm q t (macJ q t P μ * macJ q t P ν) (macJ q t P lam)

/-- The normalization `𝔍_λ = J_λ / (1 - t)^{|λ|}` of Ben Dali and D'Adderio (arXiv:2404.03904v2,
§5.1). -/
def bddJ (q t : F) (P : YoungDiagram → SymFun F) (lam : YoungDiagram) : SymFun F :=
  ((1 - t) ^ lam.size)⁻¹ • macJ q t P lam

/-- `⟨𝔍_λ 𝔍_μ, 𝔍_ν⟩_{q,t}`, the quantity of Ben Dali–D'Adderio, Conjecture 3. -/
def bddPair (q t : F) (P : YoungDiagram → SymFun F) (lam μ ν : YoungDiagram) : F :=
  macForm q t (bddJ q t P lam * bddJ q t P μ) (bddJ q t P ν)

end SymFun

/-- The field `ℚ(q,t)`, the fraction field of `ℚ[q,t] = MvPolynomial (Fin 2) ℚ`. -/
abbrev QQt : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

/-- The parameter `q ∈ ℚ(q,t)`. -/
def macQ : QQt := algebraMap (MvPolynomial (Fin 2) ℚ) QQt (X 0)

/-- The parameter `t ∈ ℚ(q,t)`. -/
def macT : QQt := algebraMap (MvPolynomial (Fin 2) ℚ) QQt (X 1)

/-- `α = (1 - q) / (1 - t)`, the parameter of the change of variables `q = 1 + γ α`, `t = 1 + γ`
of Ben Dali–D'Adderio (arXiv:2404.03904v2, §5.1). -/
def bddAlpha : QQt := (1 - macQ) / (1 - macT)

/-- `γ = t - 1`, the parameter of the change of variables `q = 1 + γ α`, `t = 1 + γ` of
Ben Dali–D'Adderio (arXiv:2404.03904v2, §5.1). -/
def bddGamma : QQt := macT - 1

instance : CharZero QQt :=
  charZero_of_injective_ringHom (f := (algebraMap (MvPolynomial (Fin 2) ℚ) QQt).comp C)
    ((IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt).comp (C_injective (Fin 2) ℚ))
