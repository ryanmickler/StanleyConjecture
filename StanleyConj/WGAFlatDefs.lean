import StanleyConj.UnionChart
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Window germ note: statements (Lemma 4.1, Lemma 4.2 (ii), (iii) without completions)

This file defines local membership in a polynomial ring at a point, the local ring `LocQuot J p` of
a polynomial quotient and regular local rings. It states the three facts of §4 of the window germ
note that the proof of Proposition 6.1 (`prop:ideal`) uses: `LocalRegular` (Lemma 4.1, `lem:reg`),
`NzdTransfer` (Lemma 4.2 (iii)) and `ReducedTransfer` (Lemma 4.2 (ii)), the last two with the
proofs of Remark `rem:nocompl`, which avoid completions. It also states the geometric step
`DimLowerBound` of the proof of Lemma 4.1 and six lemmas of the Stacks Project, as `Prop`s. In
`WGAFlatStacks.lean`, Stacks 00NQ, 00KQ and 00TS (1) ⇒ (4) are proved. 00MG, 00TF and 033B are cited
`sorry` theorems. The proofs of `NzdTransfer` and `ReducedTransfer` are in `WGAFlatT1.lean`,
`WGAFlatT2.lean` and `WGAFlat.lean`. `LocalRegular` is proved from `DimLowerBound` in
`WGAFlatReg41.lean`, and `DimLowerBound` is proved in `WGADimLowerBound.lean`.

**Sources.**
* `stanley/hidden_structure_2/window_germ_algebraic.tex` (version of 8 December 2026), called
  "the note" in this file: §4, Lemma 4.1, Lemma 4.2 and Remark `rem:nocompl`. Its results are ours
  and unpublished.
* *The Stacks Project*, chapter "Commutative Algebra" (version ed88ff78, compiled 14 July 2026):
  Lemmas 10.106.3, 10.99.3, 10.140.2, 10.137.16, 10.163.7 and Proposition 10.60.9.

## The polynomial form of Lemma 4.2 (ii), (iii)

Proposition 6.1 works in the local ring `ℂ[𝔸]_p` of the affine space `𝔸` at the point `p`. A
polynomial `g` lies in the ideal that `J` generates in `ℂ[𝔸]_p` exactly when `h g ∈ J` for a
polynomial `h` with `h(p) ≠ 0`. This is `LocMem J p g`. In this language:

* Lemma 4.2 (iii), "every nonzerodivisor of `A` is a nonzerodivisor of `B`", applied to the
  polynomial `a` of the proof of Proposition 6.1, is `NzdTransfer`.
* Lemma 4.2 (ii), "if `A` is reduced, then `B` is reduced", applied as in Proposition 6.1
  (`f^N = 0` in `B`, hence `f = 0`), is `ReducedTransfer`.

The data. The variables of `𝔸` are split into two disjoint finite sets: `α`, the variables of `A`
(in the note `X`, `Y`, `z_2`), and `β`, the variables of `R_0` (in the note `z_1`, `P`, `Q`). So
`𝔸` has the variables `α ⊕ β`, and the point is `p = (a, b)`, `a : α → ℂ`, `b : β → ℂ`.

* `𝔧` is an ideal of `ℂ[α]` (the vanishing ideal of `𝒜_T`), and `A = ℂ[α]_a/𝔧`.
* `𝔠` is an ideal of `ℂ[β]` (in the note `𝔠_μ`, extended to the variables `P`, `Q`), and
  `R_0 = ℂ[β]_b/𝔠` is `LocQuot 𝔠 b`. The hypothesis on it is that it is a regular local ring
  (`IsRegularLocalRing`), which Lemma 4.1 provides (`LocalRegular`).
* `f : Fin r → ℂ[α ⊕ β]` are the polynomials `f_1, …, f_r` (the entries of the columns
  `c ∈ B^∂` of `ℰ`). Their images in `R_0 = C/𝔪_A C` are the polynomials `f_i(a, ·) ∈ ℂ[β]`
  (`substPt a (f i)`). The hypothesis "their classes in `𝔪_{R_0}/𝔪_{R_0}^2` are linearly
  independent" is, in polynomials, "if `Σ c_i f_i(a, ·) ∈ 𝔠 + 𝔪_b^2` for numbers `c_i`, then all
  `c_i = 0`", since `𝔪_{R_0}/𝔪_{R_0}^2 = 𝔪_b/(𝔪_b^2 + 𝔠)`.
* `𝔞 = 𝔧 ℂ[𝔸] + 𝔠 ℂ[𝔸] + (f_1, …, f_r)` is `sumIdeal 𝔧 𝔠 f`, and `B = ℂ[𝔸]_p/𝔞`.

The hypothesis `f_i ∈ 𝔪_C` of Lemma 4.2 (that is `f_i(p) = 0`), and `a ∈ 𝒜_T` (that is
`𝔧 ⊆ 𝔪_a`), are not assumed: if either fails, `𝔞` contains a polynomial that does not vanish at
`p`, and the conclusions hold for every polynomial.
-/

open MvPolynomial

namespace UnionCorr

namespace WGA

noncomputable section

/-! ## Points, local rings, local membership -/

/-- The maximal ideal `𝔪_p` of the point `p` of the affine space with coordinates `σ`: the
polynomials that vanish at `p`. -/
def ptIdeal {σ : Type*} (p : σ → ℂ) : Ideal (MvPolynomial σ ℂ) :=
  RingHom.ker (eval p)

/-- A polynomial lies in `𝔪_p` exactly when its value at `p` is `0`. -/
theorem mem_ptIdeal {σ : Type*} {p : σ → ℂ} {g : MvPolynomial σ ℂ} :
    g ∈ ptIdeal p ↔ eval p g = 0 :=
  RingHom.mem_ker

instance ptIdeal.isMaximal {σ : Type*} (p : σ → ℂ) : (ptIdeal p).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c => ⟨C c, eval_C c⟩

/-- **Local membership.** `g` lies in the ideal that `J` generates in the local ring `ℂ[σ]_p` of
the affine space at `p`: there is a polynomial `h` with `h(p) ≠ 0` and `h g ∈ J`. -/
def LocMem {σ : Type*} (J : Ideal (MvPolynomial σ ℂ)) (p : σ → ℂ) (g : MvPolynomial σ ℂ) :
    Prop :=
  ∃ h : MvPolynomial σ ℂ, eval p h ≠ 0 ∧ h * g ∈ J

/-- **The local ring at `p` of the subscheme defined by `J`**: `ℂ[σ]_p/J ℂ[σ]_p`, the quotient of
the localization of the polynomial ring at `𝔪_p` by the ideal that `J` generates there. This is
the form `𝒪_μ = ℂ[𝔸_μ]_0/𝔠_μ` of Lemma 4.1 of the note. It is the zero ring when `J ⊄ 𝔪_p`. -/
abbrev LocQuot {σ : Type*} (J : Ideal (MvPolynomial σ ℂ)) (p : σ → ℂ) : Type _ :=
  Localization.AtPrime (ptIdeal p) ⧸
    (J.map (algebraMap (MvPolynomial σ ℂ) (Localization.AtPrime (ptIdeal p))) :
      Ideal (Localization.AtPrime (ptIdeal p)))

/-- **Regular local ring.** A Noetherian local ring `R` whose cotangent space `𝔪/𝔪^2`, a vector
space over the residue field `κ = R/𝔪`, has dimension equal to the Krull dimension of `R`.

The Stacks Project (Definition 10.60.10,
tag 00KU, version ed88ff78) calls a Noetherian local ring of dimension `d` regular if `𝔪` is
generated by `d` elements. The two definitions agree: by Nakayama's lemma (Lemma 10.20.1, tag
00DV) the least number of generators of `𝔪` is `dim_κ 𝔪/𝔪^2`, and `dim R ≤ dim_κ 𝔪/𝔪^2` (the
paragraph before tag 00KU). The direction used here, from this definition to the Stacks form, is
proved from Nakayama's lemma in `WGAFlatReg.lean` (`exists_span_append`).

The local ring structure is part of the statement (`∃ _ : IsLocalRing R`), so that the definition
applies to rings such as `LocQuot J p`, which are local exactly when `J ⊆ 𝔪_p`. -/
def IsRegularLocalRing (R : Type*) [CommRing R] : Prop :=
  IsNoetherianRing R ∧ ∃ _ : IsLocalRing R,
    (Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) : WithBot ℕ∞) =
      ringKrullDim R

/-! ## The data of Lemma 4.2 in polynomials -/

section Data

variable {α β : Type*}

/-- The substitution `g ↦ g(a, ·)`: a polynomial in the variables `α ⊕ β` goes to the polynomial
in the variables `β` obtained by putting `x_i = a_i` for the variables `i ∈ α`. It is the map
`C → C/𝔪_A C = R_0` of Lemma 4.2 of the note, written on polynomials. -/
def substPt (a : α → ℂ) : MvPolynomial (α ⊕ β) ℂ →ₐ[ℂ] MvPolynomial β ℂ :=
  aeval (Sum.elim (fun i => C (a i)) X)

/-- **The ideal `𝔞`** of Proposition 6.1 (Definition 2.2 of the note) in general form:
`𝔧 ℂ[α ⊕ β] + 𝔠 ℂ[α ⊕ β] + (f_1, …, f_r)`, for `𝔧` an ideal in the variables `α`, `𝔠` an
ideal in the variables `β`, and polynomials `f_i` in all variables. -/
def sumIdeal (𝔧 : Ideal (MvPolynomial α ℂ)) (𝔠 : Ideal (MvPolynomial β ℂ)) {r : ℕ}
    (f : Fin r → MvPolynomial (α ⊕ β) ℂ) : Ideal (MvPolynomial (α ⊕ β) ℂ) :=
  𝔧.map (rename Sum.inl) ⊔ 𝔠.map (rename Sum.inr) ⊔ Ideal.span (Set.range f)

/-- The linear parts of `f_1(a, ·), …, f_r(a, ·)` are linearly independent in
`𝔪_{R_0}/𝔪_{R_0}^2 = 𝔪_b/(𝔪_b^2 + 𝔠)`: a combination `Σ c_i f_i(a, ·)` with numbers `c_i` that
lies in `𝔠 + 𝔪_b^2` has all `c_i = 0`. -/
def LinIndepMod (𝔠 : Ideal (MvPolynomial β ℂ)) (b : β → ℂ) {r : ℕ}
    (g : Fin r → MvPolynomial β ℂ) : Prop :=
  ∀ c : Fin r → ℂ, ∑ i, c i • g i ∈ 𝔠 ⊔ ptIdeal b ^ 2 → c = 0

end Data

/-! ## The three statements -/

/-- **Lemma 4.2 (iii) in the form used by Proposition 6.1** (`window_germ_algebraic.tex`, Lemma
`lem:formal` (iii) and Remark `rem:nocompl`; used in the proof of `prop:ideal`, "It is a
nonzerodivisor of the reduced ring `A`, hence of `B` by Lemma 4.2 (iii)").

Setting: `𝔧` an ideal of `ℂ[α]`, `𝔠` an ideal of `ℂ[β]`, `f_1, …, f_r ∈ ℂ[α ⊕ β]`, the point
`p = (a, b)`. Hypotheses: `R_0 = ℂ[β]_b/𝔠` is a regular local ring, and the classes of the
`f_i(a, ·)` in `𝔪_{R_0}/𝔪_{R_0}^2` are linearly independent. Let `u ∈ ℂ[α]` be a nonzerodivisor
of `A = ℂ[α]_a/𝔧`, in the form: `u g ∈ 𝔧 ℂ[α]_a` implies `g ∈ 𝔧 ℂ[α]_a`, for polynomials `g`.
Then `u` is a nonzerodivisor of `B = ℂ[α ⊕ β]_p/𝔞`: `u g ∈ 𝔞 ℂ[α ⊕ β]_p` implies
`g ∈ 𝔞 ℂ[α ⊕ β]_p`, for polynomials `g ∈ ℂ[α ⊕ β]`. -/
def NzdTransfer : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] (𝔧 : Ideal (MvPolynomial α ℂ))
    (𝔠 : Ideal (MvPolynomial β ℂ)) (r : ℕ) (f : Fin r → MvPolynomial (α ⊕ β) ℂ)
    (a : α → ℂ) (b : β → ℂ),
    IsRegularLocalRing (LocQuot 𝔠 b) →
    LinIndepMod 𝔠 b (fun i => substPt a (f i)) →
    ∀ u : MvPolynomial α ℂ, (∀ g, LocMem 𝔧 a (u * g) → LocMem 𝔧 a g) →
      ∀ g : MvPolynomial (α ⊕ β) ℂ,
        LocMem (sumIdeal 𝔧 𝔠 f) (Sum.elim a b) (rename Sum.inl u * g) →
          LocMem (sumIdeal 𝔧 𝔠 f) (Sum.elim a b) g

/-- **Lemma 4.2 (ii) in the form used by Proposition 6.1** (`window_germ_algebraic.tex`, Lemma
`lem:formal` (ii) and Remark `rem:nocompl`; used at the end of the proof of `prop:ideal`, "hence
`f^N = 0`, and `f = 0` in `B` because `B` is reduced").

Setting and hypotheses on `𝔠`, `f` as in `NzdTransfer`. If `𝔧` is a radical ideal (so that
`ℂ[α]/𝔧`, and hence `A`, is reduced), then `B = ℂ[α ⊕ β]_p/𝔞` is reduced: `g^N ∈ 𝔞 ℂ[α ⊕ β]_p`
implies `g ∈ 𝔞 ℂ[α ⊕ β]_p`. -/
def ReducedTransfer : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] (𝔧 : Ideal (MvPolynomial α ℂ))
    (𝔠 : Ideal (MvPolynomial β ℂ)) (r : ℕ) (f : Fin r → MvPolynomial (α ⊕ β) ℂ)
    (a : α → ℂ) (b : β → ℂ),
    IsRegularLocalRing (LocQuot 𝔠 b) →
    LinIndepMod 𝔠 b (fun i => substPt a (f i)) →
    𝔧.IsRadical →
      ∀ (g : MvPolynomial (α ⊕ β) ℂ) (N : ℕ),
        LocMem (sumIdeal 𝔧 𝔠 f) (Sum.elim a b) (g ^ N) →
          LocMem (sumIdeal 𝔧 𝔠 f) (Sum.elim a b) g

/-- **Lemma 4.1 in the form used by Proposition 6.1** (`window_germ_algebraic.tex`, Lemma
`lem:reg`: "The local ring `𝒪_μ := ℂ[𝔸_μ]_0/𝔠_μ` of the scheme defined by `𝔠_μ` at `0` is regular
of dimension `2m`, and its cotangent space is the dual of `T`").

Proposition 6.1 applies Lemma 4.2 with `R_0` the local ring of `ℂ[𝔸_μ × 𝔸_PQ]/𝔠_μ` at
`(0, P_T, Q_T)`: the ideal `𝔠_μ` (`chartIdeal μ`) extended by further free variables (`γ`, the
coordinates of `𝔸_PQ`), at a point `(0, c)`. The note says "By Lemma 4.1 it is regular". So the
statement here has the free variables: `ℂ[ChartVar μ ⊕ γ]_{(0,c)}/𝔠_μ` is a regular local ring of
dimension `2|μ| + |γ|`. The case `γ = ∅` is the note's statement on regularity and dimension. The
cotangent space is not part of this statement: in Proposition 6.1 it enters only through the
independence hypothesis `LinIndepMod` of `NzdTransfer` and `ReducedTransfer`, which is a statement
on polynomials. -/
def LocalRegular : Prop :=
  ∀ (μ : YoungDiagram) (γ : Type) [Fintype γ] (c : γ → ℂ),
    IsRegularLocalRing
        (LocQuot ((chartIdeal μ).map (rename (Sum.inl : ChartVar μ → ChartVar μ ⊕ γ)))
          (Sum.elim 0 c)) ∧
      ringKrullDim
          (LocQuot ((chartIdeal μ).map (rename (Sum.inl : ChartVar μ → ChartVar μ ⊕ γ)))
            (Sum.elim 0 c)) =
        ((2 * μ.size + Fintype.card γ : ℕ) : WithBot ℕ∞)

/-- **The lower bound on the dimension in the proof of Lemma 4.1** (`window_germ_algebraic.tex`,
proof of `lem:reg`: "So it suffices that `U_μ` has dimension at least `2m` at `0`"), in the form
with free variables of `LocalRegular`: the Krull dimension of `ℂ[ChartVar μ ⊕ γ]_{(0,c)}/𝔠_μ` is
at least `2|μ| + |γ|`.

The note proves this geometrically: the map from the open set `Ω_μ ⊂ (ℂ^2)^m` of `m`-tuples of
points at which the `m_b` are independent to the chart `U_μ` has finite fibres, so the closure of
its image is irreducible of dimension `2m`, and it contains `0` by a scaling argument. The Lean
proof (`dimLowerBound_proved`, `WGADimLowerBound.lean`, recorded as `dimLowerBound` in
`WGADimCited.lean`) replaces these geometric steps by algebra, and
`localRegular_of_dimLowerBound` (`WGAFlatReg41.lean`) proves `LocalRegular` from it. -/
def DimLowerBound : Prop :=
  ∀ (μ : YoungDiagram) (γ : Type) [Fintype γ] (c : γ → ℂ),
    ((2 * μ.size + Fintype.card γ : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim
        (LocQuot ((chartIdeal μ).map (rename (Sum.inl : ChartVar μ → ChartVar μ ⊕ γ)))
          (Sum.elim 0 c))

/-! ## The cited lemmas of the Stacks Project (version ed88ff78, 14 July 2026)

Each is available from `WGAFlatStacks.lean` (00NQ, 00KQ and 00TS proved, the other three admitted),
whose docstring gives the tag, the number, the statement as printed and the translation into the
Lean form. The docstrings here give the Lean form and its difference from the printed statement.

Conventions of the Lean forms. A Stacks regular local ring of dimension `d` (Definition 10.60.10,
tag 00KU) is written out: a Noetherian local ring with elements `x_1, …, x_d` generating `𝔪` and
`ringKrullDim R = d`. A regular sequence `f_1, …, f_c` on a ring `S` (Definition 10.68.1, tag
00LF) is written out, as the statement that `f_i` is a nonzerodivisor modulo
`(f_1, …, f_{i-1})`; the elements are indexed by `Fin c`, and `(f_1, …, f_{i-1})` is
`Ideal.span (f '' {j | j < i})`. -/

/-- Stacks Project, Lemma 10.106.3 (tag 00NQ), Lean form: in a Noetherian local ring `R` whose
maximal ideal is generated by `x_1, …, x_d` with `d = dim R`, each `x_i` is a nonzerodivisor modulo
`(x_1, …, x_{i-1})`, and `R/(x_1, …, x_c)` has dimension `d - c` for `c ≤ d`. The printed lemma
also states that each `R/(x_1, …, x_c)` is a regular local ring and that `R` is Cohen–Macaulay. -/
def stacks_00nq_lem_regular_system_of_parameters_regular_sequence : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (d : ℕ) (x : Fin d → R),
    Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R → ringKrullDim R = d →
      (∀ (i : Fin d) (y : R), x i * y ∈ Ideal.span (x '' {j | j < i}) →
          y ∈ Ideal.span (x '' {j | j < i})) ∧
        ∀ c : ℕ, c ≤ d →
          ringKrullDim (R ⧸ Ideal.span (x '' {j | (j : ℕ) < c})) = ((d - c : ℕ) : WithBot ℕ∞)

/-- Stacks Project, Lemma 10.99.3 (tag 00MG), Lean form: let `R → S` be a flat local homomorphism
of Noetherian local rings and `f_1, …, f_c ∈ 𝔪_S` elements whose images in `S/𝔪_R S` form a regular
sequence. Then `S/(f_1, …, f_c)` is flat over `R`. The printed lemma has `f_i ∈ S` arbitrary, and
also concludes that `f_1, …, f_c` is a regular sequence in `S` and that `S/(f_1, …, f_i)` is flat
for every `i`. -/
def stacks_00mg_lem_flat_quotient_regular_sequence : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] [Module.Flat R S]
    (c : ℕ) (f : Fin c → S),
    (∀ i, f i ∈ IsLocalRing.maximalIdeal S) →
    (∀ (i : Fin c) (y : S),
        f i * y ∈ (IsLocalRing.maximalIdeal R).map (algebraMap R S) ⊔ Ideal.span (f '' {j | j < i}) →
          y ∈ (IsLocalRing.maximalIdeal R).map (algebraMap R S) ⊔ Ideal.span (f '' {j | j < i})) →
      Module.Flat R (S ⧸ Ideal.span (Set.range f))

/-- Stacks Project, Lemma 10.140.2 (tag 00TS), (1) ⟹ (4), Lean form: let `k` be an algebraically
closed field, `S` a finite type `k`-algebra and `𝔪` a maximal ideal of `S` such that `S_𝔪` is a
regular local ring. Then there is `g ∈ S`, `g ∉ 𝔪`, with `S_g` smooth over `k`. The printed lemma
is the equivalence of four conditions, of which only this implication is stated. -/
def stacks_00ts_lem_part_1_imp_4_smooth_principal_open_of_regular_local : Prop :=
  ∀ (k S : Type) [Field k] [IsAlgClosed k] [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
    (m : Ideal S) [m.IsMaximal] (d : ℕ) (x : Fin d → Localization.AtPrime m),
    Ideal.span (Set.range x) = IsLocalRing.maximalIdeal (Localization.AtPrime m) →
    ringKrullDim (Localization.AtPrime m) = d →
      ∃ g : S, g ∉ m ∧ Algebra.Smooth k (Localization.Away g)

/-- Stacks Project, Lemma 10.137.16 (tag 00TF), Lean form for a prime `q` of `S` lying over a
maximal ideal `𝔭` of `R`: if `R → S` is of finite presentation, `S_q` is flat over `R`, and the
fibre `S/𝔭S` is smooth over `R/𝔭` at the prime `q/𝔭S`, then `R → S` is smooth at `q`. The printed
lemma is for a prime `𝔭` of `R` and asks that `R → S_g` be of finite presentation for some
`g ∉ q`. -/
def stacks_00tf_lem_smooth_at_prime_of_flat_and_smooth_fibre : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra.FinitePresentation R S]
    (q : Ideal S) [q.IsPrime],
    (q.comap (algebraMap R S)).IsMaximal →
    Module.Flat R (Localization.AtPrime q) →
    (∃ g : S ⧸ (q.comap (algebraMap R S)).map (algebraMap R S),
        g ∉ q.map (Ideal.Quotient.mk ((q.comap (algebraMap R S)).map (algebraMap R S))) ∧
          Algebra.Smooth (R ⧸ q.comap (algebraMap R S)) (Localization.Away g)) →
      ∃ g : S, g ∉ q ∧ Algebra.Smooth R (Localization.Away g)

/-- Stacks Project, Proposition 10.60.9 (tag 00KQ), the consequence used for Lemma 4.1, Lean form:
if the maximal ideal of a Noetherian local ring `R` is generated by `n` elements, then
`dim R ≤ n`. The printed proposition is the equivalence of three descriptions of `dim R = d`. -/
def stacks_00kq_prop_dim_le_generators_maximal_ideal : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (n : ℕ) (x : Fin n → R),
    Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R → ringKrullDim R ≤ n

/-- Stacks Project, Lemma 10.163.7 (tag 033B), Lean form: a smooth algebra over a reduced ring is
reduced. This is the printed statement, with Mathlib's `Algebra.Smooth`. -/
def stacks_033b_lem_smooth_over_reduced_is_reduced : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S],
    Algebra.Smooth R S → IsReduced R → IsReduced S

end

end WGA

end UnionCorr
