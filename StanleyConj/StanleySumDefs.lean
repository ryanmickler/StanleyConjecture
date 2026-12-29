import StanleyConj.UnionFKProofs

/-!
# Stanley sums from degenerations of the tangent cone: definitions and statements

This file gives the definitions and statements for the proof of Conjecture 1.7 ("General Structure")
of R. Mickler, *The Stanley conjecture revisited* (arXiv:2401.01582v3), without its weight
condition. The proof uses two statements, `StanleyDegeneration` (Theorem 1.2 (i)–(ii) of the note
below) and `JackAtOne` (the value of the Jack coefficient at `α = 1`). `StanleySumCor.lean` takes
them as hypotheses. `StanleySumDegeneration.lean` proves the first and `StanleySumJackAtOne.lean`
the second.

**Sources.**
* `stanley_sums_note.tex` (`stanley/hidden_structure_2/`, version of 8 December 2026; Theorem 1.2
  and Corollary 1.3 refereed, Section 5 not refereed), ours and unpublished.
* D. Maulik, A. Okounkov, *Quantum groups and quantum cohomology*, arXiv:1211.1287v3,
  Lemma 3.4.3: for a Lagrangian conical subvariety of `V ⊕ V^∨` invariant under a torus acting
  diagonally on `V`, the residue of its class at the origin is an integer multiple of the product
  of the characters. Their proof degenerates by the maximal torus of `Sp(2n) × ℂ^×`, the torus of
  Definition 1.1 of the note.
* C. Stroppel, T. Wehrhan, *Existence and orthogonality of stable envelopes for bow varieties*,
  arXiv:2312.03144v1, Proposition 7.5 (the tangent cone class at an isolated fixed point is
  `Σ m_i [H_i]` over Lagrangian coordinate subspaces, `m_i ≥ 0`), Lemma 7.6 (the successive
  degeneration), Lemma 7.7, and Proposition 7.4 (the tangent cone of a Lagrangian subvariety is
  Lagrangian).

Both papers assume that the torus preserves the form. Here the torus `𝕋` multiplies the form by
the character `β`. These are the references of the paragraph "Earlier results" after Theorem 1.2 of
the note.

**Conventions of the library.** A Stanley diagram (`StanleyDiagram.lean`) is a state `U`/`L` for
each cell of `μ`, `ν`, `λ`. `value h D = Π_{μ⊔ν} h^{D_b} · Π_λ h^{flip D_b}` is `j_λ` times the
paper's evaluation `[D]` (with the hooks of `λ` in the denominator), and
`jackPair = ⟨J_μ J_ν, J_λ⟩_α = g^λ_{μν} j_λ`. So `Σ_D c_D value D = jackPair` is the paper's
`[S] = g^λ_{μν}`, and `weight D = #L(μ) + #L(ν) - #L(λ)` is the paper's `|D|`. Conjecture 1.7 with
`|S| = 0` is `mickler_2401_01582v3_conj_1_7_general_structure_jack` (`Conjectures.lean`).

**Definitions.** `Box` (the `2N` cells of `μ`, `ν`, `λ`), `boxAL` (arm, leg), `boxU`, `boxL`
(`U_b = (a+1) ε₁ - l ε₂`, `L_b = a ε₁ - (l+1) ε₂`), `diagOf A` (the diagram `D(A)` of a set `A` of
boxes), `kappaSpec` (the restriction to the plane `κ = β + 2σ = 0`), `ellB` (`ℓ_b`).

**The two inputs.** `StanleyDegeneration` (Theorem 1.2 (i)–(ii): `[TC_T]` is
`Σ_A c_A Π_{b∈A} (U_b + σ) Π_{b∉A} (-L_b + σ)` with `c_A ∈ ℕ`, in the grading by `𝕋` and the
scalings) and `JackAtOne` (paper eq. (3): at `α = 1` the Jack coefficient is `c^λ_{μν}` times the
hook lengths). The theorems `stanleyDegeneration_holds` and `jackAtOne_holds` prove them.

**Statements proved** in `StanleySumDict.lean` and `StanleySumCor.lean`: `DictValue`,
`DictWeight`, `WeightCorrection` (Prop. 5.4), `jack_stanley_sum_with_sign_rule_exists` (Cor. 1.3
with the sign rule), and `KappaZeroClass` (Prop. 1.5 (ii)).
-/

open MvPolynomial SymFun StanleyDiagram

namespace UnionCorr

noncomputable section

namespace StanleySum

/-! ## Boxes and the diagrams `D(A)` -/

/-- The boxes of a triple: the cells of `μ`, of `ν` and of `λ`. -/
abbrev Box (μ ν lam : YoungDiagram) := μ.cells ⊕ ν.cells ⊕ lam.cells

instance (μ ν lam : YoungDiagram) : Fintype (Box μ ν lam) := by unfold Box; infer_instance

instance (μ ν lam : YoungDiagram) : DecidableEq (Box μ ν lam) := by unfold Box; infer_instance

/-- Arm and leg of a box in its own partition. -/
def boxAL {μ ν lam : YoungDiagram} : Box μ ν lam → ℕ × ℕ
  | .inl c => (μ.arm c, μ.leg c)
  | .inr (.inl c) => (ν.arm c, ν.leg c)
  | .inr (.inr c) => (lam.arm c, lam.leg c)

/-- `U_b = (a+1) ε₁ - l ε₂`. -/
def boxU {μ ν lam : YoungDiagram} (b : Box μ ν lam) : TBasis →₀ ℤ :=
  wt2 ((boxAL b).1 + 1) (-((boxAL b).2 : ℤ))

/-- `L_b = a ε₁ - (l+1) ε₂`. -/
def boxL {μ ν lam : YoungDiagram} (b : Box μ ν lam) : TBasis →₀ ℤ :=
  wt2 (boxAL b).1 (-((boxAL b).2 : ℤ) - 1)

/-- `D(A)`: `U` on the boxes of `μ`, `ν` in `A` and `L` on the others; the opposite on `λ`. -/
def diagOf {μ ν lam : YoungDiagram} (A : Finset (Box μ ν lam)) : StanleyDiagram μ ν lam :=
  (fun c => if Sum.inl c ∈ A then .U else .L,
   fun c => if Sum.inr (Sum.inl c) ∈ A then .U else .L,
   fun c => if Sum.inr (Sum.inr c) ∈ A then .L else .U)

/-! ## The dictionary with the paper -/

/-- `value(D(A)) = Π_{b∈A} h^U_b Π_{b∉A} h^L_b`. -/
def DictValue : Prop :=
  ∀ (μ ν lam : YoungDiagram) (A : Finset (Box μ ν lam)),
    value (jackHook jackAlpha) (diagOf A) =
      (∏ b ∈ A, evalJack (Geo.lin (boxU b))) * ∏ b ∈ Aᶜ, evalJack (Geo.lin (boxL b))

/-- `|D(A)| = #(boxes outside A) - |λ|`. -/
def DictWeight : Prop :=
  ∀ (μ ν lam : YoungDiagram) (A : Finset (Box μ ν lam)),
    weight (diagOf A) = (Aᶜ.card : ℤ) - lam.size

/-! ## Theorem 1.2 and the value at `α = 1` -/

/-- **Theorem 1.2 (ii)** in the grading by `𝕋` and the scalings `σ` (the total degree), in the
chart space: `[TC_T] = [V_T] · Σ_A c_A Π_{b∈A} (U_b + σ) Π_{b∉A} (-L_b + σ)`. -/
def DegenerationClass (μ ν lam : YoungDiagram) (c : Finset (Box μ ν lam) → ℕ) : Prop :=
  classTC μ ν lam = classTS μ ν lam * ∑ A : Finset (Box μ ν lam), (c A : ℚ) •
    ((∏ b ∈ A, Geo.lin (addDeg (boxU b))) * ∏ b ∈ Aᶜ, Geo.lin (addDeg (-boxL b)))

/-- **Theorem 1.2 (i)–(ii)** (statement): for every triple there are `c_A ∈ ℕ` with
`DegenerationClass`, the multiplicities of the subspaces `Λ_A` in an iterated degeneration of
`TC_T` by one-parameter subgroups of the torus of diagonal symplectic similitudes. For a torus that
preserves the symplectic form, the statement and its proof are Maulik–Okounkov, Lemma 3.4.3, and
Stroppel–Wehrhan, Propositions 7.4 and 7.5 with Lemmas 7.6 and 7.7 (see the module docstring).
Here the torus `𝕋` multiplies the form by the character `β`. `stanleyDegeneration_holds` in
`StanleySumDegeneration.lean` proves the statement. -/
def StanleyDegeneration : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size → ∃ c, DegenerationClass μ ν lam c

/-- **The Jack coefficient at `α = 1`** (statement; paper eq. (3): the Jack functions at
`α = 1` are `J_λ = H_λ s_λ` and the form is Hall's): if `g_T` is a polynomial `p` in `α`, then
`p(1) = c^λ_{μν} H_μ H_ν H_λ`, with `H` the products of the hook lengths. `jackAtOne_holds` in
`StanleySumJackAtOne.lean` proves it. -/
def JackAtOne : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P → ∀ μ ν lam : YoungDiagram,
    ∀ p : Polynomial ℚ, algebraMap (Polynomial ℚ) (RatFunc ℚ) p = jackPair jackAlpha P μ ν lam →
      p.eval 1 = lrCoeff μ ν lam *
        ((∏ c ∈ μ.cells, ((μ.arm c + μ.leg c + 1 : ℕ) : ℚ)) *
          (∏ c ∈ ν.cells, ((ν.arm c + ν.leg c + 1 : ℕ) : ℚ)) *
          ∏ c ∈ lam.cells, ((lam.arm c + lam.leg c + 1 : ℕ) : ℚ))

/-! ## Conjecture 1.7 without the weight, and Corollary 1.3 -/

/-- **Conjecture 1.7 without `|S| = 0`** (Mickler, arXiv:2401.01582 v3): for every Jack family and
every triple with `|λ| = |μ| + |ν|`, `g_T` is a Stanley sum `Σ_D c_D [D]` with integer
coefficients `c_D`, with no condition on the weights. -/
def mickler_2401_01582v3_conj_1_7_general_structure_jack_without_weight : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size →
      ∃ c : StanleyDiagram μ ν lam → ℤ,
        ∑ D, (c D : RatFunc ℚ) * value (jackHook jackAlpha) D = jackPair jackAlpha P μ ν lam

/-- **Corollary 1.3** with the sign rule of Theorem 1.2: a Stanley sum with integer coefficients
that evaluates to `g_T`, whose coefficients add up to `c^λ_{μν}`, nonnegative on the diagrams of
even weight and nonpositive on those of odd weight. -/
def jack_stanley_sum_with_sign_rule_exists : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size →
      ∃ c : StanleyDiagram μ ν lam → ℤ,
        ∑ D, (c D : RatFunc ℚ) * value (jackHook jackAlpha) D = jackPair jackAlpha P μ ν lam ∧
        ((∑ D, c D : ℤ) : ℚ) = lrCoeff μ ν lam ∧
        ∀ D, (Even (weight D) → 0 ≤ c D) ∧ (Odd (weight D) → c D ≤ 0)

/-! ## Proposition 5.4: correcting the weight -/

/-- Three boxes among the cells of `μ`, `ν` and `λ` with (arm, leg) `(1,0)`, `(0,1)`, `(0,0)`
(the hypothesis of Proposition 5.4 of `stanley_sums_note.tex`, version of 8 December 2026). -/
def ThreeBoxes (μ ν lam : YoungDiagram) : Prop :=
  ∃ b₁ b₂ b₃ : Box μ ν lam, boxAL b₁ = (1, 0) ∧ boxAL b₂ = (0, 1) ∧ boxAL b₃ = (0, 0)

/-- **Proposition 5.4**: with the three boxes, an integer Stanley sum evaluating to `g_T` can be
corrected to one of weight `0` with the same evaluation and the same sum of coefficients. -/
def WeightCorrection : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ μ ν lam : YoungDiagram, ThreeBoxes μ ν lam →
      ∀ c : StanleyDiagram μ ν lam → ℤ,
        ∑ D, (c D : RatFunc ℚ) * value (jackHook jackAlpha) D = jackPair jackAlpha P μ ν lam →
        ∃ c' : StanleyDiagram μ ν lam → ℤ,
          ∑ D, (c' D : RatFunc ℚ) * value (jackHook jackAlpha) D = jackPair jackAlpha P μ ν lam ∧
          ∑ D, c' D * weight D = 0 ∧ ∑ D, c' D = ∑ D, c D

/-! ## Proposition 1.5 (ii): the plane `κ = 0` -/

/-- The restriction to the plane `κ = β + 2σ = 0`: `ε₁ ↦ ε₁`, `ε₂ ↦ ε₂`, `σ ↦ -(ε₁ + ε₂)/2`. -/
def kappaSpec : MvPolynomial TBasis ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  aeval fun b => match b with
    | .e1 => X 0
    | .e2 => X 1
    | .deg => -(C (1 / 2 : ℚ)) * (X 0 + X 1)

/-- `ℓ_b = ((2a+1) ε₁ - (2l+1) ε₂)/2`. -/
def ellB {μ ν lam : YoungDiagram} (b : Box μ ν lam) : MvPolynomial (Fin 2) ℚ :=
  C (1 / 2 : ℚ) * (C ((2 * (boxAL b).1 + 1 : ℕ) : ℚ) * X 0 - C ((2 * (boxAL b).2 + 1 : ℕ) : ℚ) * X 1)

/-- **Proposition 1.5 (ii)**: on the plane `κ = 0` the class of `TC_T` for `𝕋` and the scalings is
`(-1)^N c^λ_{μν} Π_b ℓ_b` (in the chart space, times `[V_T]`). -/
def KappaZeroClass : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size →
      kappaSpec (classTC μ ν lam) =
        kappaSpec (classTS μ ν lam) *
          ((-1) ^ lam.size * C (lrCoeff μ ν lam) * ∏ b : Box μ ν lam, ellB b)

end StanleySum

end

end UnionCorr
