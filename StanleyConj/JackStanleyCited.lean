import StanleyConj.Jack
import StanleyConj.MWPairFormProof

/-!
# Stanley (1989): the Pieri rule and the duality (statements)

Two statements of Stanley's paper on Jack functions, as propositions (`Prop`): the Pieri rule for
`J_{(r)}` and the duality `α ↦ 1/α`. Stanley's scalar product is `⟨p_λ, p_μ⟩ = δ z_λ α^{ℓ(λ)}`
(Stanley (3)), the form `jackForm` of `Jack.lean`, and Stanley's `J_λ` is `jackJ` (Macdonald
VI (10.22)).

**Sources.**
* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77 (1989),
  76–115: Corollary 3.5, p. 86, Proposition 5.3, p. 92, Theorem 6.1, p. 98. Checked in the local
  copy `~/math/resources/Stanley_1989_Jack.pdf` (PDF page = journal page − 75).
* R. Mickler, arXiv:2401.01582v3, *The Stanley conjecture revisited*: Theorem 1.8.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995): VI (10.22), p. 381,
  and VI (10.24), p. 381.

* `SymFun.invAlpha`: the automorphism `α ↦ 1/α` of `ℚ(α)`.
* `SymFun.stanley1989_thm_6_1_jack_pieri_one_row`: Theorem 6.1 with Proposition 5.3, the Pieri rule for
  `⟨J_μ J_{(r)}, J_λ⟩` in the form of Mickler, arXiv:2401.01582v3, Theorem 1.8 (a Stanley diagram
  with state `U` at the boxes in a column that meets `λ/μ`). Proved as `SymFun.stanley1989_thm_6_1_jack_pieri_one_row_holds` in
  `JackStanleyPieriProof.lean` (the Jack limit of Macdonald VI (6.24)(i)).
* `SymFun.stanley1989_cor_3_5_jack_duality`: Corollary 3.5, `J_{λ'} = Σ_μ (−α)^{|λ|−ℓ(μ)} c_{λμ}(1/α) p_μ` where
  `J_λ = Σ_μ c_{λμ}(α) p_μ`. Proved as `SymFun.stanley1989_cor_3_5_jack_duality_holds` in `JackStanleyDualityProof.lean`
  (the dual family is a Jack family; uniqueness).

The vertical Pieri rule is derived from these two in `JackVPieriDerive.lean`.
-/

open YoungDiagram

noncomputable section

namespace SymFun

/-- `p(1/α) ≠ 0` for a nonzero polynomial `p`. -/
theorem eval₂_inv_X_ne_zero {p : Polynomial ℚ} (hp : p ≠ 0) :
    Polynomial.eval₂ (algebraMap ℚ (RatFunc ℚ)) RatFunc.X⁻¹ p ≠ 0 := by
  intro h
  have hX : (RatFunc.X : RatFunc ℚ)⁻¹ ≠ 0 := inv_ne_zero RatFunc.X_ne_zero
  letI : Invertible (RatFunc.X : RatFunc ℚ)⁻¹ := invertibleOfNonzero hX
  have h2 := (Polynomial.eval₂_reverse_eq_zero_iff (algebraMap ℚ (RatFunc ℚ))
    (RatFunc.X : RatFunc ℚ)⁻¹ p).2 h
  have h3 : Polynomial.eval₂ (algebraMap ℚ (RatFunc ℚ))
      (algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X) p.reverse =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) p.reverse := by
    simpa using Polynomial.eval₂_algebraMap_X p.reverse
      (IsScalarTower.toAlgHom ℚ (Polynomial ℚ) (RatFunc ℚ))
  rw [invOf_eq_inv, inv_inv, ← RatFunc.algebraMap_X, h3] at h2
  exact hp (Polynomial.reverse_eq_zero.1
    ((map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)).1 h2))

/-- The automorphism `α ↦ 1/α` of `ℚ(α)`, as a ring homomorphism. -/
def invAlpha : RatFunc ℚ →+* RatFunc ℚ :=
  RatFunc.liftRingHom (Polynomial.eval₂RingHom (algebraMap ℚ (RatFunc ℚ)) RatFunc.X⁻¹)
    (fun _ hp => mem_nonZeroDivisors_of_ne_zero
      (eval₂_inv_X_ne_zero (nonZeroDivisors.ne_zero hp)))

/-- The automorphism `invAlpha` of `ℚ(α)` sends the variable `α` to `1/α`. -/
theorem invAlpha_X : invAlpha RatFunc.X = RatFunc.X⁻¹ := by
  have h := RatFunc.liftRingHom_apply_div
    (Polynomial.eval₂RingHom (algebraMap ℚ (RatFunc ℚ)) RatFunc.X⁻¹)
    (fun _ hp => mem_nonZeroDivisors_of_ne_zero
      (eval₂_inv_X_ne_zero (nonZeroDivisors.ne_zero hp))) Polynomial.X 1
  rw [map_one, div_one, RatFunc.algebraMap_X] at h
  rw [invAlpha, h]
  simp

/-- The column `j` meets `λ/μ`. -/
def ColMeets (μ lam : YoungDiagram) (j : ℕ) : Prop := ∃ c ∈ lam.cells, c ∉ μ.cells ∧ c.2 = j

open Classical in
/-- **The Pieri rule for `J_{(r)}`.** Stanley (1989), Theorem 6.1 (p. 98) gives the value and
Proposition 5.3 (p. 92) the vanishing, here in the diagram form of Mickler, arXiv:2401.01582v3,
Theorem 1.8: `⟨J_μ J_{(r)}, J_λ⟩ = Π_{b ∈ μ} h^{A(b)}_μ(b) Π_{b ∈ (r)} h^*_{(r)}(b)
Π_{b ∈ λ} h^{A(b)^∨}_λ(b)` if `λ/μ` is a horizontal `r`-strip, and `0` otherwise.
Here `A(b) = U` (the upper hook `h^*`) if the
column of `b` meets `λ/μ` and `A(b) = L` (the lower hook `h_*`) otherwise, and `A^∨` is the other
state. These are the factors of Stanley's (38) and (39). Mickler states the coefficient of `J_λ`
in `J_μ J_{(r)}`, which is this value divided by `j_λ`. Here `(r)` is `rect r 1`, and
`hStrips μ r` is the set of the `λ ⊇ μ` with `λ/μ` a horizontal `r`-strip. -/
def stanley1989_thm_6_1_jack_pieri_one_row : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
  ∀ (μ lam : YoungDiagram) (r : ℕ),
    jackPair jackAlpha P μ (rect r 1) lam =
      if lam ∈ hStrips μ r then
        (∏ b ∈ μ.cells,
            if ColMeets μ lam b.2 then jackUpper jackAlpha μ b else jackLower jackAlpha μ b) *
          (∏ b ∈ (rect r 1).cells, jackUpper jackAlpha (rect r 1) b) *
          ∏ b ∈ lam.cells,
            if ColMeets μ lam b.2 then jackLower jackAlpha lam b else jackUpper jackAlpha lam b
      else 0

/-- **Stanley's duality in coefficient form**, Stanley (1989), Corollary 3.5 (p. 86): the
`p_ρ`-coefficient of `J_{λ'}` is `(−α)^{|λ|−ℓ(ρ)}` times the `p_ρ`-coefficient of `J_λ` with `α`
replaced by `1/α`. This is the printed statement. It is equivalent to Macdonald VI (10.24). -/
def stanley1989_cor_3_5_jack_duality : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
  ∀ (lam : YoungDiagram) (ρ : PowType),
    MvPolynomial.coeff ρ (jackJ jackAlpha P lam.transpose) =
      (-jackAlpha) ^ (lam.size - ρ.length) *
        invAlpha (MvPolynomial.coeff ρ (jackJ jackAlpha P lam))

end SymFun

end
