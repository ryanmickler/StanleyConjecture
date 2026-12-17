import StanleyConj.BddNonneg
import StanleyConj.NatPoly

/-!
# Jack nonnegativity from the normalized Macdonald coefficient

Ben Dali and D'Adderio, *Macdonald characters from a new formula for Macdonald
polynomials*, [arXiv:2404.03904v2](https://arxiv.org/pdf/2404.03904v2#page=18),
(35)–(36) and Conjecture 3, pp. 18–19, use `α = (1-q)/(1-t)` and `γ = t-1`.
Under the Jack substitution the two coordinates become `α` and the uniformizer `ε`.
Taking the residue thus keeps exactly the terms of degree zero in `γ`.

For `|μ| + |ν| = |λ|` the normalizing denominator is `(1-t)^(2|λ|)`.
Its sign cancels, so `macPair_limit` identifies this residue with the pairing in
Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math.
77 (1989), [Conjecture 8.3, p. 110](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=35).
-/

noncomputable section

open YoungDiagram JackLimit

namespace SymFun

/-- Under the Jack substitution, a polynomial in the BDD coordinates with natural
coefficients has no pole. Its residue is a polynomial in α with natural coefficients. -/
theorem bddNonneg_residue {x : QQt} (h : BddNonneg x) :
    JackLimit.IsInt (ι x) ∧ NatPoly (res (ι x)) := by
  have ha : ι bddAlpha = alphaL := by
    rw [bddAlpha, map_div₀, map_sub, map_sub, map_one, ι_macQ, ι_macT]
    apply (div_eq_iff (by simpa using eps_ne_zero : (1 : L) - (1 + eps) ≠ 0)).mpr
    ring
  have hg : ι bddGamma = eps := by rw [bddGamma, map_sub, map_one, ι_macT, add_sub_cancel_left]
  obtain ⟨f, rfl⟩ := h
  induction f using MvPolynomial.induction_on with
  | C n =>
    simp only [eq_natCast, map_natCast, res_natCast]
    exact ⟨isInt_natCast n, NatPoly.natCast n⟩
  | add f g hf hg' =>
    rw [map_add, map_add, res_add]
    exact ⟨hf.1.add hg'.1, hf.2.add hg'.2⟩
  | mul_X f i hf =>
    rw [map_mul, MvPolynomial.aeval_X, map_mul]
    fin_cases i
    · rw [show ![bddAlpha, bddGamma] (⟨0, by decide⟩ : Fin 2) = bddAlpha from rfl,
        ha, res_mul hf.1 isInt_alphaL, res_alphaL]
      exact ⟨hf.1.mul isInt_alphaL, hf.2.mul NatPoly.alpha⟩
    · rw [show ![bddAlpha, bddGamma] (⟨1, by decide⟩ : Fin 2) = bddGamma from rfl,
        hg, res_mul hf.1 isInt_eps, res_eps]
      exact ⟨hf.1.mul isInt_eps, hf.2.mul NatPoly.zero⟩

/-- In matching degree the residue of the normalized Macdonald coefficient is
the integral Jack pairing. Thus any BDD nonnegativity witness implies Jack
nonnegativity for the same triple. -/
theorem jack_nonneg_of_bdd {Q : YoungDiagram → SymFun QQt} (hQ : IsMacdonaldP macQ macT Q)
    {P : YoungDiagram → SymFun K} (hP : IsJackP jackAlpha P)
    {μ ν lam : YoungDiagram} (hs : μ.size + ν.size = lam.size)
    (h : BddNonneg (bddPair macQ macT Q μ ν lam)) :
    NatPoly (jackPair jackAlpha P μ ν lam) := by
  obtain ⟨y, _, hr, he⟩ := macPair_limit hQ hP hs
  have hy : ι (bddPair macQ macT Q μ ν lam) = y := by
    rw [bddPair_eq_macPair_div, map_div₀, he, map_pow, map_sub, map_one, ι_macT,
      hs, ← two_mul, show (1 : L) - (1 + eps) = -eps by ring, (even_two_mul lam.size).neg_pow eps]
    field_simp [eps_ne_zero]
  rw [← hr, ← hy]
  exact (bddNonneg_residue h).2

end SymFun
