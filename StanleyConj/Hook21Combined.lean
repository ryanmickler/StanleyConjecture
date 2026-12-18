import StanleyConj.BddJackSpecialization
import StanleyConj.Hook21Target
import StanleyConj.Hook21BddTarget

/-!
# Stanley's Conjecture 8.3 for `ν = (2,1^k)` without admissions

For vertical strips in at least three columns, the balanced window expansion
proves Macdonald nonnegativity directly. Its constant term gives the missing
case of the Jack double Pieri argument. The geometric proof in `Hook21Target`
uses the signed multidegree for this case instead.

The theorems of this module are named `…_holds`, as the proofs of the statements
`stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k` and
`stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples` that use no admissions. The
geometric proofs are `…_of_geometric_window` in `Hook21Target` and in `ZetaTarget`.

See Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv.
Math. 77 (1989), [Conjecture 8.3, p. 110](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=35),
and `notes/hook_family/examples.md`, “Proof status and reading order”.
-/

noncomputable section

open YoungDiagram SymFun

namespace UnionCorr.Zeta

/-- For a vertical strip of `k+2` boxes occupying at least three columns, take
the constant term in `γ` of the normalized Macdonald window expansion. This proves
nonnegativity of the integral Jack pairing without using the geometric window. -/
theorem stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_holds :
    stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples := by
  intro P hP μ lam k hL
  obtain ⟨Q, hQ, _⟩ := macdonald1995_vi_eq_4_7_exists_unique
  exact jack_nonneg_of_bdd hQ hP (by rw [Hook21.hook21_size_eq, hL.2.1])
    (bddNonneg_hook21_of_lShaped hQ hL)

/-- **Stanley's Conjecture 8.3 for `ν = (2,1^k)`.** For every monic Jack family,
all `μ, λ` and every `k ≥ 0`, the integral pairing `⟨J_μ J_ν, J_λ⟩_α` belongs to
`ℕ[α]`. Combining the Macdonald constant term with double Pieri uses no admissions. -/
theorem stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_holds :
    stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k :=
  stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_of_l_shaped_triples
    stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_holds

end UnionCorr.Zeta
