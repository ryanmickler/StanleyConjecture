import StanleyConj.JackTableauPieri
import StanleyConj.JackTailSpecialization
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The two tableau formulas and divisibility by multiplicity factorials

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), Theorems 1.1 and 5.1, pp. 2
and 13. We combine both polynomial identities and extract the partition coefficient used for
integrality. The free action in §1, p. 3, groups tableaux of the same weight into orbits of
size `u_μ`.
-/

noncomputable section
open scoped Classical
namespace SymFun.KnopSahi

/-- For a composition `a` in `n + 1` variables, the 0-admissible sum gives `F_a` and the
ordinary admissible sum gives `J_{a⁺}` for any Jack family. Both use the twisted hooks of `a`,
while `a⁺` is the decreasing rearrangement of `a`.

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), Theorem 5.1, p. 13. Here
`nonsymF` is defined recursively. `nonsymF_monic_limit` identifies its monic normalization
with the Jack limit of Knop's interpolation polynomial in top degree. -/
theorem knop_sahi1996_thm_5_1_tableau_formulas {n : ℕ} {P : YoungDiagram → SymFun (RatFunc ℚ)}
    (hP : IsJackP jackAlpha P) (a : Fin (n+1) → ℕ) :
    nonsymF a = tableauF a ∧
      toPoly (n+1) (jackJ jackAlpha P
        (KnopInterp.ydOfFun (KnopInterp.sortC a) (KnopInterp.antitone_sortC a))) =
          ordinarySum a (n+1) :=
  ⟨knop_sahi1996_thm_5_1_nonsymmetric a, knop_sahi1996_thm_5_1_sorted_shape hP a _⟩

/-- For any Jack family and partitions `λ, μ` of equal size, the coefficient of `m_μ` in `J_λ`
is the sum of the weights of the admissible tableaux of shape `λ` and content `μ`.

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), Theorem 5.1, p. 13. We read
the coefficient on the final variables using the specialization of Theorem 4.10 and the
nonsymmetric formula. -/
theorem knop_sahi1996_thm_5_1_tableau_coeff {P : YoungDiagram → SymFun (RatFunc ℚ)}
    (hP : IsJackP jackAlpha P) (lam μ : YoungDiagram) (hs : μ.size = lam.size) :
    monCoeff lam.size μ (jackJ jackAlpha P lam) =
      Polynomial.aeval jackAlpha (∑ T : Tableau lam μ, weight T.val) :=
  tableau_coeff_of_tailSpecialization (knop_sahi1996_thm_4_10_tail_specialization hP) lam μ hs

/-- The normalized tableau sums satisfy the vertical Pieri recurrence for
every partition and every positive strip size. This follows from Theorem
5.1 and the vertical Pieri criterion in JackTableauPieri. -/
theorem tableauP_vertical_pieri (σ : YoungDiagram) (r : ℕ) (hr : 1 ≤ r) :
    tableauP σ * eFun r =
      ∑ lam ∈ vStrips σ r, jackVPieriCoeff jackAlpha σ lam • tableauP lam := by
  obtain ⟨P,hP,_⟩ := macdonald1995_vi_sec_10_jack_exists_unique
  exact (tableau_formula_iff_vertical_pieri hP).mp
    (knop_sahi1996_thm_5_1_tableau_coeff hP) σ r hr

/-- The subgroup of permutations of the used labels that preserve their multiplicities. -/
private def labelGroup (μ : YoungDiagram) : Subgroup (Equiv.Perm (Fin μ.rowLens.length)) where
  carrier := {g | μ.rowLens.get ∘ g = μ.rowLens.get}
  one_mem' := rfl
  mul_mem' {g h} hg hh := by funext i; exact (congrFun hg (h i)).trans (congrFun hh i)
  inv_mem' {g} hg := by funext i; simpa using (congrFun hg (g.symm i)).symm

/-- Relabeling by a content-preserving permutation gives another admissible tableau
with the same content. -/
private def relabel {lam μ : YoungDiagram} (g : labelGroup μ) (T : Tableau lam μ) :
    Tableau lam μ :=
  ⟨g.val ∘ T.val, fun s t h => fun he => T.prop.1 s t h (g.val.injective he), by
    intro i
    have he : (Finset.univ.filter fun s => (g.val ∘ T.val) s = i) =
        Finset.univ.filter fun s => T.val s = g.val.symm i := by
      ext s
      simp [Equiv.eq_symm_apply]
    rw [he, T.prop.2]
    simpa using congrFun g.prop (g.val.symm i) |>.symm⟩

/-- The content-preserving permutations act by relabeling the entries. -/
private instance tableauAction (lam μ : YoungDiagram) : MulAction (labelGroup μ) (Tableau lam μ) where
  smul := relabel
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

/-- Every label has positive multiplicity, so it occurs in each tableau with content `μ`. -/
private theorem uses_all_labels {lam μ : YoungDiagram} (T : Tableau lam μ) :
    Function.Surjective T.val := by
  intro i
  have h := μ.pos_of_mem_rowLens _ (μ.rowLens.get_mem i)
  rw [← T.prop.2 i, Finset.card_pos] at h
  obtain ⟨s, hs⟩ := h
  exact ⟨s, (Finset.mem_filter.mp hs).2⟩

/-- The action on tableaux of fixed content is free because the entries determine
a relabeling on every used label. -/
private theorem relabel_injective {lam μ : YoungDiagram} (T : Tableau lam μ) :
    Function.Injective (fun g : labelGroup μ => g • T) := by
  intro g h he
  apply Subtype.ext
  apply Equiv.ext
  intro i
  obtain ⟨s, rfl⟩ := uses_all_labels T i
  exact congrArg (fun U : Tableau lam μ => U.val s) he

/-- Relabeling preserves equality of neighboring entries, hence the critical cells
and the entire weight polynomial. -/
private theorem weight_relabel {lam μ : YoungDiagram} (g : labelGroup μ) (T : Tableau lam μ) :
    weight (g • T).val = weight T.val := by
  have hc : Critical (g • T).val = Critical T.val := by
    funext s
    simp [Critical, show (g • T).val = g.val ∘ T.val from rfl]
  simp only [weight, hc]

/-- The sum of weights of tableaux of shape `λ` and content `μ` is `u_μ` times a polynomial in
`ℕ[α]`. Following Knop–Sahi §1, p. 3, we sum once per orbit under the free action of
permutations of labels with equal positive multiplicity. -/
theorem sum_weight_eq_factor_mul (lam μ : YoungDiagram) :
    ∃ f : Polynomial ℕ, ∑ T : Tableau lam μ, weight T.val = μ.rowMultiplicityFactorial * f := by
  classical
  let G := ↥(labelGroup μ)
  let Ω := MulAction.orbitRel.Quotient G (Tableau lam μ)
  let : Fintype G := Fintype.ofFinite G
  let : Fintype Ω := Fintype.ofFinite Ω
  -- Choose one representative per orbit. Freeness makes its relabeling unique.
  let assemble (p : Ω × G) : Tableau lam μ := p.2 • p.1.out
  have class_assemble (p : Ω × G) :
      Quotient.mk (MulAction.orbitRel G _) (assemble p) = p.1 := by
    exact (Quotient.sound (show MulAction.orbitRel G _ (assemble p) p.1.out from ⟨p.2, rfl⟩)).trans
      (Quotient.out_eq p.1)
  have hbij : Function.Bijective assemble := by
    constructor
    · rintro ⟨q, g⟩ ⟨r, h⟩ he
      have hqr := (class_assemble (q, g)).symm.trans
        ((congrArg (Quotient.mk (MulAction.orbitRel G _)) he).trans (class_assemble (r, h)))
      change q = r at hqr
      subst r
      exact Prod.ext rfl (relabel_injective q.out he)
    · intro T
      let q : Ω := Quotient.mk (MulAction.orbitRel G _) T
      obtain ⟨g, hg⟩ := Quotient.exact (show Quotient.mk (MulAction.orbitRel G _) T =
        Quotient.mk _ q.out from (Quotient.out_eq q).symm)
      exact ⟨(q, g), hg⟩
  have hc : Fintype.card G = μ.rowMultiplicityFactorial := by
    rw [← card_rowLength_perms, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    rfl
  refine ⟨∑ q : Ω, weight q.out.val, ?_⟩
  rw [← (Equiv.ofBijective assemble hbij).sum_comp (fun T => weight T.val), Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  change (∑ g : G, weight (g • q.out).val) = _
  have hw (g : G) : weight (g • q.out).val = weight q.out.val := weight_relabel g q.out
  simp only [hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]

end SymFun.KnopSahi
