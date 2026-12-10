import StanleyConj.ZetaLink
import StanleyConj.UnionStaircaseTC

/-!
# The class of `TC_0 Y_n` at any characters

`tcYClass : TCYClass` (`ZetaLink.lean`): for `n ≥ 3` and any additive map `φ` from the weights of
the torus of rank `2n` to the weights of `𝕋` with no total-degree part, the class of the tangent
cone of `Y_n` at `0`, in the grading by `𝕋` through `φ` and the total degree, restricted to `𝕋`, is
`[𝒫]` through `φ`. The source is `union_correspondence_note.tex` (`stanley/hidden_structure_2/`,
version of 7 December 2026, ours and unpublished), proof of Corollary 6.3 (iii).
This generalizes `StairTC.projT_mdeg_TCY` (`UnionStaircaseTC.lean`), the case `φ = stairHom n`,
with the same proof.
-/

open MvPolynomial Geo SymFun

namespace UnionCorr

noncomputable section

namespace Zeta

open StairTC

/-- The additive map on `Option (GBasis n) →₀ ℤ` that is `φ` on the generators `some b` (the
torus of rank `2n`) and sends the total-degree generator `none` to `TBasis.deg`. For
`φ = stairHom n` it is `rhoHom n`. -/
def rhoPhi {n : ℕ} (φ : Wt n →+ (TBasis →₀ ℤ)) : (Option (GBasis n) →₀ ℤ) →+ (TBasis →₀ ℤ) :=
  (Finsupp.linearCombination ℤ fun o : Option (GBasis n) =>
    o.elim (Finsupp.single TBasis.deg 1) (fun b => φ (Finsupp.single b 1))).toAddMonoidHom

/-- `rhoPhi φ` sends `k · some b` to `φ (k · b)`. -/
theorem rhoPhi_single_some {n : ℕ} (φ : Wt n →+ (TBasis →₀ ℤ)) (b : GBasis n) (k : ℤ) :
    rhoPhi φ (Finsupp.single (some b) k) = φ (Finsupp.single b k) := by
  simp [rhoPhi, Finsupp.linearCombination_single, ← map_zsmul]

/-- `rhoPhi φ` sends `k · none` to `k` times the total degree. -/
theorem rhoPhi_single_none {n : ℕ} (φ : Wt n →+ (TBasis →₀ ℤ)) (k : ℤ) :
    rhoPhi φ (Finsupp.single none k) = Finsupp.single TBasis.deg k := by
  simp [rhoPhi, Finsupp.linearCombination_single]

theorem rhoPhi_someHom {n : ℕ} (φ : Wt n →+ (TBasis →₀ ℤ)) (ζ : Wt n) :
    rhoPhi φ (someHom n ζ) = φ ζ := by
  induction ζ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single b k => rw [someHom_single, rhoPhi_single_some]

/-- `rhoPhi φ` sends the weights `wYR n` of `V'_n ⊕ ℂ` (torus of rank `2n` with the total degree)
to the weights `φ ∘ wY` refined by the total degree. -/
theorem rhoPhi_wYR {n : ℕ} (φ : Wt n →+ (TBasis →₀ ℤ)) :
    (fun m => rhoPhi φ (wYR n m)) = refineW TBasis.deg (fun m => φ (wY m)) := by
  funext m
  simp [wYR, refineW, rhoPhi_someHom, rhoPhi_single_none]

/-- `linMap` through `rhoPhi φ`, restricted to `𝕋`, is `linMap` through `φ` after forgetting the
total degree. -/
theorem projT_linMap_rhoPhi {n : ℕ} (φ : Wt n →+ (TBasis →₀ ℤ))
    (p : MvPolynomial (Option (GBasis n)) ℚ) :
    projT (linMap (rhoPhi φ) p) = projT (linMap φ (linMap (forgetHom n) p)) := by
  have h : projT.comp (linMap (rhoPhi φ)) =
      projT.comp ((linMap φ).comp (linMap (forgetHom n))) := by
    apply MvPolynomial.algHom_ext
    rintro (_ | b)
    · simp [linMap, rhoPhi_single_none, forgetHom_single_none, JackPoly.lin_single_one,
        Moments.lin_zero, projT]
    · simp [linMap, rhoPhi_single_some, forgetHom_single_some, JackPoly.lin_single_one]
  exact congrArg (fun ψ => ψ p) h

/- Proof (union note, proof of Cor. 6.3 (iii); generalizes `StairTC.projT_mdeg_TCY`, the case
$\varphi = $ `stairHom n`, with the same steps).
Let $c = n^2+1$, $J = \mathrm{TC}_0 Y_n$, and let $w_\varphi(m) = \varphi(w_Y(m)) + \deg$ be the
weights of the statement. Since $\varphi$ has no $\deg$ part, $w_\varphi(m)$ has $\deg$-coefficient
$1$, so $w_\varphi$ is a positive grading, and $J$ is $w_\varphi$-homogeneous because the ideal of
$Y_n$ is homogeneous for $\varphi \circ w_Y$.
The moments of $\mathcal K(\mathcal P)$ vanish below $c$ and the $c$-th is nonzero (`kMoment_P`), so
$[\mathcal P] = \frac{(-1)^c}{c!}\,\mathrm{mom}_c\,\mathcal K(\mathcal P) \neq 0$, homogeneous of
degree $c$. For the torus of rank $2n$, whose weights $w_Y$ are positive for $n \ge 3$,
$\mathcal K(J) = \mathcal K(Y_n) = \mathcal K(\mathcal P)$ (`kPoly_TCY`, with `YnClassEq n`), so
$[J]_{w_Y} = [\mathcal P]$ and $J$, a proper ideal, has codimension $c$ (`codim_of_mdeg`). Hence
$[J]_{w_\varphi} = \frac{(-1)^c}{c!}\,\mathrm{mom}_c\,\mathcal K_{w_\varphi}(J)$
(`mdeg_eq_of_codim`).
Let $w_R = w_Y + \theta$ be the weights for the torus of rank $2n$ with the total degree $\theta$,
a positive grading for which $J$ is homogeneous, and let $\rho_\varphi$ be $\varphi$ on the torus
and $\theta \mapsto \deg$. Then $\rho_\varphi \circ w_R = w_\varphi$ and
$\mathrm{forget} \circ w_R = w_Y$, so $\mathcal K_{w_\varphi}(J)$ and $\mathcal K_{w_Y}(J)$ are the
push-forwards of $\mathcal K_{w_R}(J)$ (`kPoly_comp`), and moments commute with push-forward
(`mom_push`). Since $\mathrm{proj}_{\mathbb T} \circ \rho_{\varphi *} = \mathrm{proj}_{\mathbb T}
\circ \varphi_* \circ \mathrm{forget}_*$ on polynomials (check on generators: $\theta \mapsto \deg
\mapsto 0$),
$$\mathrm{proj}_{\mathbb T}\,\mathrm{mom}_c\,\mathcal K_{w_\varphi}(J) = \mathrm{proj}_{\mathbb T}\,
\varphi_*\,\mathrm{mom}_c\,\mathcal K_{w_Y}(J) = \mathrm{proj}_{\mathbb T}\,\varphi_*\,
\mathrm{mom}_c\,\mathcal K(\mathcal P),$$
and multiplying by $\frac{(-1)^c}{c!}$ gives the statement. -/
/-- `TCYClass` (`union_correspondence_note.tex`, proof of Cor. 6.3 (iii)): for `n ≥ 3`, given
`YnClassEq n`, and for every additive map `φ` from `Wt n` to the weights of `𝕋` with no
total-degree part, the class of the tangent cone of `Y_n` at `0`, in the grading by `φ ∘ wY` and
the total degree, restricted to `𝕋`, is the restriction of `[𝒫]` through `φ`. -/
theorem tcYClass : TCYClass := by
  intro n hn hY φ hφ
  set wφ := refineW TBasis.deg (fun m => φ (wY m)) with hwφ
  have hdeg : ∀ m, wφ m TBasis.deg = 1 := refineW_deg _ (fun m => hφ _)
  have hpos : IsPositiveGrading wφ := isPositive_of_deg _ hdeg
  have hhom : IsHomogeneousIdeal wφ (tangentConeIdeal (Yideal n)) :=
    isHomogeneousIdeal_tangentConeIdeal TBasis.deg _ (fun m => hφ _) _
      (isHomogeneousIdeal_comp wY φ (Yideal n) (Yideal_homogeneous n))
  have hk : kPoly wφ (tangentConeIdeal (Yideal n)) =
      kPush (rhoPhi φ) (wYR n) (tangentConeIdeal (Yideal n)) := by
    rw [← kPoly_comp (wYR n) (rhoPhi φ) (wYR_positive n hn) (by rw [rhoPhi_wYR]; exact hpos)
      _ (TCY_homogeneous_wYR n), rhoPhi_wYR]
  set c := n ^ 2 + 1 with hc
  obtain ⟨hP1, hP2⟩ := kMoment_P n (by omega)
  have hclassP : classP n = ((-1 : ℚ) ^ c / c.factorial) • kMoment wP (Pideal n) c :=
    mdeg_eq_of_moments _ _ _ hP1 hP2
  have hs : ((-1 : ℚ) ^ c / c.factorial) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast c.factorial_ne_zero)
  have hP0 : classP n ≠ 0 := by rw [hclassP]; exact smul_ne_zero hs hP2
  have hm : mdeg wY (tangentConeIdeal (Yideal n)) = classP n := by
    rw [mdeg_eq_mdegF, kPoly_TCY n hn hY]; rfl
  have hne := TCY_ne_top n hn
  have hD := codim_of_mdeg wY (wY_positive n hn) _ (TCY_homogeneous_wY n) hne c (hm ▸ hP0)
    (hm ▸ classP_isHomogeneous n (by omega))
  have hfin := kPoly_support_finite (wYR n) (wYR_positive n hn) _ (TCY_homogeneous_wYR n)
  rw [mdeg_eq_of_codim wφ hpos _ hhom hne c hD, hk]
  have hpush := mom_push (rhoPhi φ) _ hfin c
  have hpush' := mom_push (forgetHom n) _ hfin c
  change mom (kPush (rhoPhi φ) (wYR n) _) c = _ at hpush
  change mom (kPush (forgetHom n) (wYR n) _) c = _ at hpush'
  rw [map_smul, hpush, projT_linMap_rhoPhi, ← hpush', ← kPoly_wY_push n hn, kPoly_TCY n hn hY,
    hclassP, map_smul, map_smul]
  rfl

end Zeta

end

end UnionCorr
