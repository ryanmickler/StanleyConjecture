import StanleyConj.HookRibbonScaledRestriction
import StanleyConj.HookRibbonScaledRatio
import StanleyConj.HookRibbonScaledSmooth

/-!
# Stronger positivity with scaled dilation for every hook

Equations (1), (2) and (11) of `notes/hook_family/scaled_dilation.md`
at `da87d9f`. The second input is `(r+1,1^l)`, the plane coordinates
are `q,s` with `t=su`, and `u` measures degree one on matrix entries
and linear equations before this substitution. The coefficient is zero
off support. At multiplicity one we use the uncut linear cone. At larger
multiplicity we use the two regular sections of the stabilized hook germ.
The conclusion concerns the sum over all first-column assignments.
-/

noncomputable section
namespace SymFun.HookRibbon.Scaled

open Characters MacdonaldFlow ColumnSplit UnionCorr Finset Classical

variable {μ lam : YoungDiagram} {r l : ℕ} {σ : Type} [Fintype σ]

/-- Number of ribbon components on Schur support. -/
abbrev ribbons (μ lam : YoungDiagram) (r l : ℕ) :=
  (r - skewHEdges μ lam) + (l - skewVEdges μ lam) + 1

/-- Ordinary Littlewood–Richardson multiplicity, as a natural number. -/
def multiplicity (μ lam : YoungDiagram) (r l : ℕ) :=
  Nat.card (SchurFacts.LRTableaux μ (hookShape r l) lam)

/-- The multiplicity in the origin identity is the usual LR coefficient. -/
theorem multiplicity_eq (μ lam : YoungDiagram) (r l : ℕ) :
    (multiplicity μ lam r l : ℚ) = lrCoeff μ (hookShape r l) lam :=
  (SchurFacts.lrCoeff_eq_card_tableaux _ _ _).symm

/-- On support the two residual ranks give a chart for the specified
partitions, including all span and gap lengths. -/
theorem exists_chart (hc : SchurSupported μ (hookShape r l) lam) :
    ∃ T : Diagram (r - skewHEdges μ lam) (l - skewVEdges μ lam),
      T.μ = μ ∧ T.lam = lam ∧ T.hook = hookShape r l := by
  obtain ⟨hle,hd,hsq,hH,hV⟩ := schurSupported_hook_iff.mp hc
  have hs : lam.size = μ.size + (hookShape r l).size := by rw [size_hookShape]; omega
  obtain ⟨T,hm,hl,hr,he⟩ := Diagram.exists_of_edges hle hsq hs
    (Nat.sub_add_cancel hH).symm (Nat.sub_add_cancel hV).symm
  exact ⟨T,hm,hl,by rw [Diagram.hook,hr,he]⟩

/-- The LR multiplicity agrees with the number of intervals at the origin. -/
theorem multiplicity_choose (hc : SchurSupported μ (hookShape r l) lam) :
    multiplicity μ lam r l =
      ((r - skewHEdges μ lam) + (l - skewVEdges μ lam)).choose (l - skewVEdges μ lam) := by
  obtain ⟨hle,hd,hsq,hH,hV⟩ := schurSupported_hook_iff.mp hc
  have h := multiplicity_eq μ lam r l
  rw [lrCoeff_hook_of_edges hle hsq hd (Nat.sub_add_cancel hH).symm
    (Nat.sub_add_cancel hV).symm] at h
  exact_mod_cast h

/-- The saturated coefficient in the chosen coordinates. Both presentations
use the physical Claim K factor. In the smooth case the choice is an upper
assignment presenting the original graded tangent cone. -/
def coefficient (μ lam : YoungDiagram) (r l : ℕ) (D : Axes σ (ribbons μ lam r l)) :
    Rat σ :=
  if hc : SchurSupported μ (hookShape r l) lam then
    if h : lrCoeff μ (hookShape r l) lam = 1 then
      smoothCoefficient D (exists_linear h).choose
    else (exists_chart hc).choose.sectionCoefficient D
  else 0

/-- Forgetting dilation and the ratios in the defining characters gives
the physical Macdonald coefficient for all triples with a hook input. -/
theorem coefficient_physical {Q : YoungDiagram → SymFun QQt}
    (hQ : IsMacdonaldP macQ macT Q) (μ lam : YoungDiagram) (r l : ℕ) :
    coefficient μ lam r l (plane _) = macPair macQ macT Q μ (hookShape r l) lam := by
  unfold coefficient
  split
  · rename_i hc
    split
    · rename_i h
      exact smooth_physical _ hQ h (exists_linear h).choose_spec
    · obtain ⟨hm,hl,hh⟩ := (exists_chart hc).choose_spec
      rw [Diagram.physical _ hQ,hm,hl,hh]
  · rename_i hc
    rw [← sum_schubertCoefficient hQ, sum_eq_zero fun S _ =>
      schubertCoefficient_zero_of_not_supported hQ hc S]

/-- Lowest power of `u` on support. We set it to zero by convention
for the zero coefficient. -/
def lowest (μ lam : YoungDiagram) (r l : ℕ) : ℕ :=
  if SchurSupported μ (hookShape r l) lam then
    if lrCoeff μ (hookShape r l) lam = 1 then lam.size
    else lam.size + (r - skewHEdges μ lam + 1) * (l - skewVEdges μ lam)
  else 0

/-- The normalization of (11). The smooth case has no matrix ratios. -/
def common (μ lam : YoungDiagram) (r l : ℕ) : Dir (ribbons μ lam r l) → ℤ
  | .q | .s => 0
  | .u => lowest μ lam r l
  | .ratio v =>
    if SchurSupported μ (hookShape r l) lam then
      if lrCoeff μ (hookShape r l) lam = 1 then 0
      else ratioExponent (r - skewHEdges μ lam) (l - skewVEdges μ lam) v
    else 0

/-- **Stronger positivity in every scaled chamber.** After removing the
common unit every term has nonnegative exponents, and the specialization
at `q=s=0` is the LR multiplicity in the polynomial ring on the other
variables. The axes can retain every span and gap ratio independently. -/
theorem strong_axes (μ lam : YoungDiagram) (r l : ℕ) (D : Axes σ (ribbons μ lam r l)) :
    Strong D lam.size (multiplicity μ lam r l)
      (coefficient μ lam r l D / laurent (common μ lam r l ∘ D.dir)) := by
  by_cases hc : SchurSupported μ (hookShape r l) lam
  · rw [coefficient, dite_eq_left hc]
    by_cases h : lrCoeff μ (hookShape r l) lam = 1
    · have he : common μ lam r l = smoothUnit lam.size := by
        funext j
        cases j <;> simp [common, smoothUnit, lowest, hc, h]
      have hm : multiplicity μ lam r l = 1 := by
        rw [← multiplicity_eq] at h
        exact_mod_cast h
      rw [dite_eq_left h, he, hm]
      exact smooth_axes _ h (exists_linear h).choose_spec
    · let T := (exists_chart hc).choose
      have hl : T.lam = lam := (exists_chart hc).choose_spec.2.1
      have he : common μ lam r l = T.common := by
        funext j
        cases j <;> simp [common, Diagram.common, lowest, hc, h, hl]
      obtain ⟨P⟩ := Partition.exists_partition (r - skewHEdges μ lam) (l - skewVEdges μ lam)
      obtain ⟨k,hk⟩ := P.least_exists
      have ht := P.strong T D hk
      rw [P.minimum_eq_common T hk, hl] at ht
      rw [dite_eq_right h, he, multiplicity_choose hc]
      exact ht
  · have hm : multiplicity μ lam r l = 0 :=
      Nat.eq_zero_of_not_pos (fun h => hc ((supported_iff_tableau_count _ _ _).mpr h))
    rw [coefficient, dite_eq_right hc, zero_div, hm]
    exact ⟨.zero _, 0, by simp, by simp⟩

/-- **Equation (1) for all hook triples.** With `t=su`, divide the
saturated coefficient by `u^m`. The quotient has a mixed difference
expansion of order `2|λ|` with natural polynomial coefficients. At
`q=s=0` the quotient is the LR multiplicity independently of `u`. -/
theorem scaled_strong (μ lam : YoungDiagram) (r l : ℕ) :
    Strong (scaled (ribbons μ lam r l)) lam.size (multiplicity μ lam r l)
      (coefficient μ lam r l (scaled _) / indet (2 : Fin 3) ^ lowest μ lam r l) := by
  rw [← scaled_unit _ (common μ lam r l) rfl rfl rfl]
  exact strong_axes _ _ _ _ _

/-- **Equation (11) for all hook triples.** The mixed differences include
the independent span and gap ratios in addition to `q,s,u`. -/
theorem equivariant_strong (μ lam : YoungDiagram) (r l : ℕ) :
    Strong (equivariant (ribbons μ lam r l)) lam.size (multiplicity μ lam r l)
      (coefficient μ lam r l (equivariant _) / laurent (common μ lam r l)) :=
  strong_axes μ lam r l (equivariant _)

open MvPolynomial

/-- Evaluate the two copies in a mixed expansion at the characters and
their differences from one, using the natural-number algebra of the ring. -/
def evaluateDifferences {R : Type} [CommRing R] (x : σ → R)
    (H : MvPolynomial (σ ⊕ σ) ℕ) : R :=
  aeval (Sum.elim x (fun i => x i - 1)) H

/-- The order-`2N` expansion as a polynomial over `ℕ`. Its first copy
of the variables records the coefficients `H`, and its second copy
records the homogeneous powers of `q-1,s-1,u-1`. -/
theorem scaled_expansion (μ lam : YoungDiagram) (r l : ℕ) :
    ∃ H : MvPolynomial (Fin 3 ⊕ Fin 3) ℕ,
      H.IsWeightedHomogeneous differenceDegree (2 * lam.size) ∧
      coefficient μ lam r l (scaled _) = indet (2 : Fin 3) ^ lowest μ lam r l *
        evaluateDifferences indet H := by
  obtain ⟨H,hd,he⟩ := (scaled_strong μ lam r l).1.polynomial
  refine ⟨H,hd,?_⟩
  exact (mul_div_cancel₀ _ (pow_ne_zero _ (indet_ne_zero (2 : Fin 3)))).symm.trans
    (congrArg (indet (2 : Fin 3) ^ lowest μ lam r l * ·) he.symm)

/-- Exactness of the dilation power on support. The full polynomial is
`u^m` times a polynomial with value `c` at `q=s=0`. The quotient is not
divisible by `u`, since setting `u` to zero as well leaves `c > 0`. -/
theorem exact_lowest (hc : SchurSupported μ (hookShape r l) lam) :
    ∃ f : MvPolynomial (Fin 3) ℚ,
      coefficient μ lam r l (scaled _) =
        algebraMap _ (Rat (Fin 3)) (X 2 ^ lowest μ lam r l * f) ∧
      originMap (scaled (ribbons μ lam r l)) f = multiplicity μ lam r l ∧
      ¬ X 2 ∣ f := by
  obtain ⟨f,hf,hz⟩ := (scaled_strong μ lam r l).2
  refine ⟨f,?_,hz,?_⟩
  · rw [map_mul, map_pow, hf]
    exact (mul_div_cancel₀ _ (pow_ne_zero _ (indet_ne_zero (2 : Fin 3)))).symm
  · rintro ⟨g,rfl⟩
    have hu : originMap (scaled (ribbons μ lam r l)) (X 2) = X 2 := by
      rw [originMap, aeval_X]
      exact ite_eq_right (by change ¬((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1); decide)
    rw [map_mul, hu] at hz
    have he := congrArg (constantCoeff (σ := Fin 3) (R := ℚ)) hz
    simp only [map_mul, constantCoeff_X, zero_mul, map_natCast, multiplicity_eq] at he
    exact (ne_of_gt hc) he.symm

end SymFun.HookRibbon.Scaled
