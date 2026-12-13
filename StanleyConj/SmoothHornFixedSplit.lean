import StanleyConj.SmoothHornFixedPunctual

/-!
# Splitting one fixed chart

We separate the first ordinate from all the others by adjoining the two
block equations in the ordinate variable, then compute the multiplicities
and column counts of the resulting chart points. See §3, Lemma 5 of
`notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026).
-/

noncomputable section
namespace UnionCorr.StanleySmooth.Horn
open MvPolynomial Module Isospectral Window.AidealAux

variable {ρ : YoungDiagram} {I J : Ideal Plane} {α β : Type} [Fintype α] [Fintype β]

/-- Adding the product of the ordinate equations of any block of labels
preserves invariance under abscissa scaling. -/
theorem fixed_addEquation (h : I.map doubleX.toRingEquiv.toRingHom = I)
    (P : α → Fin 2 → ℂ) :
    (addEquation I (blockEquation (X 1) P)).map doubleX.toRingEquiv.toRingHom =
      addEquation I (blockEquation (X 1) P) := by
  have he : doubleX.toRingEquiv.toRingHom (blockEquation (X 1) P) =
      blockEquation (X 1) P := by
    change scaleP ![2,1] _ = _
    simp [blockEquation, scaleP]
  rw [addEquation, Ideal.map_sup, h, Ideal.map_span, Set.image_singleton,he]

/-- Disjoint sets of ordinates give comaximal ideals. The two block
polynomials in the ordinate are already relatively prime. -/
theorem coprime_y {P : α → Fin 2 → ℂ} {Q : β → Fin 2 → ℂ}
    (hp : HasOrderedSpectrum I P) (hq : HasOrderedSpectrum J Q)
    (hsep : ∀ i j, P i 1 ≠ Q j 1) : IsCoprime I J := by
  have hu (i : α) (j : β) : IsUnit (eval (P i) (X 1) - eval (Q j) (X 1)) := by
    rw [eval_X, eval_X, isUnit_iff_ne_zero]
    exact sub_ne_zero.mpr (hsep i j)
  exact isCoprime_of_mem (isCoprime_blockEquation (X 1) P Q hu)
    (hp.blockEquation_mem (X 1)) (hq.blockEquation_mem (X 1))

/-- The fixed disjoint chart points with the two prescribed spectra,
together with their chart dimensions and additive column counts. -/
structure SplitChart (z : ChartVar ρ → ℂ) (P : α → Fin 2 → ℂ) (Q : β → Fin 2 → ℂ) where
  left : YoungDiagram
  right : YoungDiagram
  x : ChartVar left → ℂ
  y : ChartVar right → ℂ
  graph : Sum.elim x (Sum.elim y z) ∈ unionSet left right ρ
  hx : XFixed left x
  hy : XFixed right y
  cols : ∀ j, ρ.colLen j = left.colLen j + right.colLen j
  sizes : ρ.size = left.size + right.size
  sx : left.size = Fintype.card α
  sy : right.size = Fintype.card β
  px : HasOrderedSpectrum (pointIdeal left x) P
  py : HasOrderedSpectrum (pointIdeal right y) Q

/-- The two ordinate blocks split a fixed chart into disjoint smaller
charts. Each block ideal has the specified spectrum and hence the
specified colength. Either input block may be empty. -/
theorem split_chart {P : α → Fin 2 → ℂ} {Q : β → Fin 2 → ℂ}
    {z : ChartVar ρ → ℂ} (hz : IsChartPoint ρ z) (hf : XFixed ρ z)
    (hs : HasOrderedSpectrum (pointIdeal ρ z) (Sum.elim P Q))
    (hsep : ∀ i j, P i 1 ≠ Q j 1) : Nonempty (SplitChart z P Q) := by
  have hu (i : α) (j : β) : IsUnit (eval (P i) (X 1) - eval (Q j) (X 1)) := by
    rw [eval_X, eval_X, isUnit_iff_ne_zero]
    exact sub_ne_zero.mpr (hsep i j)
  let A := addEquation (pointIdeal ρ z) (blockEquation (X 1) P)
  let B := addEquation (pointIdeal ρ z) (blockEquation (X 1) Q)
  have ha : HasOrderedSpectrum A P := (hs.split (X 1) hu).1
  have hb : HasOrderedSpectrum B Q := (hs.split (X 1) hu).2
  have hc := coprime_y ha hb hsep
  have he : A ⊓ B = pointIdeal ρ z :=
    addEquation_inf_addEquation (isCoprime_blockEquation (X 1) _ _ hu) (by
      rw [← blockEquation_sumElim]
      exact hs.blockEquation_mem _)
  let := ha.finite
  let := hb.finite
  obtain ⟨ρ₁,b₁⟩ := exists_monomialBasisOf A
  obtain ⟨ρ₂,b₂⟩ := exists_monomialBasisOf B
  obtain ⟨x,⟨hx,he₁⟩,-⟩ := chart_of_monomialBasis ρ₁ A b₁
  obtain ⟨y,⟨hy,he₂⟩,-⟩ := chart_of_monomialBasis ρ₂ B b₂
  have hd := (fixed_iff_doubling hz).mp hf
  have hcol := colLen_inf (ρ := ρ) hc (fixed_addEquation hd P) (fixed_addEquation hd Q)
    (by rw [he]; exact hd) b₁ b₂ (by rw [he]; exact (chart_monomialBasis ρ z hz).1)
  have hs₁ := (spectrum_card ha b₁).symm
  have hs₂ := (spectrum_card hb b₂).symm
  have hsize := (spectrum_card hs (chart_monomialBasis ρ z hz).1).symm
  rw [Fintype.card_sum, ← hs₁, ← hs₂] at hsize
  refine ⟨⟨ρ₁,ρ₂,x,y,?_,?_,?_,hcol,hsize,hs₁,hs₂,?_,?_⟩⟩
  · refine ⟨hx,hy,hz,?_,?_⟩
    · change pointIdeal ρ₁ x ⊔ pointIdeal ρ₂ y = ⊤
      rw [he₁,he₂]
      exact Ideal.isCoprime_iff_sup_eq.mp hc
    · change pointIdeal ρ z = pointIdeal ρ₁ x ⊓ pointIdeal ρ₂ y
      rw [he₁,he₂,he]
  · rw [fixed_iff_doubling hx, he₁]
    exact fixed_addEquation hd P
  · rw [fixed_iff_doubling hy, he₂]
    exact fixed_addEquation hd Q
  · rw [he₁]
    exact ha
  · rw [he₂]
    exact hb

variable {n : ℕ}

/-- A grouped spectrum with one support point is the ordinary punctual
spectrum, including at multiplicity zero. -/
theorem one_group {P : Fin 1 → Fin 2 → ℂ} {a : Fin 1 → ℕ}
    (hs : HasOrderedSpectrum I (fun t : (i : Fin 1) × Fin (a i) => P t.1)) :
    HasOrderedSpectrum I (fun _ : Fin (a 0) => P 0) := by
  refine ⟨hs.finite, hs.free, fun f => ?_⟩
  rw [hs.charpoly_eq]
  simp only [orderedPolynomial, Fintype.prod_sigma, Fin.prod_univ_one]

/-- After singling out the first support point, the remaining labels are
indexed by the tail of the multiplicity list. -/
theorem grouped_succ {P : Fin (n+1) → Fin 2 → ℂ} {a : Fin (n+1) → ℕ}
    (hs : HasOrderedSpectrum I (fun t : (i : Fin (n+1)) × Fin (a i) => P t.1)) :
    HasOrderedSpectrum I (Sum.elim (fun _ : Fin (a 0) => P 0)
      (fun t : (i : Fin n) × Fin (a i.succ) => P t.1.succ)) := by
  refine ⟨hs.finite, hs.free, fun f => ?_⟩
  rw [hs.charpoly_eq, orderedPolynomial_sumElim]
  simp only [orderedPolynomial, Fintype.prod_sigma, Fin.prod_univ_succ]

/-- All labels of a grouped spectrum with positive multiplicities have
abscissa zero on the fixed locus. Thus distinct support points are
separated by the ordinate alone. -/
theorem grouped_zero_x {P : Fin n → Fin 2 → ℂ} {a : Fin n → ℕ}
    (h : I.map doubleX.toRingEquiv.toRingHom = I) (b : MonomialBasisOf ρ I)
    (hs : HasOrderedSpectrum I (fun t : (i : Fin n) × Fin (a i) => P t.1))
    (hp : ∀ i, 0 < a i) (i : Fin n) : P i 0 = 0 :=
  spectrum_zero_x h b hs ⟨i,0,hp i⟩

/-- Distinct support labels on the ordinate axis have distinct ordinates. -/
theorem grouped_y_injective {P : Fin n → Fin 2 → ℂ} (h : Function.Injective P)
    (hx : ∀ i, P i 0 = 0) : Function.Injective (fun i => P i 1) := by
  intro i j he
  apply h
  funext k
  fin_cases k
  · exact (hx i).trans (hx j).symm
  · exact he

end UnionCorr.StanleySmooth.Horn
