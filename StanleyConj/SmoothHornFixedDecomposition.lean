import StanleyConj.SmoothHornFixedSplit
import StanleyConj.SmoothUnionGraph

/-!
# A common binary split for the three sides

For §3, Lemma 5 of `notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026), cycle
addition gives one list of support ordinates for both inputs and the
output. We combine the three binary splittings at the same ordinate.
The resulting disjoint graph hypotheses allow the separate étale
argument to compare tangent spaces.
-/

noncomputable section
namespace UnionCorr.StanleySmooth.Horn
open MvPolynomial Isospectral

variable {μ ν lam : YoungDiagram}

/-- Expressing a chart point via the chart family equivalence gives its
original plane ideal, over ℂ. -/
theorem chart_plane_ideal {ρ : YoungDiagram} {v : ChartVar ρ → ℂ}
    (hv : IsChartPoint ρ v) :
    (chartFamilyEquiv ρ ((chartHomEquiv ρ).symm ⟨v,hv⟩)).1 = pointIdeal ρ v := by
  change pointIdeal ρ ((chartHomEquiv ρ) ((chartHomEquiv ρ).symm ⟨v,hv⟩)).1 = _
  rw [Equiv.apply_symm_apply]

/-- Cycle addition gives a single list of distinct support points and
positive total multiplicity at each. The output multiplicities are the
sums of the two input multiplicities. -/
theorem union_spectra {z : TVar μ ν lam → ℂ}
    (hz : z ∈ zeroLocus ℂ (unionIdeal μ ν lam)) :
    ∃ (n : ℕ) (P : Fin n → Fin 2 → ℂ) (a b : Fin n → ℕ),
      Function.Injective P ∧ (∀ i, 0 < a i + b i) ∧
      HasOrderedSpectrum (pointIdeal μ (comp1 z)) (fun t : (i : Fin n) × Fin (a i) => P t.1) ∧
      HasOrderedSpectrum (pointIdeal ν (comp2 z)) (fun t : (i : Fin n) × Fin (b i) => P t.1) ∧
      HasOrderedSpectrum (pointIdeal lam (comp3 z))
        (fun t : (i : Fin n) × Fin (a i + b i) => P t.1) := by
  obtain ⟨h₁,h₂,h₃⟩ := chart_points_of_closed_union hz
  have hcycle := (mem_zeroLocus_cycleAdditionIdeal_iff h₁ h₂ h₃).mp
    (fun f hf => hz f (cycleAdditionIdeal_le_unionIdeal μ ν lam hf))
  obtain ⟨n,P,a,b,hp,hpos,ha,hb⟩ := exists_grouped_input_spectra
    ((chartHomEquiv μ).symm ⟨comp1 z,h₁⟩) ((chartHomEquiv ν).symm ⟨comp2 z,h₂⟩)
  have hc := (cycle_add_iff_grouped_output ((chartHomEquiv lam).symm ⟨comp3 z,h₃⟩)
    _ _ P a b ha hb).mp hcycle
  rw [chart_plane_ideal h₁] at ha
  rw [chart_plane_ideal h₂] at hb
  rw [chart_plane_ideal h₃] at hc
  exact ⟨n,P,a,b,hp,hpos,ha,hb,hc⟩

/-- Combining three fixed chart points gives a triple with precisely
the required vanishing of nonzero abscissa weights. -/
theorem fixed_sum {x : ChartVar μ → ℂ} {y : ChartVar ν → ℂ} {z : ChartVar lam → ℂ}
    (hx : XFixed μ x) (hy : XFixed ν y) (hz : XFixed lam z) :
    XFixedTriple (μ := μ) (ν := ν) (lam := lam) (Sum.elim x (Sum.elim y z)) := by
  rintro (i|i|i)
  · exact hx i
  · exact hy i
  · exact hz i

/-- With at least two support ordinates the common first ordinate
determines disjoint factors on all three sides. Multiplicity addition
holds both at this ordinate and on its complement. -/
theorem fixed_split_many {z : TVar μ ν lam → ℂ}
    (hz : z ∈ zeroLocus ℂ (unionIdeal μ ν lam)) (hf : XFixedTriple z)
    {n : ℕ} {P : Fin (n+1) → Fin 2 → ℂ} {a b : Fin (n+1) → ℕ}
    (hn : 0 < n) (hy : Function.Injective (fun i => P i 1))
    (hpos : ∀ i, 0 < a i + b i)
    (ha : HasOrderedSpectrum (pointIdeal μ (comp1 z))
      (fun t : (i : Fin (n+1)) × Fin (a i) => P t.1))
    (hb : HasOrderedSpectrum (pointIdeal ν (comp2 z))
      (fun t : (i : Fin (n+1)) × Fin (b i) => P t.1))
    (hc : HasOrderedSpectrum (pointIdeal lam (comp3 z))
      (fun t : (i : Fin (n+1)) × Fin (a i + b i) => P t.1)) :
    ∃ (μ₁ ν₁ lam₁ μ₂ ν₂ lam₂ : YoungDiagram) (x : TVar μ₁ ν₁ lam₁ → ℂ)
        (y : TVar μ₂ ν₂ lam₂ → ℂ), FixedSplit z x y := by
  obtain ⟨h₁,h₂,h₃⟩ := chart_points_of_closed_union hz
  have hsep (i : Fin n) : P 0 1 ≠ P i.succ 1 :=
    fun he => Fin.succ_ne_zero i (hy he).symm
  obtain ⟨hf₁, hf₂, hf₃⟩ := hf.components
  obtain ⟨A⟩ := split_chart h₁ hf₁ (grouped_succ ha) (fun _ j => hsep j.1)
  obtain ⟨B⟩ := split_chart h₂ hf₂ (grouped_succ hb) (fun _ j => hsep j.1)
  obtain ⟨C⟩ := split_chart h₃ hf₃ (grouped_succ (a := fun i => a i + b i) hc)
    (fun _ j => hsep j.1)
  refine ⟨A.left,B.left,C.left,A.right,B.right,C.right,
    Sum.elim A.x (Sum.elim B.x C.x),Sum.elim A.y (Sum.elim B.y C.y),
    ⟨A.sizes,B.sizes,C.sizes,?_,?_,?_,?_,fixed_sum A.hx B.hx C.hx,
      fixed_sum A.hy B.hy C.hy,A.cols,B.cols,C.cols,A.graph,B.graph,C.graph,?_,?_,?_,?_⟩⟩
  · simp only [A.sx,B.sx,C.sx,Fintype.card_fin]
  · simp only [A.sy,B.sy,C.sy,Fintype.card_sigma,Fintype.card_fin,Finset.sum_add_distrib]
  · rw [C.sx,Fintype.card_fin]
    exact hpos 0
  · rw [C.sy,Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨⟨0,hn⟩, Finset.mem_univ _, hpos _⟩
  · exact coprime_y C.px A.py (fun _ j => hsep j.1)
  · exact coprime_y C.px B.py (fun _ j => hsep j.1)
  · exact (coprime_y A.px C.py (fun _ j => hsep j.1)).symm
  · exact (coprime_y B.px C.py (fun _ j => hsep j.1)).symm

/-- A fixed point with positive output size either has one support point
and is translated from the chart origin, or splits into two nonempty
outputs with disjoint support and additive columns. -/
theorem fixed_decomposition {z : TVar μ ν lam → ℂ} (hp : 0 < lam.size)
    (hz : z ∈ zeroLocus ℂ (unionIdeal μ ν lam)) (hf : XFixedTriple z) :
    (∃ P : Fin 2 → ℂ, P 0 = 0 ∧ relativeTrace μ ν lam z = 0 ∧
      (pointIdeal μ (comp1 z)).map (planeTranslation P).toRingEquiv.toRingHom = pointIdeal μ 0 ∧
      (pointIdeal ν (comp2 z)).map (planeTranslation P).toRingEquiv.toRingHom = pointIdeal ν 0 ∧
      (pointIdeal lam (comp3 z)).map (planeTranslation P).toRingEquiv.toRingHom = pointIdeal lam 0) ∨
      ∃ (μ₁ ν₁ lam₁ μ₂ ν₂ lam₂ : YoungDiagram) (x : TVar μ₁ ν₁ lam₁ → ℂ)
        (y : TVar μ₂ ν₂ lam₂ → ℂ), FixedSplit z x y := by
  obtain ⟨h₁,h₂,h₃⟩ := chart_points_of_closed_union hz
  obtain ⟨hf₁, hf₂, hf₃⟩ := hf.components
  have hd₁ := (fixed_iff_doubling h₁).mp hf₁
  have hd₂ := (fixed_iff_doubling h₂).mp hf₂
  have hd₃ := (fixed_iff_doubling h₃).mp hf₃
  have b₁ := (chart_monomialBasis _ _ h₁).1
  have b₂ := (chart_monomialBasis _ _ h₂).1
  have b₃ := (chart_monomialBasis _ _ h₃).1
  obtain ⟨n,P,a,b,hinj,hpos,ha,hb,hc⟩ := union_spectra hz
  have hx := grouped_zero_x (a := fun i => a i + b i) hd₃ b₃ hc hpos
  cases n with
  | zero =>
    have he := spectrum_card hc b₃
    simp only [Fintype.card_sigma, Finset.univ_eq_empty, Finset.sum_empty] at he
    exact False.elim ((Nat.ne_of_lt hp) he)
  | succ n =>
    cases n with
    | zero =>
      have ha' := one_group ha
      have hb' := one_group hb
      have hc' := one_group (a := fun i => a i + b i) hc
      refine Or.inl ⟨P 0,hx 0,?_,translated_punctual (hx 0) hd₁ b₁ ha',
        translated_punctual (hx 0) hd₂ b₂ hb',translated_punctual (hx 0) hd₃ b₃ hc'⟩
      rw [relativeTrace, trace_y_punctual h₁ ha', trace_y_punctual h₂ hb']
      ring
    | succ n =>
      exact Or.inr (fixed_split_many hz hf (Nat.succ_pos n)
        (grouped_y_injective hinj hx) hpos ha hb hc)

end UnionCorr.StanleySmooth.Horn
