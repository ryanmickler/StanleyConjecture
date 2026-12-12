import StanleyConj.UnionFibreHom
import StanleyConj.SmoothLagUnion
import StanleyConj.UnionFKProofs

/-!
# The equivariant Hom and the reduced union correspondence on the disjoint locus

The intertwining equations defining the chart incidence matrix hold on the
closure of the disjoint graph. Even when this matrix is singular, its column
for the unit detects that the output ideal is contained in both input ideals.
For disjoint inputs of the prescribed total length, the Chinese remainder
theorem upgrades this inclusion to equality. Combined with the isospectral
fibre calculation this proves the disjoint-open part of Appendix F, Theorem
F.1(iii), for the project's defining ideal `unionIdeal`. The underlying
disjoint factorization is Haiman, arXiv:math/0010246v2, Lemma 3.3.1.
The specialization argument also gives a necessary diagram-inclusion
condition at monomial points with overlapping support.
-/

open MvPolynomial Matrix
open scoped Matrix Classical

namespace UnionCorr.Isospectral

open SmoothLag WGA ChartBasis

noncomputable section

variable {μ ν lam : YoungDiagram} {z : TVar μ ν lam → ℂ}

/-- At a point of the reduced union correspondence of matching lengths,
every polynomial in the output ideal belongs to both input ideals. The
inclusion continues to hold when the inputs share support. -/
theorem pointIdeal_le_inf_of_mem_unionZeroLocus (e : Cell lam ≃ Cell μ ⊕ Cell ν)
    (h₁ : IsChartPoint μ (comp1 z)) (h₂ : IsChartPoint ν (comp2 z))
    (h : IsChartPoint lam (comp3 z)) (hz : z ∈ zeroLocus ℂ (unionIdeal μ ν lam)) :
    pointIdeal lam (comp3 z) ≤ pointIdeal μ (comp1 z) ⊓ pointIdeal ν (comp2 z) := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  have hET (d : Dir) : ET e z d = 0 := by
    rw [← ChartNum.eval_comp_X z, ← map_ET]
    ext b c
    exact hz _ (ET_mem_unionIdeal e d b c)
  have hs (d : Dir) : SemiconjBy (PT e z) (mulMat lam (comp3 z) d) (E (blk z d)) := by
    rw [SemiconjBy, OpenPoint.reindex_symm_apply]
    exact (sub_eq_zero.mp (hET d)).symm
  intro f hf
  have hzero : evalPair (mulMat lam (comp3 z) .x) (mulMat lam (comp3 z) .y) f = 0 := by
    rwa [pointIdeal_eq_ker h] at hf
  have he := OpenPoint.evalPair_semiconj (hs .x) (hs .y) f
  rw [hzero, Matrix.mul_zero, OpenPoint.evalPair_algEquiv] at he
  let A := evalPair (blk z .x) (blk z .y) f
  have hv : A *ᵥ v00 = 0 := by
    funext i
    obtain ⟨b, rfl⟩ := e.surjective i
    let c : Cell lam := ⟨(0, 0), lam.up_left_mem (Nat.zero_le _) (Nat.zero_le _) b.2⟩
    have hcol (j : Cell lam) : PT e z j c = v00 (e j) := by
      simp [PT, mvOf, cellPow, c]
    have hv' := congrArg (fun M : Matrix (Cell lam) (Cell lam) ℂ => M b c) he.symm
    change (E A * PT e z) b c = 0 at hv'
    rw [Matrix.mul_apply] at hv'
    simp only [hcol, E, OpenPoint.reindex_symm_apply, Matrix.submatrix_apply] at hv'
    change (∑ j, A (e b) j * v00 j) = 0
    exact (e.sum_comp fun j => A (e b) j * v00 j).symm.trans hv'
  change evalPair (blk z .x) (blk z .y) f *ᵥ v00 = 0 at hv
  rw [blk, blk, evalPair_fromBlocks, fromBlocks_mulVec] at hv
  have hv₁ := congrArg (fun w => w ∘ Sum.inl) hv
  have hv₂ := congrArg (fun w => w ∘ Sum.inr) hv
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add] at hv₁ hv₂
  exact ⟨mem_pointIdeal_of_mulVec h₁ hv₁, mem_pointIdeal_of_mulVec h₂ hv₂⟩

/-- On the disjoint-input open set the reduced union correspondence is the
graph of intersection. The prescribed total colength and additivity under
Chinese remaindering turn incidence into equality of the plane ideals. -/
theorem mem_unionZeroLocus_iff_eq_inf_of_disjoint (e : Cell lam ≃ Cell μ ⊕ Cell ν)
    (h₁ : IsChartPoint μ (comp1 z)) (h₂ : IsChartPoint ν (comp2 z)) (h : IsChartPoint lam (comp3 z))
    (hc : IsCoprime (pointIdeal μ (comp1 z)) (pointIdeal ν (comp2 z))) :
    z ∈ zeroLocus ℂ (unionIdeal μ ν lam) ↔
      pointIdeal lam (comp3 z) = pointIdeal μ (comp1 z) ⊓ pointIdeal ν (comp2 z) := by
  constructor
  · intro hz
    let L := pointIdeal μ (comp1 z)
    let M := pointIdeal ν (comp2 z)
    let I := pointIdeal lam (comp3 z)
    let bL := (chart_monomialBasis μ _ h₁).1.basis
    let bM := (chart_monomialBasis ν _ h₂).1.basis
    let bI := (chart_monomialBasis lam _ h).1.basis
    let : Module.Finite ℂ (Plane ⧸ I) := Module.Finite.of_basis bI
    let : Module.Finite ℂ (Plane ⧸ L) := Module.Finite.of_basis bL
    let : Module.Finite ℂ (Plane ⧸ M) := Module.Finite.of_basis bM
    apply ideal_eq_of_le_of_finrank_eq (K := ℂ) (pointIdeal_le_inf_of_mem_unionZeroLocus e h₁ h₂ h hz)
    rw [Module.finrank_eq_card_basis bI, (quotientInfAlgEquiv ℂ L M hc).toLinearEquiv.finrank_eq,
      Module.finrank_prod, Module.finrank_eq_card_basis bL, Module.finrank_eq_card_basis bM,
      ← Fintype.card_sum]
    exact Fintype.card_congr e
  · intro he f hf
    exact mem_vanishingIdeal_iff.mp hf z ⟨h₁, h₂, h, hc.sup_eq, he⟩

/-- Passing from chart coordinates to the represented family recovers the
plane ideal of the given coordinate tuple. -/
private theorem chartFamilyIdeal_of_coordinates {ρ : YoungDiagram} {w : ChartVar ρ → ℂ}
    (hw : IsChartPoint ρ w) :
    (chartFamilyEquiv ρ ((chartHomEquiv ρ).symm ⟨w, hw⟩)).1 = pointIdeal ρ w := by
  change pointIdeal ρ (chartHomEquiv ρ ((chartHomEquiv ρ).symm ⟨w, hw⟩)).1 = _
  rw [Equiv.apply_symm_apply]

/-- Appendix F, Theorem F.1(iii) over the disjoint-input open. A triple of
matching lengths lies on the reduced union correspondence exactly when the
scheme-theoretic product of its input fibres is contained in its output fibre. -/
theorem mem_unionZeroLocus_iff_fibre_containment_of_disjoint
    (e : Cell lam ≃ Cell μ ⊕ Cell ν)
    (h₁ : IsChartPoint μ (comp1 z)) (h₂ : IsChartPoint ν (comp2 z)) (h : IsChartPoint lam (comp3 z))
    (hc : IsCoprime (pointIdeal μ (comp1 z)) (pointIdeal ν (comp2 z))) :
    z ∈ zeroLocus ℂ (unionIdeal μ ν lam) ↔
      orderedSpectrumFibreIdeal lam (Cell μ ⊕ Cell ν) ((chartHomEquiv lam).symm ⟨comp3 z, h⟩) ≤
        orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν) ((chartHomEquiv μ).symm ⟨comp1 z, h₁⟩)
          ((chartHomEquiv ν).symm ⟨comp2 z, h₂⟩) := by
  rw [mem_unionZeroLocus_iff_eq_inf_of_disjoint e h₁ h₂ h hc,
    orderedSpectrumFibreIdeal_le_product_iff_eq_inf _ _ _ _ rfl rfl]
  · simp only [chartFamilyIdeal_of_coordinates]
  · simpa only [chartFamilyIdeal_of_coordinates] using hc

/-- For a disjoint triple of compatible lengths the equivariant Hom has
dimension one exactly on the reduced union correspondence defined by
`unionIdeal`. This compares the two sides of Appendix F, Theorem F.1(iii)
on the disjoint-input open set. -/
theorem finrank_orderedFibreHom_eq_indicator_union_of_disjoint
    (e : Cell lam ≃ Cell μ ⊕ Cell ν)
    (h₁ : IsChartPoint μ (comp1 z)) (h₂ : IsChartPoint ν (comp2 z)) (h : IsChartPoint lam (comp3 z))
    (hc : IsCoprime (pointIdeal μ (comp1 z)) (pointIdeal ν (comp2 z))) :
    Module.finrank ℂ (orderedFibreHom (Cell μ) (Cell ν)
      ((chartHomEquiv lam).symm ⟨comp3 z, h⟩) ((chartHomEquiv μ).symm ⟨comp1 z, h₁⟩)
      ((chartHomEquiv ν).symm ⟨comp2 z, h₂⟩)) =
        if z ∈ zeroLocus ℂ (unionIdeal μ ν lam) then 1 else 0 := by
  rw [finrank_orderedFibreHom _ _ _ rfl rfl,
    mem_unionZeroLocus_iff_fibre_containment_of_disjoint e h₁ h₂ h hc]

/-- The origin of a monomial chart represents its monomial ideal. Its two
multiplication matrices commute because each shifts the cell index in one
coordinate and sends cells outside the diagram to zero. -/
theorem origin_isChartPoint (ρ : YoungDiagram) : IsChartPoint ρ (0 : ChartVar ρ → ℂ) := by
  change mulMat ρ 0 .x * mulMat ρ 0 .y = mulMat ρ 0 .y * mulMat ρ 0 .x
  ext b c
  have he : (ChartNum.eAt ρ c.1 : Cell ρ → ℂ) = Pi.single c 1 := by
    funext j
    by_cases hj : j = c
    · subst j
      simp only [ChartNum.eAt, Pi.single_eq_same, ↓reduceIte]
    · simp only [ChartNum.eAt, if_neg (fun hv => hj (Subtype.ext hv)), Pi.single_eq_of_ne hj]
  have hstep (d d' : Dir) :
      (mulMat ρ (0 : ChartVar ρ → ℂ) d * mulMat ρ 0 d') *ᵥ ChartNum.eAt ρ c.1 =
        ChartNum.eAt ρ (step d (step d' c.1)) := by
    rw [← Matrix.mulVec_mulVec, ChartNum.mulMat_zero_mulVec_eAt, ChartNum.mulMat_zero_mulVec_eAt]
  have hv := (hstep .x .y).trans (hstep .y .x).symm
  rw [he, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hv
  exact congrFun hv b

/-- The chart-origin ideal contains the monomial of a box precisely when
that box is outside the corresponding Young diagram. This includes the
empty diagram, whose plane ideal is the unit ideal. -/
theorem cellMono_mem_origin_ideal_iff (ρ : YoungDiagram) (b : ℕ × ℕ) :
    cellMono b ∈ pointIdeal ρ (0 : ChartVar ρ → ℂ) ↔ b ∉ ρ.cells := by
  have hc := origin_isChartPoint ρ
  have hv : evalPair (mulMat ρ (0 : ChartVar ρ → ℂ) .x) (mulMat ρ 0 .y) (cellMono b) *ᵥ
      ChartNum.eAt ρ (0, 0) = ChartNum.eAt ρ b := by
    change evalHom hc (cellMono b) *ᵥ _ = _
    rw [OpenPoint.evalHom_cellMono (M := mulMat ρ 0) hc]
    exact ChartNum.piCol_zero ρ b
  constructor
  · intro hb hmem
    have hzero : evalPair (mulMat ρ (0 : ChartVar ρ → ℂ) .x) (mulMat ρ 0 .y) (cellMono b) = 0 := by
      rwa [pointIdeal_eq_ker hc] at hb
    rw [hzero, Matrix.zero_mulVec] at hv
    have hval := congrFun hv (⟨b, hmem⟩ : Cell ρ)
    simp [ChartNum.eAt] at hval
  · intro hb
    apply mem_pointIdeal_of_mulVec hc
    change _ *ᵥ ChartNum.eAt ρ (0, 0) = 0
    rw [hv]
    funext j
    simp [ChartNum.eAt, show j.1 ≠ b from fun he => hb (he ▸ j.2)]

/-- A torus-fixed triple on the union correspondence has both input
diagrams contained in the output diagram. This necessary condition follows
from specialization of the incidence equations, including at collisions. -/
theorem diagrams_le_of_onUnion (hs : lam.size = μ.size + ν.size) (hon : OnUnion μ ν lam) :
    μ ≤ lam ∧ ν ≤ lam := by
  let e : Cell lam ≃ Cell μ ⊕ Cell ν := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_sum, Fintype.card_coe, YoungDiagram.size] using hs)
  have hz : (0 : TVar μ ν lam → ℂ) ∈ zeroLocus ℂ (unionIdeal μ ν lam) := fun f hf => by
    simpa only [aeval_eq_eval, eval_zero] using hon f hf
  have h := pointIdeal_le_inf_of_mem_unionZeroLocus e
    (z := (0 : TVar μ ν lam → ℂ)) (origin_isChartPoint μ) (origin_isChartPoint ν)
    (origin_isChartPoint lam) hz
  have hle (ρ : YoungDiagram) (hi : pointIdeal lam (0 : ChartVar lam → ℂ) ≤ pointIdeal ρ 0) :
      ρ ≤ lam := by
    intro b hb
    by_contra hnot
    exact ((cellMono_mem_origin_ideal_iff ρ b).mp (hi ((cellMono_mem_origin_ideal_iff lam b).mpr hnot))) hb
  exact ⟨hle μ (h.trans inf_le_left), hle ν (h.trans inf_le_right)⟩

/-- The localized geometric structure coefficient in Statement F_K vanishes
whenever one input diagram fails to fit inside the output. This uses the
defining tangent-cone class and the incidence equations alone. -/
theorem corrRestrK_eq_zero_of_not_diagrams_le (h : ¬ (μ ≤ lam ∧ ν ≤ lam)) :
    corrRestrK μ ν lam = 0 := by
  rw [corrRestrK]
  split_ifs with hs
  · rw [FKProofs.kEval_kTC_of_not_onUnion (fun hon => h (diagrams_le_of_onUnion hs hon)), zero_div]
  · rfl

end
end UnionCorr.Isospectral
