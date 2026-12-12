import StanleyConj.SmoothHornTranslation
import StanleyConj.SmoothHornDerivation
import StanleyConj.UnionChartBasis

/-!
# Switching the two coordinate orientations

For §4 of `notes/smoothness_horn_resolvent.md` (11 December 2026), exchanging
abscissa and ordinate acts by a permutation on each chart. It transports
the disjoint graph and the tangent equations of its reduced closure.
The trace pairing changes sign, which preserves isotropy.
-/

noncomputable section
namespace UnionCorr.StanleySmooth.Horn
open MvPolynomial WGA Matrix ChartBasis
variable {μ ν lam ρ : YoungDiagram}

/-- Swapping the exponents identifies the two bases of monomials. -/
def swapCells (ρ : YoungDiagram) : Cell ρ.transpose ≃ Cell ρ where
  toFun c := ⟨c.val.swap, YoungDiagram.mem_transpose.mp c.property⟩
  invFun c := ⟨c.val.swap, YoungDiagram.mem_transpose.mpr c.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The two coordinate directions of the plane are interchanged. -/
def flipDir : Dir → Dir
  | .x => .y
  | .y => .x

/-- Stepping then swapping agrees with stepping in the other direction. -/
theorem flip_step (d : Dir) (a : ℕ × ℕ) :
    (step d a).swap = step (flipDir d) a.swap := by cases d <;> rfl

/-- A chart border entry in the transposed diagram is a border entry
in the opposite coordinate direction of the original chart. -/
def swapVar (ρ : YoungDiagram) (q : ChartVar ρ.transpose) : ChartVar ρ :=
  ⟨(flipDir q.1.1, swapCells ρ q.1.2.1, swapCells ρ q.1.2.2), by
    intro h
    apply q.property
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, flip_step]
    exact h⟩

/-- After relabeling the monomial basis, the multiplication matrices
are precisely the original matrices in reverse order. -/
theorem mulMat_swapVar (z : ChartVar ρ → ℂ) (d : Dir) :
    mulMat ρ.transpose (z ∘ swapVar ρ) d =
      reindexAlgEquiv ℂ ℂ (swapCells ρ).symm (mulMat ρ z (flipDir d)) := by
  ext b c
  rw [coe_reindexAlgEquiv, reindex_apply, submatrix_apply, Equiv.symm_symm]
  have he : step d c.val ∈ ρ.transpose.cells ↔
      step (flipDir d) (swapCells ρ c).val ∈ ρ.cells := by
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, flip_step, YoungDiagram.mem_cells]
    rfl
  have hb : (swapCells ρ b).val = step (flipDir d) (swapCells ρ c).val ↔
      b.val = step d c.val := by
    change b.val.swap = step _ c.val.swap ↔ _
    rw [← flip_step, Prod.swap_inj]
  by_cases h : step d c.val ∈ ρ.transpose.cells
  · rw [mulMat, mulMat, dif_neg (not_not.mpr h), dif_neg (not_not.mpr (he.mp h))]
    simp only [hb]
  · rw [mulMat, mulMat, dif_pos h, dif_pos (mt he.mpr h)]
    rfl

/-- Commuting matrices give commuting matrices after switching axes. -/
theorem chart_swap {z : ChartVar ρ → ℂ} (hz : IsChartPoint ρ z) :
    IsChartPoint ρ.transpose (z ∘ swapVar ρ) := by
  rw [IsChartPoint, mulMat_swapVar, mulMat_swapVar, ← map_mul, ← map_mul]
  exact congrArg _ hz.symm

/-- The coordinate automorphism of the polynomial ring of the plane. -/
def flipPlane : Plane ≃+* Plane := (renameEquiv ℂ (Equiv.swap 0 1)).toRingEquiv

/-- The kernel of evaluation on the transformed commuting pair is the
inverse image of the original point ideal under the coordinate switch. -/
theorem ideal_swap {z : ChartVar ρ → ℂ} (hz : IsChartPoint ρ z) :
    pointIdeal ρ.transpose (z ∘ swapVar ρ) = Ideal.comap flipPlane (pointIdeal ρ z) := by
  let e := reindexAlgEquiv ℂ ℂ (swapCells ρ).symm
  let a : Plane ≃ₐ[ℂ] Plane := renameEquiv ℂ (Equiv.swap 0 1)
  have he : ev (chart_swap hz) = e.toAlgHom.comp ((ev hz).comp a.toAlgHom) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [a, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, renameEquiv_apply, rename_X]
    fin_cases i
    · change ev (chart_swap hz) (dirVar .x) = e (ev hz (dirVar .y))
      rw [ev_dirVar, ev_dirVar, mulMat_swapVar]
      rfl
    · change ev (chart_swap hz) (dirVar .y) = e (ev hz (dirVar .x))
      rw [ev_dirVar, ev_dirVar, mulMat_swapVar]
      rfl
  rw [pointIdeal_eq_ker (chart_swap hz), pointIdeal_eq_ker hz, he]
  ext f
  rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
  exact map_eq_zero_iff e e.injective

/-- Swap the coordinates in all three Hilbert charts simultaneously. -/
def swapTriple (μ ν lam : YoungDiagram) :
    TVar μ.transpose ν.transpose lam.transpose → TVar μ ν lam :=
  Sum.map (swapVar μ) (Sum.map (swapVar ν) (swapVar lam))

/-- Pullback under a plane automorphism preserves comaximality. -/
theorem comap_sup {I J : Ideal Plane} (e : Plane ≃+* Plane) (h : I ⊔ J = ⊤) :
    Ideal.comap e I ⊔ Ideal.comap e J = ⊤ := by
  have hmap (K : Ideal Plane) : Ideal.comap e K = Ideal.map e.symm.toRingHom K := by
    exact (Ideal.map_comap_of_equiv e.symm).symm
  rw [hmap, hmap, ← Ideal.map_sup, h, Ideal.map_top]

/-- A disjoint graph point maps to a disjoint graph point since plane
automorphisms preserve ideal sums and intersections. -/
theorem union_swap {z : TVar μ ν lam → ℂ} (hz : z ∈ unionSet μ ν lam) :
    z ∘ swapTriple μ ν lam ∈ unionSet μ.transpose ν.transpose lam.transpose := by
  have he1 : comp1 (z ∘ swapTriple μ ν lam) = comp1 z ∘ swapVar μ := rfl
  have he2 : comp2 (z ∘ swapTriple μ ν lam) = comp2 z ∘ swapVar ν := rfl
  have he3 : comp3 (z ∘ swapTriple μ ν lam) = comp3 z ∘ swapVar lam := rfl
  unfold unionSet
  simp only [Set.mem_ofPred_eq]
  rw [he1, he2, he3]
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hz
  refine ⟨chart_swap h₁, chart_swap h₂, chart_swap h₃, ?_, ?_⟩
  · rw [ideal_swap h₁, ideal_swap h₂, comap_sup _ h₄]
  · rw [ideal_swap h₁, ideal_swap h₂, ideal_swap h₃, h₅, Ideal.comap_inf]

/-- Pulling back a union equation by the coordinate switch yields
a union equation on the original chart. -/
theorem equation_swap {f : Flow.Poly (TVar μ.transpose ν.transpose lam.transpose)}
    (hf : f ∈ unionIdeal μ.transpose ν.transpose lam.transpose) :
    rename (swapTriple μ ν lam) f ∈ unionIdeal μ ν lam := by
  apply mem_vanishingIdeal_iff.mpr
  intro z hz
  rw [aeval_eq_eval, eval_rename]
  exact mem_vanishingIdeal_iff.mp hf _ (union_swap hz)

/-- The coordinate switch sends tangent vectors at the original
monomial point to tangent vectors at the transposed point. -/
theorem tangent_swap {z : TVar μ ν lam → ℂ} (hz : z ∈ tanAt (unionIdeal μ ν lam) 0) :
    z ∘ swapTriple μ ν lam ∈ tanAt (unionIdeal μ.transpose ν.transpose lam.transpose) 0 := by
  rw [mem_tanAt]
  intro f hf
  let e := swapTriple μ ν lam
  have he : Flow.along (C ∘ z) (rename e f) =
      rename e (Flow.along (C ∘ (z ∘ e)) f) := by
    rw [rename_eq_aeval]
    apply Flow.along_subst
    intro i
    simp [Flow.along_X]
  have h := congrArg (eval (0 : TVar μ ν lam → ℂ)) he
  simp only [eval_rename, Flow.eval_along, Pi.zero_comp] at h
  have hh {σ : Type} (w : σ → ℂ) : eval (0 : σ → ℂ) ∘ (C ∘ w) = w := by ext; simp
  rw [hh, hh, mem_tanAt.mp hz _ (equation_swap hf)] at h
  exact h.symm

/-- The linear parts of the multiplication matrices are exchanged by
the same relabeling of the basis as the matrices themselves. -/
theorem tanMat_swap (z : ChartVar ρ → ℂ) (d : Dir) :
    tanMat ρ.transpose d (z ∘ swapVar ρ) =
      (tanMat ρ (flipDir d) z).submatrix (swapCells ρ) (swapCells ρ) := by
  ext b c
  rw [submatrix_apply, WGA.tanMat_apply, WGA.tanMat_apply]
  have he : step d c.val ∈ ρ.transpose.cells ↔
      step (flipDir d) (swapCells ρ c).val ∈ ρ.cells := by
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, flip_step, YoungDiagram.mem_cells]
    rfl
  by_cases h : step d c.val ∈ ρ.transpose.cells
  · rw [dif_neg (not_not.mpr h), dif_neg (not_not.mpr (he.mp h))]
  · rw [dif_pos h, dif_pos (mt he.mpr h)]
    rfl

/-- Interchanging the abscissa and ordinate reverses the trace pairing. -/
theorem symp_swap (z w : ChartVar ρ → ℂ) :
    symp ρ.transpose (z ∘ swapVar ρ) (w ∘ swapVar ρ) = -symp ρ z w := by
  simp only [symp, tanMat_swap, flipDir, submatrix_mul_equiv, trace_sub,
    SmoothLag.trace_submatrix_equiv, neg_sub]

/-- Isotropy at the transposed triple implies isotropy at the original
one. Both tangent spaces are taken at their monomial points. -/
theorem isotropic_of_transpose
    (h : ∀ v ∈ tanAt (unionIdeal μ.transpose ν.transpose lam.transpose) 0,
      ∀ w ∈ tanAt (unionIdeal μ.transpose ν.transpose lam.transpose) 0,
      sympT μ.transpose ν.transpose lam.transpose v w = 0) :
    ∀ v ∈ tanAt (unionIdeal μ ν lam) 0, ∀ w ∈ tanAt (unionIdeal μ ν lam) 0,
      sympT μ ν lam v w = 0 := by
  intro v hv w hw
  have he := h _ (tangent_swap hv) _ (tangent_swap hw)
  change symp _ (comp1 v ∘ swapVar μ) (comp1 w ∘ swapVar μ) +
    symp _ (comp2 v ∘ swapVar ν) (comp2 w ∘ swapVar ν) -
    symp _ (comp3 v ∘ swapVar lam) (comp3 w ∘ swapVar lam) = 0 at he
  rw [symp_swap, symp_swap, symp_swap] at he
  unfold sympT
  linear_combination -he

end UnionCorr.StanleySmooth.Horn
