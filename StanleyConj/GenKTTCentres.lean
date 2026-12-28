import StanleyConj.SmoothHornFixedPunctual
import StanleyConj.SmoothHornMove
import StanleyConj.UnionFibreIncidence

/-!
# Two monomial schemes at ordinates one and zero

At `s = 1` the path (2) in §2 of `notes/geometric_ktt/horn_separation.md` is the union of the
monomial scheme of one diagram, moved to ordinate one, and that of another diagram at ordinate zero.
This module proves that the two schemes are disjoint. It also proves that their union is a point of
the chart of the diagram formed by the rows of both, and that this point is fixed by horizontal
scaling. `GenKTTDisjointPoint` applies this to each of the three diagrams of a row union.

`Move.move P` subtracts `P` from the support, so the scheme at ordinate one is obtained with
`P = -(0, 1)`. Either diagram may be empty.
-/

open MvPolynomial

noncomputable section
namespace UnionCorr.KTT

open StanleySmooth.Horn Isospectral

/-- The power of `y` whose exponent is the height of column zero belongs to the monomial ideal of
`ρ`. If `ρ` is empty, this power is one and the ideal is the unit ideal. -/
private theorem centres_y_pow (ρ : YoungDiagram) :
    X 1 ^ ρ.colLen 0 ∈ pointIdeal ρ (0 : ChartVar ρ → ℂ) := by
  have hm := (cellMono_mem_origin_ideal_iff ρ (ρ.colLen 0, 0)).mpr
    (by simp [YoungDiagram.mem_iff_lt_colLen])
  simpa [cellMono] using hm

/-- The monomial scheme of `ρ` moved to ordinate one and the monomial scheme of `σ` at ordinate zero
are disjoint: their ideals are coprime. The first ideal contains a power of `y - 1` and the second
a power of `y`. -/
theorem centres_coprime (ρ σ : YoungDiagram) :
    IsCoprime (pointIdeal ρ (Move.move (- ![0,1]) 0)) (pointIdeal σ 0) := by
  let P : Fin 2 → ℂ := - ![0,1]
  have hP : P 0 = 0 := by simp [P]
  have hy : planeTranslation P (X 1) = X 1 - 1 := by
    rw [Move.coord]
    simp [P, sub_eq_add_neg]
  have hm : (X 1 - 1) ^ ρ.colLen 0 ∈ pointIdeal ρ (Move.move P 0) := by
    rw [Move.pointIdeal_move hP (origin_isChartPoint ρ), ← hy, ← map_pow, Move.mem_image]
    exact centres_y_pow ρ
  have hc : IsCoprime (X 1 - 1 : Plane) (X 1) := IsCoprime.sub_one_left_of_dvd (dvd_refl _)
  exact isCoprime_of_mem hc.pow hm (centres_y_pow σ)

/-- Suppose that each column height of `τ` is the sum of those of `ρ` and `σ`. Then the union of the
monomial scheme of `ρ` at ordinate one and that of `σ` at ordinate zero is given by a point `z` of
the chart of `τ`, and `z` is fixed by horizontal scaling. The three chart points form a point of the
disjoint graph `unionSet ρ σ τ`. This is the point of (2) in §2 at `s = 1`, for one of the three
diagrams. Either of `ρ` and `σ` may be empty. -/
theorem exists_centres {ρ σ τ : YoungDiagram}
    (h : ∀ j, τ.colLen j = ρ.colLen j + σ.colLen j) :
    ∃ z : ChartVar τ → ℂ, XFixed τ z ∧
      Sum.elim (Move.move (- ![0,1]) (0 : ChartVar ρ → ℂ))
        (Sum.elim (0 : ChartVar σ → ℂ) z) ∈ unionSet ρ σ τ := by
  let P : Fin 2 → ℂ := - ![0,1]
  have hP : P 0 = 0 := by simp [P]
  let x := Move.move P (0 : ChartVar ρ → ℂ)
  let I := pointIdeal ρ x
  let J := pointIdeal σ (0 : ChartVar σ → ℂ)
  have hx : IsChartPoint ρ x := Move.isChartPoint_move hP (origin_isChartPoint ρ)
  have hc : IsCoprime I J := centres_coprime ρ σ
  have hzero (μ : YoungDiagram) :
      (pointIdeal μ (0 : ChartVar μ → ℂ)).map doubleX.toRingEquiv.toRingHom = pointIdeal μ 0 :=
    (fixed_iff_doubling (origin_isChartPoint μ)).mp fun _ _ => rfl
  have hi : I.map doubleX.toRingEquiv.toRingHom = I := by
    unfold I x
    rw [Move.pointIdeal_move hP (origin_isChartPoint ρ), Ideal.map_map, doubleX_translate hP,
      ← Ideal.map_map, hzero]
  have hj : J.map doubleX.toRingEquiv.toRingHom = J := hzero σ
  have hk : (I ⊓ J : Ideal Plane).map doubleX.toRingEquiv.toRingHom = I ⊓ J := by
    rw [← Ideal.mul_eq_inf_of_isCoprime hc, Ideal.map_mul, hi, hj]
  have bi : MonomialBasisOf ρ I := (chart_monomialBasis ρ x hx).1
  have bj : MonomialBasisOf σ J := (chart_monomialBasis σ 0 (origin_isChartPoint σ)).1
  let := Module.Finite.of_basis bi.basis
  let := Module.Finite.of_basis bj.basis
  let := Module.Finite.equiv (quotientInfAlgEquiv ℂ I J hc).symm.toLinearEquiv
  obtain ⟨κ, bk⟩ := exists_monomialBasisOf (I ⊓ J)
  have he : κ = τ := by
    have hcol := colLen_inf hc hi hj hk bi bj bk
    apply YoungDiagram.ext
    ext ⟨i,j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen, hcol, h]
  subst κ
  obtain ⟨z, ⟨hz, heq⟩, -⟩ := chart_of_monomialBasis τ _ bk
  refine ⟨z, ?_, hx, origin_isChartPoint σ, hz, hc.sup_eq, heq⟩
  rwa [fixed_iff_doubling hz, heq]

/-- Suppose that each column height of `τ` is the sum of those of `ρ` and `σ`. Then the standard
monomials of `τ` form a basis of the coordinate ring of the union of the two schemes in
`centres_coprime`. The ideal of this union is the intersection of the two ideals. -/
theorem centres_basis {ρ σ τ : YoungDiagram}
    (h : ∀ j, τ.colLen j = ρ.colLen j + σ.colLen j) :
    MonomialBasisOf τ (pointIdeal ρ (Move.move (- ![0,1]) 0) ⊓ pointIdeal σ 0) := by
  obtain ⟨z, -, -, -, hz, -, he⟩ := exists_centres h
  have heq : pointIdeal τ z = pointIdeal ρ (Move.move (- ![0,1]) 0) ⊓ pointIdeal σ 0 := he
  rw [← heq]
  exact (chart_monomialBasis τ z hz).1

end UnionCorr.KTT
