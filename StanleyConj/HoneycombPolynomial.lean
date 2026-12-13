import StanleyConj.HoneycombTranslate

/-!
# Two-center row polynomials and the combined chart

Division row by row gives the monomial basis at the separate supports
used in §3 of `notes/stanley_8_5/canonical_diagram/interval_rule.md` (6d4d077).
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram


open WGA KTT Horn Horn.Etale ChartBasis Isospectral MvPolynomial
variable {α β ρ : YoungDiagram} {T A B : Triple}

open scoped Polynomial
variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- A univariate polynomial in the abscissa of the plane. -/
def horizontal (R : Type) [CommRing R] [Algebra ℂ R] : Polynomial ℂ →ₐ[ℂ] PlaneOver R :=
  Polynomial.aeval (X 0)

/-- The indeterminate maps to the abscissa. -/
@[simp] theorem horizontal_X : horizontal R Polynomial.X = X 0 := Polynomial.aeval_X _

/-- The coefficient expansion in row r, also valid for width zero. -/
theorem horizontal_sum {P : Polynomial ℂ} {d : ℕ} (hd : P.degree < d) (r : ℕ) :
    horizontal R P * X 1 ^ r =
      ∑ k ∈ Finset.range d, (algebraMap ℂ R (P.coeff k)) • (cellMono (r,k) : PlaneOver R) := by
  by_cases hp : P = 0
  · simp [hp]
  have hn : P.natDegree < d := by
    rw [Polynomial.degree_eq_natDegree hp] at hd
    exact_mod_cast hd
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' hn]
  rw [map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul,map_pow,horizontal_X,← C_mul',mul_assoc]
  have he (c : ℂ) : horizontal R (Polynomial.C c) = C (algebraMap ℂ R c) := by
    rw [horizontal,Polynomial.aeval_C]
    exact IsScalarTower.algebraMap_apply ℂ R (PlaneOver R) c
  rw [he]
  rfl

/-- Division by the row polynomial gives a spanning set in each row.
This argument uses no coprimality or nonemptiness assumption. -/
theorem span_rows {I : Ideal (PlaneOver ℂ)} (ρ : YoungDiagram)
    (h : ∀ r, ∃ P : Polynomial ℂ, P.Monic ∧ P.natDegree = ρ.rowLen r ∧
      horizontal ℂ P * X 1 ^ r ∈ I) :
    Submodule.span ℂ (Set.range fun c : Cell ρ => Ideal.Quotient.mk I (cellMono c.val)) = ⊤ := by
  let m := Ideal.Quotient.mkₐ ℂ I
  let U := Submodule.span ℂ (Set.range fun c : Cell ρ => m (cellMono c.val))
  have hm (r k : ℕ) : m (cellMono (r,k)) ∈ U := by
    obtain ⟨P,hp,hd,he⟩ := h r
    have hd' : ((Polynomial.X ^ k : Polynomial ℂ) %ₘ P).degree < ρ.rowLen r := by
      rw [← hd,← Polynomial.degree_eq_natDegree hp.ne_zero]
      exact Polynomial.degree_modByMonic_lt _ hp
    have hx : m (cellMono (r,k)) =
        m (horizontal ℂ ((Polynomial.X ^ k) %ₘ P) * X 1 ^ r) := by
      have hz : m (horizontal ℂ P * X 1 ^ r) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr he
      rw [Polynomial.modByMonic_eq_sub_mul_div,map_sub,map_mul (horizontal ℂ),map_pow,horizontal_X,sub_mul,
        mul_right_comm (horizontal ℂ P),map_sub,map_mul m (_ * X 1 ^ r),hz,zero_mul,sub_zero]
      rfl
    rw [hx,horizontal_sum hd',map_sum]
    apply U.sum_mem
    intro j hj
    rw [map_smul]
    exact U.smul_mem _ (Submodule.subset_span
      ⟨⟨(r,j),mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj)⟩,rfl⟩)
  have hall (p : PlaneOver ℂ) (r k : ℕ) : m (p * cellMono (r,k)) ∈ U := by
    induction p using MvPolynomial.induction_on generalizing r k with
    | C a => rw [C_mul',map_smul]; exact U.smul_mem a (hm r k)
    | add p q hp hq => rw [add_mul,map_add]; exact U.add_mem (hp r k) (hq r k)
    | mul_X p i ih =>
      rw [mul_assoc]
      fin_cases i
      · change m (p * (X 0 * cellMono (r,k))) ∈ U
        simpa only [cellMono,pow_succ',mul_assoc] using ih r (k+1)
      · change m (p * (X 1 * cellMono (r,k))) ∈ U
        have he : X 1 * (cellMono (r,k) : PlaneOver ℂ) = cellMono (r+1,k) := by
          simp only [cellMono,pow_succ']; ring
        rw [he]
        exact ih (r+1) k
  apply Submodule.eq_top_iff'.mpr
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  simpa [cellMono,m,U] using hall p 0 0

/-- The factors in the two-center row polynomial are coprime even
when either exponent is zero. -/
theorem row_coprime (p q : ℕ) :
    IsCoprime ((Polynomial.X : Polynomial ℂ)^p) ((Polynomial.X-1)^q) := by
  have h : IsCoprime (Polynomial.X : Polynomial ℂ) (Polynomial.X-1) :=
    ⟨1,-1,by ring⟩
  exact h.pow

/-- The monomial ideal has the expected row relations at the origin. -/
theorem monomial_row (ρ : YoungDiagram) (r : ℕ) :
    X 0 ^ ρ.rowLen r * X 1 ^ r ∈ pointIdeal ρ (0 : ChartVar ρ → ℂ) := by
  apply (cellMono_mem_origin_ideal_iff ρ (r,ρ.rowLen r)).mpr
  simp [mem_iff_lt_rowLen]

/-- The translated monomial ideal has its row relations at one. -/
theorem shifted_row (ρ : YoungDiagram) (r : ℕ) :
    (X 0 - 1) ^ ρ.rowLen r * X 1 ^ r ∈ shifted (pointIdeal ρ (0 : ChartVar ρ → ℂ)) := by
  have h : shift ℂ (X 0 ^ ρ.rowLen r * X 1 ^ r) ∈
      shifted (pointIdeal ρ (0 : ChartVar ρ → ℂ)) :=
    Ideal.mem_map_of_mem _ (monomial_row ρ r)
  simpa using h

/-- The monomial bases prescribed by addition of the row widths are
valid at the two separated monomial ideals. -/
theorem compatible_shifted {y : ChartVar β → ℂ} (hy : ShiftedPoint 0 y)
    (hs : ρ.size = α.size + β.size)
    (hw : ∀ r, ρ.rowLen r = α.rowLen r + β.rowLen r) : Compatible ρ (0 : ChartVar α → ℂ) y := by
  let I := pointIdeal α (0 : ChartVar α → ℂ)
  let J := pointIdeal β y
  have h₁ (r : ℕ) : X 0 ^ α.rowLen r * X 1 ^ r ∈ I := monomial_row α r
  have h₂ (r : ℕ) : (X 0 - 1) ^ β.rowLen r * X 1 ^ r ∈ J := by
    unfold J
    rw [hy.ideal]
    exact shifted_row β r
  have hc : IsCoprime I J := by
    have hi : X 0 ^ α.rowLen 0 ∈ I := by simpa using h₁ 0
    have hj : (X 0 - 1) ^ β.rowLen 0 ∈ J := by simpa using h₂ 0
    obtain ⟨p,q,hpq⟩ := (show IsCoprime (X 0 : PlaneOver ℂ) (X 0 - 1) from
      ⟨1,-1,by ring⟩).pow (m := α.rowLen 0) (n := β.rowLen 0)
    exact Ideal.isCoprime_iff_exists.mpr ⟨_,I.mul_mem_left p hi,_,J.mul_mem_left q hj,hpq⟩
  have hsp := span_rows (I := I ⊓ J) ρ (by
    intro r
    obtain ⟨hm,hd⟩ := rowPoly_degree (α.rowLen r) (β.rowLen r)
    refine ⟨_,hm,hd.trans (hw r).symm,?_⟩
    simp only [rowPoly,map_mul,map_pow,horizontal_X,map_sub,map_one]
    apply Ideal.mem_inf.mpr
    constructor
    · rw [mul_comm (X 0 ^ _),mul_assoc]
      exact I.mul_mem_left _ (h₁ r)
    · rw [mul_assoc]
      exact J.mul_mem_left _ (h₂ r))
  let e := quotientInfAlgEquiv ℂ I J hc
  let b := (((chart_monomialBasis α 0 (origin_isChartPoint α)).1.basis.prod
    (chart_monomialBasis β y hy.target).1.basis).reindex (cellEquiv hs).symm).map e.symm.toLinearEquiv
  exact ⟨hc,linearIndependent_of_top_le_span_of_card_eq_finrank hsp.ge
    (finrank_eq_card_basis b).symm,hsp⟩

/-- Membership of the monomial point in the reduced union for a
multiplicity-one triple. -/
theorem origin_member (h : T.One) :
    (0 : Vectors T) ∈ zeroLocus ℂ (unionIdeal T.μ T.ν T.lam) := by
  apply mem_zeroLocus_iff.mpr
  intro f hf
  rw [aeval_eq_eval,eval_zero]
  exact (show OnUnion T.μ T.ν T.lam from
    LinCone.onUnion_of_smoothAtDim (Horn.smoothAtDim_of_one h)) f hf

/-- Translate the second tangent and form the three disjoint unions.
The ideal on each side is specified over the dual numbers. -/
theorem separate_tangents {n : ℕ} (fit : T.Fits n) (cut : Split T A B)
    (ha : A.One) (hb : B.One) {v : Vectors A} {w : Vectors B}
    (hv : v ∈ tangent A) (hw : w ∈ tangent B) :
    ∃ p ∈ zeroLocus ℂ (unionIdeal T.μ T.ν T.lam),
      ∃ t ∈ tanAt (unionIdeal T.μ T.ν T.lam) p,
        ∀ s, pointIdeal (T.part s) (infinitesimal (side T p s) (side T t s)) =
          pointIdeal (A.part s) (infinitesimal 0 (side A v s)) ⊓
          shifted (pointIdeal (B.part s) (infinitesimal 0 (side B w s))) := by
  obtain ⟨y,hy,u,hu,he⟩ := shift_tangent hb (origin_member hb) hw
  have hc (s : Fin 3) : Compatible (T.part s) (0 : ChartVar (A.part s) → ℂ) (side B y s) := by
    have hh := (he s).map residue.toRingHom
    have hz : side B 0 s = 0 := by fin_cases s <;> rfl
    rw [hz] at hh
    apply compatible_shifted _ (cut.side_size fit s) (cut.widths s)
    simp [Function.comp_def,residue,infinitesimal] at hh
    exact hh
  obtain ⟨p,hp,t,ht,hj⟩ := join_tangents ha hb (cut.side_size fit 0) (cut.side_size fit 1)
    (cut.size fit) (origin_member ha) hy hv hu ⟨hc 0,hc 1,hc 2⟩
  refine ⟨p,hp,t,ht,fun s => ?_⟩
  have hz : side B 0 s = 0 := by fin_cases s <;> rfl
  rw [← hz,← (he s).ideal]
  fin_cases s
  · exact hj.h₁.ideal
  · exact hj.h₂.ideal
  · exact hj.h₃.ideal

end UnionCorr.StanleySmooth.Honeycomb
end
