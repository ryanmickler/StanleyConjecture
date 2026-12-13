import StanleyConj.HoneycombBezout

/-!
# Normal forms of the first-order row equations

Two monic divisions determine the possible rows of each multiplication
matrix coefficient. On a kept row the correction needs no division.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram


open WGA KTT Horn Horn.Etale ChartBasis Isospectral MvPolynomial
variable {α β ρ : YoungDiagram} {T A B : Triple}
variable {n a l i j r : ℕ} {u : Rows ℂ n}

open scoped Polynomial

/-- An ordinary polynomial of degree below the row width is already
in normal form, with no ε coefficient. -/
theorem horizontal_standard {P : Polynomial ℂ} (hd : P.degree < ρ.rowLen r) :
    horizontal D P * X 1 ^ r =
      rowTerms ρ r (fun k => TrivSqZeroExt.inl (P.coeff k)) := by
  rw [horizontal_sum hd]
  rfl

/-- The correction polynomial is standard when its degree is below
the target width. -/
theorem eps_standard {P : Polynomial ℂ} (hd : P.degree < ρ.rowLen r) (c : ℂ) :
    eps c * horizontal D P * X 1 ^ r =
      rowTerms ρ r (fun k => TrivSqZeroExt.inr (c * P.coeff k)) := by
  rw [mul_assoc,horizontal_sum hd,Finset.mul_sum,rowTerms]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← C_mul',← C_mul',← mul_assoc,mul_comm (eps c)]
  have hc : C (algebraMap ℂ D (P.coeff k)) = horizontal D (Polynomial.C (P.coeff k)) := by
    rw [horizontal,Polynomial.aeval_C]
    exact (IsScalarTower.algebraMap_apply ℂ D (PlaneOver D) _).symm
  rw [hc,const_eps,mul_comm (P.coeff k)]
  rfl

/-- The leading coefficient of the monic row polynomial gives the
exterior monomial. All its remaining terms are standard. -/
theorem horizontal_monic {P : Polynomial ℂ} (hm : P.Monic) (hd : P.natDegree = ρ.rowLen r) :
    horizontal D P * X 1 ^ r =
      cellMono (r,ρ.rowLen r) + rowTerms ρ r (fun k => TrivSqZeroExt.inl (P.coeff k)) := by
  have hh : P.degree < ↑(ρ.rowLen r+1) := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero,hd]
    exact_mod_cast Nat.lt_succ_self _
  rw [horizontal_sum hh,Finset.sum_range_succ,← hd,hm.coeff_natDegree,
    map_one,← C_mul' (a := (1 : D)),map_one,one_mul,add_comm]
  unfold rowTerms
  rw [hd]
  rfl

/-- On a kept row, the degree of the correction is below the target
width whenever the coefficient is nonzero. -/
theorem RawRow.corrected {p v : ChartVar ρ → ℂ} {P Q : Polynomial ℂ} {c : ℂ}
    (h : RawRow (pointIdeal ρ (infinitesimal p v)) r l P Q c)
    (hm : P.Monic) (hd : P.natDegree = ρ.rowLen r)
    (hq : c ≠ 0 → Q.degree < ρ.rowLen (r+l)) : Corrected ρ p v r l P Q c := by
  have he : eps c * horizontal D Q * X 1 ^ (r+l) =
      rowTerms ρ (r+l) (fun k => TrivSqZeroExt.inr (c * Q.coeff k)) := by
    by_cases hc : c = 0
    · simp [hc,rowTerms,← C_mul']
    exact eps_standard (hq hc) c
  unfold RawRow at h
  rw [horizontal_monic hm hd,he] at h
  exact h

/-- A system of monic row equations with a common ordinate change l
and arbitrary correction polynomials. -/
def RowSystem (ρ : YoungDiagram) (I : Ideal (PlaneOver D)) (l : ℕ) : Prop :=
  ∀ r, ∃ P Q : Polynomial ℂ, ∃ c, P.Monic ∧ P.natDegree = ρ.rowLen r ∧ RawRow I r l P Q c

/-- Multiplication by ε discards the correction in a row equation. -/
theorem RawRow.kill {I : Ideal (PlaneOver D)} {P Q : Polynomial ℂ} {c : ℂ}
    (h : RawRow I r l P Q c) (d : ℂ) :
    eps d * horizontal D P * X 1 ^ r ∈ I := by
  have hh := I.mul_mem_left (eps d) h
  rw [mul_sub,← mul_assoc,← mul_assoc (eps d),← mul_assoc (eps d),eps_eps,zero_mul,
    zero_mul,sub_zero] at hh
  exact hh

/-- Division first in row r and then in row r+l gives the normal form
of a monomial. The second division has no further error because ε² = 0. -/
theorem RowSystem.normal {I : Ideal (PlaneOver D)} (h : RowSystem ρ I l) (r k : ℕ) :
    ∃ f g : ℕ → ℂ, cellMono (r,k) -
      (rowTerms ρ r (fun i => TrivSqZeroExt.inl (f i)) +
        rowTerms ρ (r+l) (fun i => TrivSqZeroExt.inr (g i))) ∈ I := by
  obtain ⟨P,Q,c,hm,hd,he⟩ := h r
  obtain ⟨P',Q',c',hm',hd',he'⟩ := h (r+l)
  let A := (Polynomial.X : Polynomial ℂ) ^ k
  let B := Q * (A /ₘ P)
  have h₁ : (A %ₘ P).degree < ρ.rowLen r := by
    rw [← hd,← Polynomial.degree_eq_natDegree hm.ne_zero]
    exact Polynomial.degree_modByMonic_lt _ hm
  have h₂ : (B %ₘ P').degree < ρ.rowLen (r+l) := by
    rw [← hd',← Polynomial.degree_eq_natDegree hm'.ne_zero]
    exact Polynomial.degree_modByMonic_lt _ hm'
  refine ⟨(A %ₘ P).coeff,fun i => c * (B %ₘ P').coeff i,?_⟩
  rw [← horizontal_standard h₁,← eps_standard h₂]
  have hx : cellMono (r,k) = horizontal D A * X 1 ^ r := by
    simp only [A,map_pow,horizontal_X,cellMono]
  rw [hx,Polynomial.modByMonic_eq_sub_mul_div,Polynomial.modByMonic_eq_sub_mul_div,
    map_sub,map_sub,map_mul (horizontal D) P,map_mul (horizontal D) P']
  have hb : horizontal D B = horizontal D Q * horizontal D (A /ₘ P) := map_mul _ _ _
  rw [hb]
  unfold RawRow at he
  convert I.add_mem (I.mul_mem_right (horizontal D (A /ₘ P)) he)
    (I.mul_mem_right (horizontal D (B /ₘ P')) (he'.kill c)) using 1
  ring

/-- The normal form of an exterior step is the corresponding chart
column. Its constant part is in the source row, and its first-order
part is in the row l places below. -/
theorem RowSystem.support {p v : ChartVar ρ → ℂ}
    (h : RowSystem ρ (pointIdeal ρ (infinitesimal p v)) l)
    (hz : IsChartPoint ρ (infinitesimal p v)) (d : Dir) (b c : Cell ρ)
    (hn : step d c.val ∉ ρ.cells) :
    let j : ChartVar ρ := ⟨(d,b,c),hn⟩
    (p j ≠ 0 → b.val.1 = (step d c.val).1) ∧
    (v j ≠ 0 → b.val.1 = (step d c.val).1 + l) := by
  have h0 : (0,0) ∈ ρ.cells := ρ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) c.property
  obtain ⟨f,g,he⟩ := h.normal (step d c.val).1 (step d c.val).2
  have hx := (mem_pointIdeal_iff hz h0 _).mp (dirVar_mul_mem hz c d)
  simp only [map_sub,sub_eq_zero,C_mul',phi_sum] at hx
  have hh := (mem_pointIdeal_iff hz h0 _).mp he
  rw [map_sub,sub_eq_zero,map_add,Prod.mk.eta,cellMono_step,hx] at hh
  have heq := congrFun hh b
  rw [Pi.add_apply,phi_rowTerms,phi_rowTerms,mulMat,dif_pos hn] at heq
  dsimp only
  constructor
  · intro hp
    by_contra hm
    rw [if_neg hm] at heq
    have hh' := congrArg TrivSqZeroExt.fst heq
    apply hp
    split at hh' <;> simpa [infinitesimal] using hh'
  · intro hv
    by_contra hm
    rw [if_neg hm] at heq
    have hh' := congrArg TrivSqZeroExt.snd heq
    apply hv
    split at hh' <;> simpa [infinitesimal] using hh'

/-- The base point contracts to the monomial point under x scaling,
and the velocity has pure y weight −l. This treats both directions of
the multiplication matrices, including y borders with overhang. -/
theorem RowSystem.weights {p v : ChartVar ρ → ℂ}
    (h : RowSystem ρ (pointIdeal ρ (infinitesimal p v)) l)
    (hz : IsChartPoint ρ (infinitesimal p v)) (j : ChartVar ρ) :
    (chartWt ρ j .e1 ≤ 0 → p j = 0) ∧ (v j ≠ 0 → chartWt ρ j .e2 = -(l:ℤ)) := by
  obtain ⟨⟨d,b,c⟩,hn⟩ := j
  obtain ⟨hp,hv⟩ := h.support hz d b c hn
  constructor
  · intro hk
    by_contra he
    specialize hp he
    have hb : b.val.2 < ρ.rowLen b.val.1 := mem_iff_lt_rowLen.mp b.property
    rw [hp] at hb
    have hc : ¬ (step d c.val).2 < ρ.rowLen (step d c.val).1 :=
      fun h => hn (mem_iff_lt_rowLen.mpr h)
    cases d <;> simp [chartWt,dirWt,cellWt,step] at hk hb hc <;> omega
  · intro he
    specialize hv he
    cases d <;> simp [chartWt,dirWt,cellWt,step] at hv ⊢ <;> omega

/-- The chartwise weight bounds imply the required bounds on the whole
triple with its common torus action. -/
theorem weights_of_rows {p v : Vectors T}
    (hp : p ∈ zeroLocus ℂ (unionIdeal T.μ T.ν T.lam))
    (hv : v ∈ tanAt (unionIdeal T.μ T.ν T.lam) p)
    (h : ∀ s, RowSystem (T.part s)
      (pointIdeal (T.part s) (infinitesimal (side T p s) (side T v s))) l)
    (j : TVar T.μ T.ν T.lam) :
    (expX T j ≤ 0 → p j = 0) ∧ (v j ≠ 0 → wT T.μ T.ν T.lam j .e2 = -(l:ℤ)) := by
  rcases j with j | j | j
  · exact (h 0).weights (charts_at_tangent hp hv 0) j
  · exact (h 1).weights (charts_at_tangent hp hv 1) j
  · exact (h 2).weights (charts_at_tangent hp hv 2) j

end UnionCorr.StanleySmooth.Honeycomb
end
