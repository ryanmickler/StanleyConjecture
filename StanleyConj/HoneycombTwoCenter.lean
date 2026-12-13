import StanleyConj.HoneycombLimit

/-!
# The two-center row equations

In §3 of `notes/stanley_8_5/canonical_diagram/interval_rule.md` (6d4d077), put the two
centers at zero and one. Only rows whose proposed correction is already
standard need to be read. We work over the dual numbers so that the
row equations can be tested in the two local quotient ideals.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram


open WGA KTT Horn ChartBasis MvPolynomial
variable {T A B : Triple} {n a l : ℕ} {ρ : YoungDiagram}

/-- The monic equation for one row at centers zero and one. -/
def rowPoly (p q : ℕ) : Polynomial ℂ :=
  Polynomial.X ^ p * (Polynomial.X - 1) ^ q

/-- The product of the two row factors is monic with degree p+q. -/
theorem rowPoly_degree (p q : ℕ) :
    (rowPoly p q).Monic ∧ (rowPoly p q).natDegree = p+q := by
  have h : (Polynomial.X - 1 : Polynomial ℂ).Monic := by
    simpa using (Polynomial.monic_X_sub_C (1:ℂ))
  refine ⟨(Polynomial.monic_X.pow p).mul (h.pow q),?_⟩
  have hd : (Polynomial.X - 1 : Polynomial ℂ).natDegree = 1 := by
    simpa using (Polynomial.natDegree_X_sub_C (1:ℂ))
  rw [rowPoly, Polynomial.natDegree_mul (Polynomial.monic_X.pow p).ne_zero (h.pow q).ne_zero,
    Polynomial.natDegree_pow, Polynomial.natDegree_pow, hd, Polynomial.natDegree_X, mul_one,mul_one]

/-- A vector realized at first weight k must vanish if its source row
has width less than k. This also covers an empty side of a split. -/
theorem realized_width {u : Rows ℂ n} {k : ℕ} (h : Realized T l u k)
    (r : Row n) (hr : u r ≠ 0) : k ≤ T.d r.1 r.2 := by
  cases k with
  | zero => omega
  | succ b =>
    by_contra! hn
    obtain ⟨z,hz⟩ := h
    have hkeep : Kept T b l r := by unfold Kept; omega
    apply hr
    rw [← hz r hkeep]
    obtain ⟨s,i⟩ := r
    have he (ρ : YoungDiagram) (h : ρ.rowLen i < b+1) (v : ChartVar ρ → ℂ) :
        xRow ρ b l i v = 0 := by rw [xRow, dif_neg (by omega)]; rfl
    fin_cases s
    · exact he T.μ hn _
    · exact he T.ν hn _
    · exact he T.lam hn _

/-- The two-center first-order correction is monic after removing the
scalar u when that scalar is nonzero. Its index at arm b ≤ a gives the
leading coefficient for b = a and vanishes for every smaller arm. -/
theorem correction_coeff {p q i j b : ℕ} {c : ℂ} (hk : i+j = a+1)
    (hp : c ≠ 0 → i ≤ p) (hq : c ≠ 0 → j ≤ q) (hb : b ≤ a) :
    c * (rowPoly (p-i) (q-j)).coeff (p+q-(b+1)) = if b = a then c else 0 := by
  by_cases hc : c = 0
  · simp [hc]
  obtain ⟨hm,hd⟩ := rowPoly_degree (p-i) (q-j)
  specialize hp hc
  specialize hq hc
  split
  · rename_i h
    rw [show p+q-(b+1) = (rowPoly (p-i) (q-j)).natDegree by omega, hm.coeff_natDegree, mul_one]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

/-- A dual number chart point with base coordinates p and velocity v. -/
def infinitesimal {σ : Type} (p v : σ → ℂ) (r : σ) : DualNumber ℂ :=
  TrivSqZeroExt.inl (p r) + TrivSqZeroExt.inr (v r)

/-- A linear combination of the standard monomials in one row. -/
def rowTerms (ρ : YoungDiagram) (r : ℕ) (g : ℕ → DualNumber ℂ) :
    MvPolynomial (Fin 2) (DualNumber ℂ) :=
  ∑ i ∈ Finset.range (ρ.rowLen r), g i • cellMono (r,i)

/-- Normal form of an already standard row combination. -/
theorem phi_rowTerms {z : ChartVar ρ → DualNumber ℂ} (hz : IsChartPoint ρ z)
    (h0 : (0,0) ∈ ρ.cells) (r : ℕ) (g : ℕ → DualNumber ℂ) (b : Cell ρ) :
    phi hz h0 (rowTerms ρ r g) b = if b.val.1 = r then g b.val.2 else 0 := by
  have he (i : ℕ) (hi : i ∈ Finset.range (ρ.rowLen r)) :
      phi hz h0 (g i • cellMono (r,i)) b = if b.val = (r,i) then g i else 0 := by
    let c : Cell ρ := ⟨(r,i), mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hi)⟩
    rw [map_smul, phi_apply, ev_cellMono_mulVec hz h0 c]
    simp [Pi.single_apply,Subtype.ext_iff,c]
  rw [rowTerms,map_sum, Finset.sum_apply]
  rw [Finset.sum_congr rfl he]
  by_cases h : b.val.1 = r
  · have hb := mem_iff_lt_rowLen.mp (show (b.val.1,b.val.2) ∈ ρ from b.property)
    rw [h] at hb
    simp [Prod.ext_iff,h,hb]
  · simp [Prod.ext_iff,h]

/-- The derivative of the normal form of the leading monomial
x^d y^r is the x border entry. -/
theorem phi_border {p v : ChartVar ρ → ℂ} (hz : IsChartPoint ρ (infinitesimal p v))
    (h0 : (0,0) ∈ ρ.cells) (r : ℕ) (b : Cell ρ)
    (c : Cell ρ) (hc : c.val = (r,ρ.rowLen r - 1)) (hr : 0 < ρ.rowLen r) :
    TrivSqZeroExt.snd (phi hz h0 (cellMono (r,ρ.rowLen r)) b) =
      tanMat ρ .x v b c := by
  have he : step .x c.val = (r,ρ.rowLen r) := by
    rw [hc]
    simp [step,Nat.sub_add_cancel hr]
  have hn : step .x c.val ∉ ρ.cells := by rw [he,mem_cells,mem_iff_lt_rowLen]; simp
  have h := (mem_pointIdeal_iff hz h0 _).mp (dirVar_mul_mem hz c .x)
  rw [map_sub,sub_eq_zero] at h
  simp only [C_mul'] at h
  rw [phi_sum] at h
  rw [← he,cellMono_step,h,Tangent.tanMat_apply,dif_pos hn]
  change TrivSqZeroExt.snd (mulMat ρ (infinitesimal p v) .x b c) = _
  unfold mulMat
  rw [dif_pos hn]
  simp [infinitesimal]

/-- At each kept row of width d the monic polynomial at the two
centers has a correction in row r+l. The smaller arms need no
remainder computation, since their tested coefficients are standard. -/
def Corrected (ρ : YoungDiagram) (p v : ChartVar ρ → ℂ) (r l : ℕ)
    (P Q : Polynomial ℂ) (c : ℂ) : Prop :=
  cellMono (r,ρ.rowLen r) +
    rowTerms ρ r (fun i => TrivSqZeroExt.inl (P.coeff i)) -
    rowTerms ρ (r+l) (fun i => TrivSqZeroExt.inr (c * Q.coeff i)) ∈
      pointIdeal ρ (infinitesimal p v)

/-- Reading any standard target from the first-order row equation
gives exactly the corresponding coefficient of the correction. -/
theorem Corrected.read {p v : ChartVar ρ → ℂ} {r b : ℕ} {P Q : Polynomial ℂ} {c : ℂ}
    (h : Corrected ρ p v r l P Q c) (hz : IsChartPoint ρ (infinitesimal p v))
    (hb : ρ.rowLen r - ρ.rowLen (r+l) ≤ b) (hr : b < ρ.rowLen r) :
    xRow ρ b l r v = c * Q.coeff (ρ.rowLen r - (b+1)) := by
  have ht : ρ.rowLen r - (b+1) < ρ.rowLen (r+l) := by omega
  let x : Cell ρ := ⟨(r,ρ.rowLen r-1),mem_iff_lt_rowLen.mpr (by omega)⟩
  let y : Cell ρ := ⟨(r+l,ρ.rowLen r-(b+1)),mem_iff_lt_rowLen.mpr ht⟩
  have h0 : (0,0) ∈ ρ.cells := ρ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) x.property
  have he := (mem_pointIdeal_iff hz h0 _).mp h
  rw [map_sub,map_add,sub_eq_zero] at he
  have hy := congrArg TrivSqZeroExt.snd (congrFun he y)
  rw [Pi.add_apply,phi_rowTerms,phi_rowTerms,if_pos (show y.val.1 = r+l from rfl)] at hy
  have hh := phi_border hz h0 r y x rfl (by omega)
  rw [xRow, dif_pos ⟨hr,ht⟩]
  change tanMat ρ .x v y x = _
  rw [← hh]
  split at hy <;> simpa [y] using hy

/-- The chart of a specified side, for all chart vectors. -/
def side (T : Triple) (z : Vectors T) (s : Fin 3) : ChartVar (T.part s) → ℂ :=
  if h : s = 0 then by subst s; exact comp1 z
  else if k : s = 1 then by subst s; exact comp2 z
  else by rw [Triple.part, if_neg h, if_neg k]; exact comp3 z

/-- The componentwise description of the observation map. -/
theorem readRows_side (T : Triple) (n a l : ℕ) (v : Vectors T) (r : Row n) :
    readRows T n a l v r = xRow (T.part r.1) a l r.2 (side T v r.1) := by
  obtain ⟨s,i⟩ := r
  fin_cases s <;> rfl

/-- The first-order equations of the reduced graph impose the chart
equations on each of the three dual number points. -/
theorem charts_at_tangent {p v : Vectors T}
    (hp : p ∈ zeroLocus ℂ (unionIdeal T.μ T.ν T.lam))
    (hv : v ∈ tanAt (unionIdeal T.μ T.ν T.lam) p) (s : Fin 3) :
    IsChartPoint (T.part s) (infinitesimal (side T p s) (side T v s)) := by
  have h : unionIdeal T.μ T.ν T.lam ≤
      RingHom.ker (aeval (R := ℂ) (infinitesimal p v)).toRingHom := by
    have hj : aeval (R := ℂ) (infinitesimal p v) = Etale.jet p v := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [aeval_X,Etale.jet_X]
      rfl
    rw [hj]
    intro f hf
    have e : eval p f = 0 := mem_zeroLocus_iff.mp hp f hf
    change TrivSqZeroExt.inl (eval p f) + TrivSqZeroExt.inr (derivAt p f v) = 0
    rw [e,mem_tanAt.mp hv f hf]
    simp
  obtain ⟨hm,hn,hl⟩ := Etale.charts h
  fin_cases s
  · exact hm
  · exact hn
  · exact hl

/-- At centers zero and one, the source row polynomial has exponents
given by the two widths. The correction removes i and j units of
exponent from the corresponding factors. -/
def TwoCenterEquations (T A B : Triple) (a l i j : ℕ) (u : Rows ℂ n)
    (p v : Vectors T) : Prop :=
  ∀ r, Kept T a l r → 0 < T.d r.1 r.2 →
    Corrected (T.part r.1) (side T p r.1) (side T v r.1) r.2 l
      (rowPoly (A.d r.1 r.2) (B.d r.1 r.2))
      (rowPoly (A.d r.1 r.2-i) (B.d r.1 r.2-j)) (u r)

/-- **Lift at two centers.** For a common row vector
available at all lower first weights on both children, the two-center
row corrections can be made simultaneously on the reduced union.
The statement concerns one dual number point. It includes the required
weight of the corrections under ordinate scaling. `twoCenterLift_holds`
in `StanleyConj.HoneycombProduct` proves this statement. -/
def TwoCenterLift : Prop :=
  ∀ {n : ℕ} {T A B : Triple}, T.One → A.One → B.One → T.Fits n → Split T A B →
    ∀ (a l i j : ℕ) (u : Rows ℂ n), i+j = a+1 →
    (∀ b ≤ i, Realized A l u b) → (∀ b ≤ j, Realized B l u b) →
    ∃ p ∈ zeroLocus ℂ (unionIdeal T.μ T.ν T.lam),
      (∀ r, expX T r ≤ 0 → p r = 0) ∧
      ∃ v ∈ tanAt (unionIdeal T.μ T.ν T.lam) p,
        (∀ r, v r ≠ 0 → wT T.μ T.ν T.lam r .e2 = -(l:ℤ)) ∧
        TwoCenterEquations T A B a l i j u p v

/-- The polynomial corrections give the required coefficients at a
and zero at all smaller arms. There is no division on the kept rows,
since the degree of the correction is below the target width. -/
theorem read_two_center (cut : Split T A B) {i j : ℕ} {u : Rows ℂ n}
    (hk : i+j = a+1) (ha : Realized A l u i) (hb : Realized B l u j)
    {p v : Vectors T} (hp : p ∈ zeroLocus ℂ (unionIdeal T.μ T.ν T.lam))
    (hv : v ∈ tanAt (unionIdeal T.μ T.ν T.lam) p)
    (he : TwoCenterEquations T A B a l i j u p v)
    {b : ℕ} (hba : b ≤ a) (r : Row n) (hr : Kept T b l r) :
    readRows T n b l v r = if b = a then u r else 0 := by
  rw [readRows_side]
  by_cases hw : b < T.d r.1 r.2
  · have hkeep : Kept T a l r := Nat.le_trans hr hba
    rw [(he r hkeep (by omega)).read (charts_at_tangent hp hv _) hr hw]
    change u r * Polynomial.coeff _ (T.d r.1 r.2 - (b+1)) = _
    rw [cut.widths]
    exact correction_coeff hk (realized_width ha r) (realized_width hb r) hba
  · have hz : u r = 0 := by
      by_contra h
      have h₁ := realized_width ha r h
      have h₂ := realized_width hb r h
      rw [cut.widths] at hw
      omega
    have hn : ¬ b < (T.part r.1).rowLen r.2 := hw
    simp [xRow, hn, hz]

/-- A single lift at the two centers gives the collision inclusion
at the origin by specialization. This step needs no theorem about
extension of a constant-rank bundle across the collision. -/
theorem rowCollision_of_twoCenterLift (lift : TwoCenterLift) : RowCollision := by
  intro n T A B ht ha hb fit cut l i j u hx hy
  cases h : i+j with
  | zero => trivial
  | succ a =>
    obtain ⟨p,hp,hp',v,hv,hv',he⟩ := lift ht ha hb fit cut a l i j u h hx hy
    have hrow {b : ℕ} (hb : b ≤ a) :=
      read_two_center cut h (hx i le_rfl) (hy j le_rfl) hp hv he hb
    apply realized_of_filtered ht fit
    refine ⟨p,hp,hp',v,hv,hv',?_,?_⟩
    · intro b hba r hr
      rw [hrow hba.le r hr,if_neg hba.ne]
    · intro r hr
      rw [hrow le_rfl r hr,if_pos rfl]

/-- The rational boundary diagram gives both common products for every
multiplicity-one triple assuming the separated two-center lift. -/
theorem stanleyDiagram_common_of_twoCenterLift (lift : TwoCenterLift) (hc : T.One) :
    Common T (stanleyDiagram T hc) :=
  stanleyDiagram_common (rowCollision_of_twoCenterLift lift) hc

end UnionCorr.StanleySmooth.Honeycomb
end
