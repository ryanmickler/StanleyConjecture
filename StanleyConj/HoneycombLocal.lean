import StanleyConj.HoneycombPolynomial

/-!
# Corrections on a single child at the monomial point

Rows with no standard target are handled by multiplication by ε.
The first-weight filtration supplies the terms of any polynomial in x.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram


open WGA KTT Horn Horn.Etale ChartBasis Isospectral MvPolynomial
variable {α β ρ : YoungDiagram} {T A B : Triple}
variable {n a l i j r : ℕ} {u : Rows ℂ n}

/-- The dual number coefficient ring used for first-order equations. -/
abbrev D := DualNumber ℂ

/-- The plane polynomial ε c. -/
def eps (c : ℂ) : PlaneOver D := C (TrivSqZeroExt.inr c)

/-- Products of two first-order corrections vanish. -/
@[simp] theorem eps_eps (c d : ℂ) : eps c * eps d = 0 := by
  rw [eps,eps,← map_mul,TrivSqZeroExt.inr_mul_inr,map_zero]

/-- The zero correction vanishes. -/
@[simp] theorem eps_zero : eps 0 = 0 := by simp [eps]

/-- Scalar multiplication on a correction is multiplication of its coefficient. -/
theorem const_eps (c d : ℂ) :
    horizontal D (Polynomial.C c) * eps d = eps (c*d) := by
  have he : horizontal D (Polynomial.C c) = C (TrivSqZeroExt.inl c : D) := by
    rw [horizontal,Polynomial.aeval_C]
    exact IsScalarTower.algebraMap_apply ℂ D (PlaneOver D) c
  rw [he,eps,eps,← map_mul,TrivSqZeroExt.inl_mul_inr,smul_eq_mul]

/-- The linear part of the normal form of x times a standard cell. -/
def border (c : Cell ρ) (v : ChartVar ρ → ℂ) : PlaneOver D :=
  ∑ b : Cell ρ, eps (tanMat ρ .x v b c) * cellMono b.val

/-- Superposition of two first-order changes in one border column. -/
theorem border_add (c : Cell ρ) (p : ℂ) (v w : ChartVar ρ → ℂ) :
    border c (v + p • w) = border c v + horizontal D (Polynomial.C p) * border c w := by
  simp only [border,map_add,map_smul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc,const_eps,← add_mul]
  simp only [eps,TrivSqZeroExt.inr_add,map_add]

/-- At positive first weights, y does not change the first column at
first order. This also controls rows whose width is zero. -/
def FirstColumn (v : ChartVar ρ → ℂ) : Prop :=
  ∀ c : Cell ρ, c.val.2 = 0 → ∀ b, tanMat ρ .y v b c = 0

/-- For a tangent satisfying the first-column condition the padded
rows still have zero normal form over the dual numbers. -/
theorem padded_row {v : ChartVar ρ → ℂ} (h : IsChartPoint ρ (infinitesimal 0 v))
    (hv : FirstColumn v) (hr : ρ.rowLen r = 0) :
    X 1 ^ r ∈ pointIdeal ρ (infinitesimal 0 v) := by
  induction r with
  | zero =>
    have : IsEmpty (Cell ρ) := ⟨fun c => by
      have h0 : (0,0) ∈ ρ.cells := ρ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) c.property
      have hh : 0 < ρ.rowLen 0 := mem_iff_lt_rowLen.mp h0
      omega⟩
    rw [pointIdeal_eq_top_of_isEmpty]
    trivial
  | succ r ih =>
    by_cases hh : ρ.rowLen r = 0
    · rw [pow_succ']
      exact Ideal.mul_mem_left _ _ (ih hh)
    let c : Cell ρ := ⟨(r,0),mem_iff_lt_rowLen.mpr (by omega)⟩
    have hn : step .y c.val ∉ ρ.cells := by simp [step,c,mem_iff_lt_rowLen,hr]
    have hm (b : Cell ρ) : mulMat ρ (infinitesimal 0 v) .y b c = 0 := by
      have hb := hv c rfl b
      rw [Tangent.tanMat_apply,dif_pos hn] at hb
      rw [mulMat,dif_pos hn]
      simp only [infinitesimal,hb,TrivSqZeroExt.inr_zero,add_zero]
      rfl
    have he := dirVar_mul_mem h c .y
    simpa [hm,dirVar,c,cellMono,pow_succ'] using he

/-- The column relation at the right end of a nonempty row. -/
theorem border_mem {v : ChartVar ρ → ℂ} (h : IsChartPoint ρ (infinitesimal 0 v))
    (c : Cell ρ) (hc : step .x c.val = (r,ρ.rowLen r)) :
    cellMono (r,ρ.rowLen r) - border c v ∈ pointIdeal ρ (infinitesimal 0 v) := by
  have hn : step .x c.val ∉ ρ.cells := by rw [hc]; simp [mem_iff_lt_rowLen]
  have hm (b : Cell ρ) :
      mulMat ρ (infinitesimal 0 v) .x b c = TrivSqZeroExt.inr (tanMat ρ .x v b c) := by
    rw [mulMat,dif_pos hn,Tangent.tanMat_apply,dif_pos hn]
    exact (congrArg (· + TrivSqZeroExt.inr (v ⟨(.x,b,c),hn⟩))
      (show (TrivSqZeroExt.inl (0:ℂ) : D) = 0 from rfl)).trans (zero_add _)
  rw [← hc,cellMono_step]
  simpa only [hm,border,eps] using dirVar_mul_mem h c .x

/-- The rightmost standard cell is a predecessor of the row border. -/
theorem predecessor (hr : 0 < ρ.rowLen r) :
    ∃ c : Cell ρ, step .x c.val = (r,ρ.rowLen r) := by
  exact ⟨⟨(r,ρ.rowLen r-1),mem_iff_lt_rowLen.mpr (by omega)⟩,
    Prod.ext rfl (Nat.sub_add_cancel hr)⟩

/-- The correction of every exterior monomial is zero modulo a dual
number chart ideal specializing to the monomial point. -/
def Exterior (ρ : YoungDiagram) (I : Ideal (PlaneOver D)) : Prop :=
  ∀ r k, ρ.rowLen r ≤ k → ∀ d, eps d * cellMono (r,k) ∈ I

/-- The first-order term of a border relation disappears when multiplied
by ε, so all exterior monomials are killed by ε. -/
theorem exterior_of_chart {v : ChartVar ρ → ℂ} (h : IsChartPoint ρ (infinitesimal 0 v))
    (hv : FirstColumn v) : Exterior ρ (pointIdeal ρ (infinitesimal 0 v)) := by
  intro r k hk d
  let I := pointIdeal ρ (infinitesimal 0 v)
  have he : eps d * cellMono (r,ρ.rowLen r) ∈ I := by
    by_cases hz : ρ.rowLen r = 0
    · simp only [cellMono,hz,pow_zero,one_mul]
      exact I.mul_mem_left _ (padded_row h hv hz)
    obtain ⟨c,hc⟩ := predecessor (Nat.pos_of_ne_zero hz)
    have he := I.mul_mem_left (eps d) (border_mem h c hc)
    rw [mul_sub,show eps d * border c v = 0 by
      simp [border,Finset.mul_sum,← mul_assoc],sub_zero] at he
    exact he
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [cellMono,pow_add,mul_right_comm,← mul_assoc (eps d) _ (X 0 ^ s)]
  exact I.mul_mem_right _ he

/-- The common row vector is extended by zero beyond the padding. -/
def padded (u : Rows ℂ n) (s : Fin 3) (r : ℕ) : ℂ :=
  if h : r < n then u (s,⟨r,h⟩) else 0

/-- A nonzero prescribed row is at least as wide as the requested weight. -/
theorem padded_width (h : Realized T l u i) (s : Fin 3) (r : ℕ)
    (hu : padded u s r ≠ 0) : i ≤ (T.part s).rowLen r := by
  unfold padded at hu
  split at hu
  · rename_i hr
    exact realized_width h (s,⟨r,hr⟩) hu
  · contradiction

/-- A weight vector with positive first coordinate gives zero in the
y border column of any cell with abscissa zero. -/
theorem firstColumn_of_weight {v : ChartVar ρ → ℂ}
    (h : v ∈ wtPiece (chartWt ρ) (lowerWt a l)) : FirstColumn v := by
  intro c hc b
  rw [Tangent.tanMat_apply]
  split
  · apply h
    intro he
    have hh := congrArg (fun w : TBasis →₀ ℤ => w .e1) he
    simp [chartWt,dirWt,cellWt,lowerWt,wt2,hc] at hh
    omega
  · rfl

/-- For a single lower weight, the only possible nonzero term in a
border column is the requested target. The equation also holds when
that target is exterior, modulo any ideal killing exterior corrections. -/
theorem weight_border {v : ChartVar ρ → ℂ} (h : v ∈ wtPiece (chartWt ρ) (lowerWt a l))
    (c : Cell ρ) (hc : step .x c.val = (r,ρ.rowLen r)) {d : ℂ}
    (hw : d ≠ 0 → a+1 ≤ ρ.rowLen r)
    (he : ρ.rowLen r - ρ.rowLen (r+l) ≤ a → xRow ρ a l r v = d)
    {I : Ideal (PlaneOver D)} (hi : Exterior ρ I) :
    border c v - eps d * cellMono (r+l,ρ.rowLen r-(a+1)) ∈ I := by
  have hc₁ : c.val.1 = r := congrArg Prod.fst hc
  have hc₂ : c.val.2 + 1 = ρ.rowLen r := congrArg Prod.snd hc
  have hz (b : Cell ρ) (hb : tanMat ρ .x v b c ≠ 0) :
      b.val = (r+l,ρ.rowLen r-(a+1)) ∧ a < ρ.rowLen r := by
    have hn : step .x c.val ∉ ρ.cells := by rw [hc]; simp [mem_iff_lt_rowLen]
    have hh : chartWt ρ ⟨(.x,b,c),hn⟩ = lowerWt a l := by
      by_contra hm
      apply hb
      rw [Tangent.tanMat_apply,dif_pos hn]
      exact h _ hm
    have h₁ := congrArg (fun w : TBasis →₀ ℤ => w .e1) hh
    have h₂ := congrArg (fun w : TBasis →₀ ℤ => w .e2) hh
    simp [chartWt,dirWt,cellWt,lowerWt,wt2] at h₁ h₂
    exact ⟨Prod.ext (by dsimp; omega) (by dsimp; omega),by omega⟩
  by_cases hs : a < ρ.rowLen r ∧ ρ.rowLen r - (a+1) < ρ.rowLen (r+l)
  · let b : Cell ρ := ⟨(r+l,ρ.rowLen r-(a+1)),mem_iff_lt_rowLen.mpr hs.2⟩
    have hb : tanMat ρ .x v b c = d := by
      specialize he (by omega)
      rw [xRow,dif_pos hs] at he
      have hh : ∀ h, (⟨(r,ρ.rowLen r-1),h⟩ : Cell ρ) = c :=
        fun _ => Subtype.ext (Prod.ext hc₁.symm (by dsimp; omega))
      simp only [LinearMap.coe_mk,AddHom.coe_mk,hh] at he
      exact he
    rw [border,Finset.sum_eq_single b,hb]
    · change eps d * cellMono b.val - eps d * cellMono b.val ∈ I
      rw [sub_self]
      exact I.zero_mem
    · intro x _ hx
      have : tanMat ρ .x v x c = 0 := by
        by_contra hne
        exact hx (Subtype.ext (hz x hne).1)
      simp [this]
    · simp
  have hzero (b : Cell ρ) : tanMat ρ .x v b c = 0 := by
    by_contra hn
    obtain ⟨hb,ha⟩ := hz b hn
    exact hs ⟨ha,mem_iff_lt_rowLen.mp (hb ▸ b.property)⟩
  simp only [border,hzero,eps_zero,zero_mul,Finset.sum_const_zero,zero_sub]
  apply I.neg_mem
  by_cases hd : d = 0
  · simp [hd]
  exact hi _ _ (by specialize hw hd; omega) d

/-- A single tangent giving the requested coefficients on all three
sides, with an arbitrary polynomial factor in the source coordinate. -/
structure LocalCorrection (T : Triple) (i l : ℕ) (u : Rows ℂ n) (P : Polynomial ℂ)
    (v : Vectors T) : Prop where
  /-- Tangency to the reduced union at the origin. -/
  tangent_mem : v ∈ tangent T
  /-- Width-zero rows have no correction. -/
  first : ∀ s, FirstColumn (side T v s)
  /-- The x border agrees modulo all exterior corrections. -/
  row : ∀ s r (c : Cell (T.part s)), step .x c.val = (r,T.d s r) →
    ∀ I, Exterior (T.part s) I →
    border c (side T v s) -
      eps (padded u s r) * cellMono (r+l,T.d s r-i) * horizontal D P ∈ I

/-- A single weight gives the constant term in the local correction. -/
theorem local_one (ht : T.One) (fit : ∀ s r, n ≤ r → T.d s r = 0) (h : Realized T l u (a+1)) :
    ∃ v, LocalCorrection T (a+1) l u 1 v := by
  obtain ⟨z,hz⟩ := h
  have hw (s : Fin 3) : side T z.val s ∈ wtPiece (chartWt (T.part s)) (lowerWt a l) := by
    obtain ⟨hm,hn,hl⟩ := comp_mem_wtPiece (γ := lowerWt a l) z.property.2
    fin_cases s
    · exact hm
    · exact hn
    · exact hl
  have hv := z.property.1
  rw [span_tc_eq_tan ht] at hv
  refine ⟨z.val,hv,fun s => firstColumn_of_weight (hw s),?_⟩
  intro s r c hc I hI
  rw [map_one,mul_one]
  apply weight_border (hw s) c hc (padded_width (T := T) (i := a+1) (l := l) ⟨z,hz⟩ s r) _ hI
  intro hkeep
  by_cases hr : r < n
  · rw [padded,dif_pos hr]
    have hh := hz (s,⟨r,hr⟩) hkeep
    fin_cases s <;> exact hh
  · rw [padded,dif_neg hr]
    exfalso
    have h₁ := mem_iff_lt_rowLen.mp (show (c.val.1,c.val.2) ∈ T.part s from c.property)
    have h₂ : c.val.1 = r := congrArg Prod.fst hc
    have he : (T.part s).rowLen r = 0 := fit s r (Nat.le_of_not_lt hr)
    rw [h₂,he] at h₁
    omega

/-- Removing the constant term lowers the first weight by one. This
constructs a single tangent for an arbitrary polynomial by induction
on the number of available weights. -/
theorem local_polynomial (ht : T.One) (fit : ∀ s r, n ≤ r → T.d s r = 0)
    (h : ∀ k ≤ i, Realized T l u k) (P : Polynomial ℂ) :
    ∃ v, LocalCorrection T i l u P v := by
  induction i generalizing P with
  | zero =>
    refine ⟨0,(tangent T).zero_mem,?_,?_⟩
    · intro s c _ b
      rw [show side T 0 s = 0 by fin_cases s <;> rfl,map_zero]
      rfl
    · intro s r c _ I hI
      have hle : (T.part s).rowLen (r+l) ≤ T.d s r :=
        (T.part s).rowLen_anti _ _ (Nat.le_add_right _ _)
      rw [show side T 0 s = 0 by fin_cases s <;> rfl,show border c 0 = 0 by simp [border],
        zero_sub,Nat.sub_zero]
      exact I.neg_mem (I.mul_mem_right _ (hI _ _ hle _))
  | succ i ih =>
    obtain ⟨v,hv⟩ := ih (fun k hk => h k (by omega)) P.divX
    obtain ⟨w,hw⟩ := local_one ht fit (h _ le_rfl)
    refine ⟨v + P.coeff 0 • w,(tangent T).add_mem hv.tangent_mem
      ((tangent T).smul_mem _ hw.tangent_mem),?_,?_⟩
    · intro s c hc b
      rw [show side T (v + P.coeff 0 • w) s = side T v s + P.coeff 0 • side T w s by
        fin_cases s <;> rfl,map_add,map_smul,Matrix.add_apply,Matrix.smul_apply,
        hv.first s c hc b,hw.first s c hc b,smul_zero,add_zero]
    · intro s r c hc I hI
      have h₁ := hv.row s r c hc I hI
      have h₂ := hw.row s r c hc I hI
      rw [map_one,mul_one] at h₂
      have he : eps (padded u s r) * cellMono (r+l,T.d s r-i) =
          eps (padded u s r) * cellMono (r+l,T.d s r-(i+1)) * X 0 := by
        by_cases h0 : padded u s r = 0
        · simp [h0]
        have hi : i+1 ≤ T.d s r := padded_width (h _ le_rfl) s r h0
        rw [show T.d s r-i = T.d s r-(i+1)+1 by omega]
        simp only [cellMono,pow_succ]
        ring
      rw [he] at h₁
      rw [show side T (v + P.coeff 0 • w) s = side T v s + P.coeff 0 • side T w s by
        fin_cases s <;> rfl,border_add]
      have hp : horizontal D P =
          X 0 * horizontal D P.divX + horizontal D (Polynomial.C (P.coeff 0)) := by
        conv_lhs => rw [← P.X_mul_divX_add]
        rw [map_add,map_mul,horizontal_X]
      rw [hp]
      convert I.add_mem h₁ (I.mul_mem_left (horizontal D (Polynomial.C (P.coeff 0))) h₂) using 1
      ring

/-- Every local polynomial correction gives an actual row relation
in the corresponding dual number ideal, including on padded rows. -/
theorem LocalCorrection.equation {P : Polynomial ℂ} {v : Vectors T}
    (h : LocalCorrection T i l u P v) (ht : T.One) (s : Fin 3) (r : ℕ) :
    cellMono (r,T.d s r) -
        eps (padded u s r) * cellMono (r+l,T.d s r-i) * horizontal D P ∈
      pointIdeal (T.part s) (infinitesimal 0 (side T v s)) := by
  have hc := charts_at_tangent (origin_member ht) h.tangent_mem s
  rw [show side T 0 s = 0 by fin_cases s <;> rfl] at hc
  let I := pointIdeal (T.part s) (infinitesimal 0 (side T v s))
  have he := exterior_of_chart hc (h.first s)
  by_cases hz : T.d s r = 0
  · have hz' : (T.part s).rowLen r = 0 := hz
    refine I.sub_mem ?_ (I.mul_mem_right _ (he _ _ ?_ _))
    · simpa only [hz,cellMono,pow_zero,one_mul] using padded_row hc (h.first s) hz'
    · exact ((T.part s).rowLen_anti r (r+l) (Nat.le_add_right _ _)).trans (by omega)
  obtain ⟨c,hh⟩ := predecessor (ρ := T.part s) (r := r) (Nat.pos_of_ne_zero hz)
  have hh' := I.add_mem (border_mem hc c hh) (h.row s r c hh I he)
  rw [sub_add_sub_cancel] at hh'
  exact hh'

end UnionCorr.StanleySmooth.Honeycomb
end
