import StanleyConj.HoneycombDiagram

/-!
# Reading the lower tangent weight on row ends

In the proof of `notes/stanley_8_5/canonical_diagram/canonical_diagram.md`, §Row annihilators
(6d4d077), the free axes are omitted by restricting to E. We prove directly
on the multiplication chart that the remaining row coefficients determine
the entire tangent vector. Commutation determines the derivative of Y
from that of X since the first column has no positive first weight.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram

open WGA KTT
variable {ρ : YoungDiagram} {a l : ℕ} {T : Triple} {n : ℕ}

/-- A retained lower tangent weight, in column then row order. -/
def lowerWt (a l : ℕ) := wt2 ((a : ℤ)+1) (-(l : ℤ))

/-- Evaluate the x border coefficient in row i of one shape. Both
the source predecessor and the prescribed target must be standard. -/
def xRow (ρ : YoungDiagram) (a l i : ℕ) : (ChartVar ρ → ℂ) →ₗ[ℂ] ℂ :=
  if h : a < ρ.rowLen i ∧ ρ.rowLen i - (a+1) < ρ.rowLen (i+l) then
    let c : Cell ρ := ⟨(i,ρ.rowLen i - 1), mem_iff_lt_rowLen.mpr (by omega)⟩
    let b : Cell ρ := ⟨(i+l,ρ.rowLen i - (a+1)), mem_iff_lt_rowLen.mpr h.2⟩
    { toFun := fun z => tanMat ρ .x z b c
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  else 0

/-- A nonzero x derivative at this weight has the prescribed row and
column. In particular it comes from a kept row. -/
theorem x_entry {z : ChartVar ρ → ℂ} (hw : z ∈ wtPiece (chartWt ρ) (lowerWt a l))
    (b c : Cell ρ) (hne : tanMat ρ .x z b c ≠ 0) :
    let i := c.val.1
    ρ.rowLen i - ρ.rowLen (i+l) ≤ a ∧
    xRow ρ a l i z = tanMat ρ .x z b c := by
  have hc : step .x c.val ∉ ρ.cells :=
    fun h => hne (Tangent.tanMat_of_mem .x z b c h)
  have hwt : chartWt ρ ⟨(.x,b,c),hc⟩ = lowerWt a l := by
    by_contra h
    apply hne
    rw [Tangent.tanMat_apply, dif_pos hc]
    exact hw _ h
  have h₁ := congrArg (fun w : TBasis →₀ ℤ => w .e1) hwt
  have h₂ := congrArg (fun w : TBasis →₀ ℤ => w .e2) hwt
  simp [chartWt, dirWt, cellWt, lowerWt, wt2] at h₁ h₂
  have hn := mem_iff_lt_rowLen.mp (show (c.val.1,c.val.2) ∈ ρ from c.property)
  have hb := mem_iff_lt_rowLen.mp (show (b.val.1,b.val.2) ∈ ρ from b.property)
  have he : ¬ c.val.2 + 1 < ρ.rowLen c.val.1 := fun h => hc (mem_iff_lt_rowLen.mpr h)
  have hj : b.val.1 = c.val.1+l := by omega
  rw [hj] at hb
  dsimp only
  refine ⟨by omega, ?_⟩
  rw [xRow, dif_pos (by constructor <;> omega)]
  have hc' : ∀ (h : (c.val.1,ρ.rowLen c.val.1 - 1) ∈ ρ.cells),
      (⟨_, h⟩ : Cell ρ) = c := fun _ => Subtype.ext (Prod.ext rfl (by dsimp; omega))
  have hb' : ∀ (h : (c.val.1+l,ρ.rowLen c.val.1 - (a+1)) ∈ ρ.cells),
      (⟨_, h⟩ : Cell ρ) = b := fun _ => Subtype.ext (Prod.ext hj.symm (by dsimp; omega))
  simp only [LinearMap.coe_mk, AddHom.coe_mk, hc', hb']

/-- At positive first weight the y derivative vanishes if the x derivative
does. The first column vanishes by weight, and multiplication by X gives
the rest of each row. -/
theorem y_zero {z : ChartVar ρ → ℂ} (ht : z ∈ tanSpace ρ)
    (hw : z ∈ wtPiece (chartWt ρ) (lowerWt a l)) (hx : tanMat ρ .x z = 0) :
    tanMat ρ .y z = 0 := by
  have comm : mat0 ρ .x * tanMat ρ .y z = tanMat ρ .y z * mat0 ρ .x := by
    have h : delta ρ z = 0 := ht
    simpa [delta, hx, sub_eq_zero] using h
  suffices h : ∀ j, ∀ c : Cell ρ, c.val.2 = j → ∀ b, tanMat ρ .y z b c = 0 by
    exact Matrix.ext fun b c => h _ c rfl b
  intro j
  induction j with
  | zero =>
    intro c hc b
    rw [Tangent.tanMat_apply]
    split
    · apply hw
      intro he
      have h := congrArg (fun w : TBasis →₀ ℤ => w .e1) he
      simp [chartWt, dirWt, cellWt, lowerWt, wt2, hc] at h
      omega
    · rfl
  | succ j ih =>
    intro c hc b
    let d : Cell ρ := ⟨(c.val.1,j), ρ.up_left_mem le_rfl (by omega : j ≤ c.val.2) c.property⟩
    have hd : step .x d.val = c.val := Prod.ext rfl hc.symm
    have he : step .x d.val ∈ ρ.cells := hd.symm ▸ c.property
    have heq := congrArg (fun M : Matrix (Cell ρ) (Cell ρ) ℂ => M b d) comm.symm
    rw [mul_mat0_apply, dif_pos he, show (⟨_,he⟩ : Cell ρ) = c from Subtype.ext hd,
      Matrix.mul_apply] at heq
    exact heq.trans (Finset.sum_eq_zero fun k _ => by rw [ih d rfl k, mul_zero])

/-- The kept coefficients detect vectors on the single-chart weight space. -/
theorem detect {z : ChartVar ρ → ℂ} (ht : z ∈ tanSpace ρ)
    (hw : z ∈ wtPiece (chartWt ρ) (lowerWt a l))
    (fit : ∀ i, n ≤ i → ρ.rowLen i = 0)
    (hz : ∀ i : Fin n, ρ.rowLen i - ρ.rowLen (i.val+l) ≤ a → xRow ρ a l i z = 0) :
    z = 0 := by
  have hx : tanMat ρ .x z = 0 := by
    ext b c
    by_contra h
    have h' : tanMat ρ .x z b c ≠ 0 := h
    obtain ⟨hkept, he⟩ := x_entry hw b c h'
    have hi : c.val.1 < n := by
      have hm := mem_iff_lt_rowLen.mp (show (c.val.1,c.val.2) ∈ ρ from c.property)
      by_contra! hn
      rw [fit _ hn] at hm
      omega
    exact h' (he.symm.trans (hz ⟨_,hi⟩ hkept))
  exact Tangent.tan_inj z hx (y_zero ht hw hx)

/-- The weight space used on the whole triple. -/
abbrev Piece (T : Triple) (a l : ℕ) := lowerPiece T.μ T.ν T.lam (a,l)

/-- Simultaneous row observation on the three charts. -/
def observe (T : Triple) (n a l : ℕ) : Piece T a l →ₗ[ℂ] Rows ℂ n where
  toFun z r :=
    if r.1 = 0 then xRow T.μ a l r.2 (comp1 z.val)
    else if r.1 = 1 then xRow T.ν a l r.2 (comp2 z.val)
    else xRow T.lam a l r.2 (comp3 z.val)
  map_add' z w := by
    funext ⟨s,i⟩
    fin_cases s
    · exact map_add (xRow T.μ a l i) (comp1 z.val) (comp1 w.val)
    · exact map_add (xRow T.ν a l i) (comp2 z.val) (comp2 w.val)
    · exact map_add (xRow T.lam a l i) (comp3 z.val) (comp3 w.val)
  map_smul' c z := by
    funext ⟨s,i⟩
    fin_cases s
    · exact map_smul (xRow T.μ a l i) c (comp1 z.val)
    · exact map_smul (xRow T.ν a l i) c (comp2 z.val)
    · exact map_smul (xRow T.lam a l i) c (comp3 z.val)

/-- Pair the observed coefficients with the entries on the kept rows.
The pairing is bilinear, without complex conjugation. -/
def rowDual (T : Triple) (n a l : ℕ) :
    Piece T a l →ₗ[ℂ] Module.Dual ℂ (eligible ℂ n T a l) where
  toFun z :=
    { toFun := fun u => ∑ i, u.val i * observe T n a l z i
      map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [Finset.mul_sum, mul_assoc] }
  map_add' x y := by ext u; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext u
    simp [Finset.mul_sum, mul_left_comm]

/-- Evaluating a kept unit row returns its own coefficient. -/
theorem rowDual_unit (z : Piece T a l) (s : Fin 3) (i : Fin n)
    (hi : T.d s i - T.d s (i.val+l) ≤ a) :
    rowDual T n a l z ⟨_, unitRow_mem ℂ T n a l s i hi⟩ = observe T n a l z (s,i) := by
  simp [rowDual, unitRow, Pi.single_apply]

/-- The observation map separates tangent vectors. In particular the row
annihilator loses no multiplicity in passing from the full chart to E. -/
theorem rowDual_injective (fit : T.Fits n) (a l : ℕ) :
    Function.Injective (rowDual T n a l) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have hv : z.val ∈ vT T.μ T.ν T.lam :=
    (Submodule.span_le.mpr (fun _ h => tcZero_le_vT h) :
      Submodule.span ℂ (tcZero T.μ T.ν T.lam) ≤ vT T.μ T.ν T.lam) z.property.1
  obtain ⟨hm,hn,hl⟩ := mem_vT.mp hv
  obtain ⟨wm,wn,wl⟩ := comp_mem_wtPiece (γ := lowerWt a l) z.property.2
  have he (s : Fin 3) (i : Fin n) (hi : T.d s i - T.d s (i.val+l) ≤ a) :
      observe T n a l z (s,i) = 0 := by rw [← rowDual_unit z s i hi, hz]; rfl
  have h₁ := detect hm wm (fun i hi => (fit 0 i hi).1) (he 0)
  have h₂ := detect hn wn (fun i hi => (fit 1 i hi).1) (he 1)
  have h₃ := detect hl wl (fun i hi => (fit 2 i hi).1) (he 2)
  apply Subtype.ext
  funext i
  rcases i with i | i | i
  · exact congrFun h₁ i
  · exact congrFun h₂ i
  · exact congrFun h₃ i

/-- Geometric H, embedded back in the common padded space after taking
the ordinary annihilator of the observed row functionals on E. -/
def geometric (n : ℕ) (T : Triple) (a l : ℕ) : Submodule ℂ (Rows ℂ n) :=
  (LinearMap.range (rowDual T n a l)).dualCoannihilator.map (eligible ℂ n T a l).subtype

/-- The geometric row codimension is exactly the tangent multiplicity. -/
theorem geometric_rank (fit : T.Fits n) (a l : ℕ) :
    finrank ℂ (eligible ℂ n T a l) - finrank ℂ (geometric n T a l) =
      finrank ℂ (Piece T a l) := by
  have hr := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (LinearMap.range (rowDual T n a l))
  rw [LinearMap.finrank_range_of_inj (rowDual_injective fit a l)] at hr
  unfold geometric
  rw [Submodule.finrank_map_subtype_eq, ← hr,
    Nat.add_sub_cancel]

/-- Consequently the actual row annihilator computes the canonical
lower multiplicity at multiplicity one. -/
theorem geometric_count (fit : T.Fits n) (hc : T.One) (a l : ℕ) :
    countFromTriple T.μ T.ν T.lam (a,l) .L =
      finrank ℂ (eligible ℂ n T a l) - finrank ℂ (geometric n T a l) :=
  (lower_count_eq_finrank hc (a,l)).trans (geometric_rank fit a l).symm

end UnionCorr.StanleySmooth.Honeycomb
end
