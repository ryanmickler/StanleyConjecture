import StanleyConj.HookRibbonScaledAxes

/-!
# The exterior Euler factors in scaled variables

Equations (2) and (3) of `notes/hook_family/scaled_dilation.md` at
`da87d9f`. A physical weight `(i,j)` denotes `q^i t^(-j)`. Every linear
normal has degree one at fixed `q,t`. We keep the common Laurent
monomial until the comparison on the plane.
-/

noncomputable section
namespace SymFun.HookRibbon.Scaled

open Characters Circular Finset Geo UnionCorr UnionCorr.StairTC

variable {σ E : Type} [Fintype σ] [Fintype E] {p : ℕ}

/-- The weight lattice of the ambient plane with scalar degree. -/
abbrev Weight := TBasis →₀ ℤ

/-- A linear normal is lower precisely when its second weight is positive. -/
def low (w : Weight) : Prop := 0 < w .e2

instance (w : Weight) : Decidable (low w) := inferInstanceAs (Decidable (0 < w .e2))

/-- Exponent of an original normal character after `t=su`. -/
def linear (w : Weight) : Dir p → ℤ
  | .q => w .e1
  | .s => -w .e2
  | .u => 1 - w .e2
  | .ratio _ => 0

/-- Orient a normal by inverting its character at a lower site. -/
def normal (D : Axes σ p) (w : Weight) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j =>
    (if low w then -linear w (D.dir j) else linear w (D.dir j)).toNat

/-- A lower normal has at least one inverse power of `t`, enough to cancel
the inverse dilation in the oriented weight. -/
theorem normal_apply (D : Axes σ p) {w : Weight} (h : NormalSign w) (j : σ) :
    (normal D w j : ℤ) = if low w then -linear w (D.dir j) else linear w (D.dir j) := by
  apply Int.toNat_of_nonneg
  by_cases hl : low w <;> simp only [hl, ite_true, ite_false] <;>
    unfold low at hl <;> cases D.dir j <;> simp only [linear] <;> rcases h with h|h <;> omega

/-- Even after dilation and the ratios are forgotten, one of the two
plane variables occurs in every oriented normal. -/
theorem normal_ne (D : Axes σ p) {w : Weight} (h : NormalSign w) : normal D w ≠ 0 := by
  intro he
  have hq := normal_apply D h D.q
  have hs := normal_apply D h D.s
  rw [he, D.hq] at hq
  rw [he, D.hs] at hs
  by_cases hl : low w <;> simp [hl, linear] at hq hs <;> rcases h with h|h <;> omega

/-- Number of inverse normals, with multiplicities. -/
def lower (w : E → Weight) := (univ.filter (fun i => low (w i))).card

/-- Claim K adds the two plane powers `C` and `B`, with `t=su`. -/
def unitDegree (C B : ℕ) : Dir p → ℤ
  | .q => C
  | .s | .u => B
  | .ratio _ => 0

/-- Laurent shift common to all intervals after inverting the lower normals. -/
def outside (w : E → Weight) (C B : ℕ) (j : Dir p) : ℤ :=
  unitDegree C B j + ∑ i ∈ univ.filter (fun i => low (w i)), linear (w i) j

/-- The difference of the exterior dilation and `s` exponents counts the
lower normals. -/
theorem outside_u (w : E → Weight) (C B : ℕ) :
    outside w C B (.u : Dir p) = outside w C B (.s : Dir p) + lower w := by
  simp [outside, unitDegree, linear, lower, sum_sub_distrib]
  ring

/-- The exterior factor does not depend on the matrix spans and gaps. -/
theorem outside_ratio (w : E → Weight) (C B : ℕ) (v : HookVar p) :
    outside w C B (.ratio v) = 0 := by simp [outside, unitDegree, linear]

/-- The physical Claim K unit times the original linear Euler product,
before any cancellation with the matrix terms. -/
def external (D : Axes σ p) (N C B : ℕ) (w : E → Weight) : Rat σ :=
  (-1) ^ N * laurent (unitDegree C B ∘ D.dir) *
    ∏ i, (1 - laurent (linear (w i) ∘ D.dir))

/-- The Euler factor of an inverse site contributes the original weight
to the shift and one minus sign. -/
theorem linear_factor (D : Axes σ p) {w : Weight} (h : NormalSign w) :
    1 - laurent (linear w ∘ D.dir) =
      (if low w then -laurent (linear w ∘ D.dir) else 1) *
        (1 - character (normal D w)) := by
  rw [← laurent_nat]
  by_cases hl : low w
  · have he : (fun j => (normal D w j : ℤ)) = -(linear w ∘ D.dir) := by
      funext j
      rw [normal_apply D h, ite_eq_left hl]
      rfl
    rw [ite_eq_left hl, he, laurent_neg]
    have hn : laurent (linear w ∘ D.dir) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (indet_ne_zero i)
    field_simp
    ring
  · have he : (fun j => (normal D w j : ℤ)) = linear w ∘ D.dir := by
      funext j
      rw [normal_apply D h, ite_eq_right hl]
      rfl
    rw [ite_eq_right hl, he, one_mul]

/-- Orienting all the normals gives one common signed Laurent monomial. -/
theorem external_eq (D : Axes σ p) (N C B : ℕ) {w : E → Weight}
    (hw : ∀ e, NormalSign (w e)) :
    external D N C B w = (-1) ^ (N + lower w) * laurent (outside w C B ∘ D.dir) *
      ∏ i, (1 - character (normal D (w i))) := by
  classical
  let L := univ.filter (fun i => low (w i))
  have he : outside w C B ∘ D.dir =
      unitDegree C B ∘ D.dir + ∑ i ∈ L, linear (w i) ∘ D.dir := by
    ext j
    simp [outside, L]
  have hsum (s : Finset E) :
      laurent (∑ i ∈ s, linear (w i) ∘ D.dir) =
        ∏ i ∈ s, laurent (linear (w i) ∘ D.dir) := by
    induction s using Finset.induction_on with
    | empty => simp [laurent]
    | insert i s hi ih => rw [sum_insert hi, prod_insert hi, laurent_add, ih]
  simp only [external, linear_factor D (hw _), prod_mul_distrib, ← prod_filter]
  rw [he, laurent_add, hsum, prod_neg, pow_add]
  unfold L lower
  ring

end SymFun.HookRibbon.Scaled
