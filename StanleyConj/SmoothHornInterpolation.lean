import StanleyConj.SmoothHornTests
import StanleyConj.WGAChartNum
import StanleyConj.WGAChartNested

/-!
# Interpolation of the ordered point tests

For §1, Lemma 1 of `notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026), reduce
powers in each slot by the output chart matrices. This gives a regular
chart coefficient. On a reduced configuration it is a linear combination
of point evaluations. At the monomial output it is a monomial coefficient.
-/

open MvPolynomial Finset

noncomputable section

namespace UnionCorr.StanleySmooth.Horn

open WGA Window

variable {k : ℕ} {R S : Type*} [CommRing R] [CommRing S] {ρ : YoungDiagram}

/-- An ordered configuration on the output chart, together with the
specialization of the ambient coefficients. -/
structure Configuration (ρ : YoungDiagram) (R : Type*) [CommRing R] where
  /-- Values of all chart coefficients. -/
  base : R →+* ℂ
  /-- Coordinates of the ordered points. -/
  points : Cell ρ → Fin 2 → ℂ

/-- Select an ordered tuple of slots, allowing repeated points. -/
def Configuration.tuple (p : Configuration ρ R) (j : Fin k → Cell ρ) : Tuple k R ℂ :=
  ⟨p.base, fun i => p.points (j i) 0, fun i => p.points (j i) 1⟩

/-- All ordered tuples selected from a set of configurations. -/
def tuples (k : ℕ) (D : Set (Configuration ρ R)) : Set (Tuple k R ℂ) :=
  {t | ∃ p ∈ D, ∃ j : Fin k → Cell ρ, p.tuple j = t}

/-- The weights `W` recover the coefficient at each standard monomial by
interpolating the values of any monomial at the configuration. -/
def Interpolates (z : ChartVar ρ → R) (p : Configuration ρ R)
    (W : Matrix (Cell ρ) (Cell ρ) ℂ) : Prop :=
  ∀ (c : Cell ρ) (a b : ℕ), p.base (piCol ρ z (a, b) c) =
    ∑ j, W c j * (p.points j 0 ^ b * p.points j 1 ^ a)

/-- Summing the values of a slot monomial against the product of the
interpolation weights gives the product of the normal form coefficients. -/
theorem interpolate_monomial (z : ChartVar ρ → R) (p : Configuration ρ R)
    (W : Matrix (Cell ρ) (Cell ρ) ℂ) (hw : Interpolates z p W)
    (c : Fin k → Cell ρ) (d e : Fin k →₀ ℕ) (a : R) :
    p.base (a * ∏ i, piCol ρ z (e i, d i) (c i)) =
      ∑ j : Fin k → Cell ρ, (∏ i, W (c i) (j i)) *
        (p.tuple j).value (monomial d (monomial e a)) := by
  rw [map_mul, map_prod]
  unfold Interpolates at hw
  simp_rw [hw]
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Tuple.value, eval₂Hom_monomial, eval₂Hom_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finset.prod_mul_distrib,
    Finset.prod_mul_distrib]
  dsimp only [Configuration.tuple]
  ring

/-- A slot monomial reduces at the origin to the indicated monomial
coefficient, including the case where one of its powers lies outside
the diagram. -/
theorem reduce_monomial (z : ChartVar ρ → R) (φ : R →+* S) (hz : φ ∘ z = 0)
    (c : Fin k → Cell ρ) (d e : Fin k →₀ ℕ) (a : R) :
    φ (a * ∏ i, piCol ρ z (e i, d i) (c i)) =
      coeff (Finsupp.equivFunOnFinite.symm fun i => (c i).1.1)
        (coeff (Finsupp.equivFunOnFinite.symm fun i => (c i).1.2)
          (mapSlots k φ (monomial d (monomial e a)))) := by
  classical
  let dx := Finsupp.equivFunOnFinite.symm (fun i => (c i).1.2)
  let dy := Finsupp.equivFunOnFinite.symm (fun i => (c i).1.1)
  have hc (i : Fin k) : φ (piCol ρ z (e i, d i) (c i)) =
      if (c i).1 = (e i, d i) then 1 else 0 := by
    have he := congrFun (ChartNum.comp_piCol φ ρ z (e i, d i)) (c i)
    rw [hz, ChartNum.piCol_zero] at he
    exact he
  rw [map_mul, map_prod, mapSlots, map_monomial, map_monomial, coeff_monomial]
  by_cases h : ∀ i, (c i).1 = (e i, d i)
  · have hx : d = dx := Finsupp.ext fun i => (congrArg Prod.snd (h i)).symm
    have hy : e = dy := Finsupp.ext fun i => (congrArg Prod.fst (h i)).symm
    rw [if_pos hx, coeff_monomial, if_pos hy]
    simp [hc, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [prod_eq_zero (mem_univ i) ((hc i).trans (if_neg hi)), mul_zero]
    split_ifs with hx
    · rw [coeff_monomial, if_neg]
      intro hy
      apply hi
      rw [hx, hy]
      rfl
    · rw [coeff_zero]

/-- Each tensor coordinate has a polynomial representative over the base
chart ring. Its specialization at the monomial output extracts the indicated
coefficient. On every interpolating configuration it is a weighted sum of
ordered tuple evaluations. -/
theorem exists_tensor_coordinate (z : ChartVar ρ → R) (φ : R →+* S) (hz : φ ∘ z = 0)
    (c : Fin k → Cell ρ) (u : Slots k R) :
    ∃ a : R,
      φ a = coeff (Finsupp.equivFunOnFinite.symm fun i => (c i).1.1)
        (coeff (Finsupp.equivFunOnFinite.symm fun i => (c i).1.2) (mapSlots k φ u)) ∧
      ∀ (p : Configuration ρ R) W, Interpolates z p W →
        p.base a = ∑ j : Fin k → Cell ρ, (∏ i, W (c i) (j i)) * (p.tuple j).value u := by
  let P (v : Slots k R) := ∃ a : R,
      φ a = coeff (Finsupp.equivFunOnFinite.symm fun i => (c i).1.1)
        (coeff (Finsupp.equivFunOnFinite.symm fun i => (c i).1.2) (mapSlots k φ v)) ∧
      ∀ (p : Configuration ρ R) W, Interpolates z p W →
        p.base a = ∑ j : Fin k → Cell ρ, (∏ i, W (c i) (j i)) * (p.tuple j).value v
  have hadd (v w : Slots k R) (hv : P v) (hw : P w) : P (v + w) := by
    obtain ⟨a, ha, ha'⟩ := hv
    obtain ⟨b, hb, hb'⟩ := hw
    refine ⟨a + b, ?_, ?_⟩
    · rw [map_add, ha, hb, map_add, coeff_add, coeff_add]
    · intro p W hW
      simp only [map_add, ha' p W hW, hb' p W hW, mul_add, sum_add_distrib]
  change P u
  induction u using MvPolynomial.induction_on' with
  | add v w hv hw => exact hadd v w hv hw
  | monomial d a =>
    induction a using MvPolynomial.induction_on' with
    | add v w hv hw => rw [map_add]; exact hadd _ _ hv hw
    | monomial e a =>
      exact ⟨_, reduce_monomial z φ hz c d e a,
        fun p W hW => interpolate_monomial z p W hW c d e a⟩

/-- Density on the base chart suffices to test every ordered tuple polynomial.
The last box of each chosen rectangle must belong to the output diagram. -/
theorem detects_of_interpolation (D : Set (Configuration ρ R))
    (z : ChartVar ρ → R) (φ : R →+* S) (hz : φ ∘ z = 0)
    (hD : ∀ a, (∀ p ∈ D, p.base a = 0) → φ a = 0)
    (hi : ∀ p ∈ D, ∃ W, Interpolates z p W)
    (b r : Fin k → ℕ) (hbr : ∀ j, (r j, b j) ∈ ρ) :
    Detects (tuples k D) φ b r := by
  intro u hu d e hd he
  let c : Fin k → Cell ρ :=
    fun i => ⟨(e i, d i), ρ.up_left_mem (he i) (hd i) (hbr i)⟩
  obtain ⟨a, ha, ha'⟩ := exists_tensor_coordinate z φ hz c u
  have hx : Finsupp.equivFunOnFinite.symm (fun i => (c i).1.2) = d :=
    Finsupp.ext fun _ => rfl
  have hy : Finsupp.equivFunOnFinite.symm (fun i => (c i).1.1) = e :=
    Finsupp.ext fun _ => rfl
  rw [hx, hy] at ha
  rw [← ha]
  apply hD
  intro p hp
  obtain ⟨W, hW⟩ := hi p hp
  rw [ha' p W hW]
  refine sum_eq_zero fun j _ => ?_
  rw [hu (p.tuple j) ⟨p, hp, j, rfl⟩, mul_zero]

/-- At a point in the support of a chart ideal, evaluating a monomial is the
same as evaluating its normal form in the chart basis. -/
theorem point_normal_form {z : ChartVar ρ → ℂ} (hz : IsChartPoint ρ z)
    (h0 : (0, 0) ∈ ρ.cells) (P : Fin 2 → ℂ)
    (hP : pointIdeal ρ z ≤ RingHom.ker (eval P)) (a b : ℕ) :
    P 0 ^ b * P 1 ^ a =
      ∑ c : Cell ρ, (P 0 ^ c.1.2 * P 1 ^ c.1.1) * piCol ρ z (a, b) c := by
  let f : Plane := cellMono (a, b)
  let v := piCol ρ z (a, b)
  have he : f - ∑ c : Cell ρ, v c • cellMono c.1 ∈ pointIdeal ρ z := by
    rw [ChartBasis.mem_pointIdeal_iff hz h0, map_sub, ChartBasis.phi_sum, sub_eq_zero]
    exact ChartNest.phi_cellMono hz h0 _
  have hv := RingHom.mem_ker.mp (hP he)
  rw [map_sub, sub_eq_zero, map_sum] at hv
  simp only [f, cellMono, map_mul, map_pow, eval_X, smul_eq_C_mul, eval_C] at hv
  refine hv.trans (sum_congr rfl fun c _ => ?_)
  exact mul_comm _ _

/-- The evaluation matrix of the standard monomials at ordered points in
the plane. -/
def evaluationMatrix (ρ : YoungDiagram) (P : Cell ρ → Fin 2 → ℂ) :
    Matrix (Cell ρ) (Cell ρ) ℂ :=
  Matrix.of fun j c => P j 0 ^ c.1.2 * P j 1 ^ c.1.1

open scoped Matrix in
/-- Inverting the standard monomial evaluation matrix supplies interpolation
weights whenever it is nonsingular and the points annihilate the chart ideal. -/
theorem interpolates_of_points (z : ChartVar ρ → R) (p : Configuration ρ R)
    (hz : IsChartPoint ρ (p.base ∘ z)) (h0 : (0, 0) ∈ ρ.cells)
    (hP : ∀ j, pointIdeal ρ (p.base ∘ z) ≤ RingHom.ker (eval (p.points j)))
    (hdet : (evaluationMatrix ρ p.points).det ≠ 0) :
    Interpolates z p (evaluationMatrix ρ p.points)⁻¹ := by
  intro c a b
  let M := evaluationMatrix ρ p.points
  have hv : (fun j => p.points j 0 ^ b * p.points j 1 ^ a) =
      M *ᵥ piCol ρ (p.base ∘ z) (a, b) :=
    funext fun j => point_normal_form hz h0 _ (hP j) a b
  have he := congrArg (fun v => M⁻¹ *ᵥ v) hv
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec] at he
  exact (congrFun (ChartNum.comp_piCol p.base ρ z (a, b)) c).trans (congrFun he.symm c)

end UnionCorr.StanleySmooth.Horn
