import StanleyConj.ZetaStripArcs

/-!
# Quadratic equations and the two pivot coordinates

For the matrix model in §1 of `notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e, 12 December 2026)
we obtain the product equations from the open graph and bA by taking lowest
forms. The two pivots are individually fixed by every monomial symmetry.
-/

open MvPolynomial Geo Matrix
namespace UnionCorr.StripCone
noncomputable section
variable {n : ℕ}
local notation "PolyY" => MvPolynomial (YCoord n) ℂ
local notation "I" => tangentConeIdeal (Yideal n)

/-- The generic B matrix in the coordinate ring of the ambient space. -/
def genericB (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (YCoord n) ℂ) := fun j i => X (.c (.B j i))

/-- A determinant with linear entries on m indices has degree m. -/
private theorem det_linear {m : ℕ} (M : Matrix (Fin m) (Fin m) PolyY)
    (h : ∀ i j, (M i j).IsHomogeneous 1) : M.det.IsHomogeneous m := by
  rw [det_apply']
  apply IsHomogeneous.sum
  intro s _
  have hp := IsHomogeneous.prod Finset.univ (fun i => M (s i) i) (fun _ => 1)
    (fun i _ => h _ _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hp
  have hc := isHomogeneous_C (YCoord n) ((Equiv.Perm.sign s : ℤ) : ℂ)
  rw [map_intCast] at hc
  simpa using hc.mul hp

/-- Each cofactor of B has degree n−1. -/
theorem adjugate_degree (i j : Fin n) : ((genericB n).adjugate i j).IsHomogeneous (n-1) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [adjugate_fin_succ_eq_det_submatrix]
    have hc := isHomogeneous_C (YCoord (m+1)) ((-1 : ℂ) ^ (j.val + i.val))
    rw [map_pow, map_neg, map_one] at hc
    simpa using hc.mul (det_linear ((genericB (m+1)).submatrix j.succAbove i.succAbove)
      (fun _ _ => isHomogeneous_X ℂ _))

/-- The equation bA = adj(B) on the graph has lowest part bA for n ≥ 4. -/
theorem bA_mem (hn : 4 ≤ n) (i j : Fin n) : X (.c .Bp) * X (.c (.A i j)) ∈ I := by
  have he : X (.c .Bp) * X (.c (.A i j)) - (genericB n).adjugate i j ∈ Yideal n := by
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    have hB : (genericB n).map (aeval (R := ℂ) z) = matBY z := by
      ext k l
      simp [genericB, matBY]
    have ha := RingHom.map_adjugate (aeval (R := ℂ) z).toRingHom (genericB n)
    change (genericB n).adjugate.map (aeval (R := ℂ) z) = ((genericB n).map (aeval (R := ℂ) z)).adjugate at ha
    simp only [map_sub, map_mul, aeval_X, sub_eq_zero]
    rw [mul_comm, (eq_div_iff hz.1).mp (hz.2.1 i j), ← hB, ← ha]
    rfl
  have hd := (isHomogeneous_X ℂ (YCoord.c (n := n) .Bp)).mul
    (isHomogeneous_X ℂ (.c (.A i j)))
  have ha := adjugate_degree i j
  have h2 := StairTC.FreeAux.homogeneousComponent_mem_tangentConeIdeal _ he
    (k := 2) ((degGe 2).sub_mem (StairTC.mem_degGe_of_isHomogeneous hd)
      (StairTC.degGe_mono (by omega : 2 ≤ n-1) (StairTC.mem_degGe_of_isHomogeneous ha)))
  simpa only [map_sub, homogeneousComponent_of_mem hd, homogeneousComponent_of_mem ha,
    ite_true, if_neg (show 2 ≠ n-1 by omega), sub_zero] using h2

/-- The (i,k) entry of AB + ab times the identity. -/
def productEquation (i k : Fin n) : PolyY :=
  (∑ j, X (.c (.A i j)) * X (.c (.B j k))) + (if i = k then X .ap * X (.c .Bp) else 0)

/-- The product equations are homogeneous quadrics. -/
theorem productEquation_degree (i k : Fin n) : (productEquation i k).IsHomogeneous 2 :=
  by
    unfold productEquation
    apply IsHomogeneous.add
    · exact IsHomogeneous.sum _ _ 2 (fun _ _ =>
        (isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))
    · split
      · exact (isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)
      · exact isHomogeneous_zero ..

/-- Multiplication by the adjugate gives the product equations on the full cone. -/
theorem productEquation_mem (i k : Fin n) : productEquation i k ∈ I := by
  have he : productEquation i k ∈ Yideal n := by
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    simp only [productEquation, apply_ite (aeval (R := ℂ) z), map_zero, map_add, map_mul, map_sum, aeval_X, hz.2.1, hz.2.2,
      div_mul_eq_mul_div, ← Finset.sum_div]
    have h := congrFun (congrFun (Matrix.adjugate_mul (matBY z)) i) k
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
    change (∑ j, (matBY z).adjugate i j * matBY z j k) / _ + _ = 0
    rw [h]
    have hb := hz.1
    split
    · simp
      field_simp
      ring
    · simp
  have h := StairTC.FreeAux.homogeneousComponent_mem_tangentConeIdeal _ he
    (StairTC.mem_degGe_of_isHomogeneous (productEquation_degree i k))
  rwa [homogeneousComponent_of_mem (productEquation_degree i k), if_pos rfl] at h

/-- Multiplying the row equation by b kills the sum bAB, hence ab² vanishes. -/
theorem ab_sq_mem (hn : 4 ≤ n) : X .ap * X (.c .Bp) ^ 2 ∈ I := by
  let i : Fin n := ⟨0, by omega⟩
  have h := (I).mul_mem_left (X (.c .Bp)) (productEquation_mem i i)
  rw [productEquation, if_pos rfl, mul_add, Finset.mul_sum] at h
  have h' := (Submodule.add_mem_iff_right (I) ((I).sum_mem (fun j _ => by
    rw [← mul_assoc]
    exact Ideal.mul_mem_right _ _ (bA_mem hn i j)))).mp h
  convert h' using 1
  ring

/-- The nonzero class ab has square zero. -/
theorem pivot_product_sq_mem (hn : 4 ≤ n) : (X .ap * X (.c .Bp)) ^ 2 ∈ I := by
  convert (I).mul_mem_left (X .ap) (ab_sq_mem hn) using 1
  ring

open MonSymm
variable {e : Equiv.Perm (YCoord n)}

/-- Monomial symmetries take quadratic monomials in the ideal to quadratic
monomials in the ideal, since their rescaling factors are units. -/
theorem monomial_mem (he : e ∈ monSymm I) {x y : YCoord n} (h : X x * X y ∈ I) :
    X (e x) * X (e y) ∈ I := by
  obtain ⟨c, hc, hm⟩ := he
  have h' := hm (Ideal.mem_map_of_mem _ h)
  simp only [map_mul, monHom_X] at h'
  have h'' := (I).mul_mem_left (C ((c x * c y)⁻¹)) h'
  rw [mul_mul_mul_comm (C (c x)), ← map_mul, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (mul_ne_zero (hc x) (hc y)), map_one, one_mul] at h''
  exact h''

/-- The A and b coordinates form an invariant block. -/
theorem high_map (hn : 4 ≤ n) (he : e ∈ monSymm I) {m : YCoord n} (h : High m) :
    High (e m) := by
  cases m with
  | ap => contradiction
  | c m =>
    cases m with
    | Bp =>
      let i : Fin n := ⟨0, by omega⟩
      exact high_of_mul_mem hn (monomial_mem he (bA_mem hn i i))
    | A i j =>
      have h' := monomial_mem he (bA_mem hn i j)
      rw [mul_comm] at h'
      exact high_of_mul_mem hn h'
    | B => contradiction

/-- A monomial symmetry also preserves the complementary block B and a. -/
theorem high_map_iff (hn : 4 ≤ n) (he : e ∈ monSymm I) (m : YCoord n) :
    High (e m) ↔ High m := by
  refine ⟨fun h => ?_, high_map hn he⟩
  simpa using high_map hn ((monSymm I).inv_mem he) h

/-- A high coordinate other than b is a matrix coordinate. -/
theorem exists_A {m : YCoord n} (h : High m) (hb : m ≠ .c .Bp) :
    ∃ i j, m = .c (.A i j) := by
  cases m with
  | ap => contradiction
  | c m => cases m <;> first | contradiction | exact ⟨_, _, rfl⟩

/-- A low coordinate other than a is a B coordinate. -/
theorem exists_B {m : YCoord n} (h : ¬High m) (ha : m ≠ .ap) :
    ∃ i j, m = .c (.B j i) := by
  cases m with
  | ap => contradiction
  | c m => cases m <;> first | exact (h trivial).elim | exact ⟨_, _, rfl⟩

/-- Evaluating any transformed product equation on the first component,
with all B entries one, gives the zero scalar. -/
theorem product_first_component (hn : 4 ≤ n) (c : YCoord n → ℂ)
    (hm : (I).map (monHom e c) ≤ I) (i k : Fin n) :
    let w := monPt e c (point 0 0 (fun _ _ => 1) 1)
    (∑ j, w (.c (.A i j)) * w (.c (.B j k))) +
      (if i = k then w .ap * w (.c .Bp) else 0) = 0 := by
  have hd : (monHom e c (productEquation i k)).IsHomogeneous (1 * 2) :=
    (productEquation_degree i k).aeval _ (fun m =>
      (isHomogeneous_C _ (c m)).mul (isHomogeneous_X ℂ (e m)))
  have h := first_component hn (fun _ _ => 1)
    (hm (Ideal.mem_map_of_mem _ (productEquation_mem i k))) hd
  simpa [eval_monHom, productEquation, apply_ite, monPt] using h

/-- The pivot b is fixed. If it were the image of Aᵢⱼ, evaluation on
the first component would force every entry in row j of B to map to a. -/
theorem fix_b (hn : 4 ≤ n) (he : e ∈ monSymm I) : e (.c .Bp) = .c .Bp := by
  by_contra hb
  obtain ⟨i, j, hij⟩ := exists_A (high_map hn ((monSymm I).inv_mem he)
    (m := .c .Bp) trivial) (by intro h; apply hb; simpa using (congrArg e h).symm)
  have h : e (.c (.A i j)) = .c .Bp := by rw [← hij]; simp
  obtain ⟨p, q, hpq⟩ := exists_A (high_map hn he (m := .c .Bp) trivial) hb
  obtain ⟨c, hc, hm⟩ := he
  have hall (k : Fin n) : e (.c (.B j k)) = .ap := by
    by_contra hk
    obtain ⟨r, s, hrs⟩ := exists_B (m := e (.c (.B j k)))
      (by rw [high_map_iff hn ⟨c, hc, hm⟩]; exact id) hk
    have heq := product_first_component hn (e := e) c hm i k
    dsimp only at heq
    rw [Finset.sum_eq_single j] at heq
    · simp [monPt, h, hrs, hpq, point, hc] at heq
    · intro l _ hl
      obtain ⟨a, b, hab⟩ := exists_A
        (high_map hn (e := e) ⟨c, hc, hm⟩ (m := .c (.A i l)) trivial)
        (by rw [← h, Ne, e.injective.eq_iff]; simp [hl])
      simp [monPt, hab, point]
    · simp
  have h01 := e.injective ((hall ⟨0, by omega⟩).trans (hall ⟨1, by omega⟩).symm)
  simp at h01

/-- All A coordinates are permuted among themselves. -/
theorem map_A (hn : 4 ≤ n) (he : e ∈ monSymm I) (i j : Fin n) :
    ∃ p q, e (.c (.A i j)) = .c (.A p q) :=
  exists_A (high_map hn he trivial)
    (by rw [← fix_b hn he, Ne, e.injective.eq_iff]; simp)

/-- The pivot a is fixed by the diagonal product equation on the first
component, since b is fixed and every A entry vanishes there. -/
theorem fix_a (hn : 4 ≤ n) (he : e ∈ monSymm I) : e .ap = .ap := by
  by_contra ha
  obtain ⟨p, q, hpq⟩ := exists_B (m := e .ap) (by rw [high_map_iff hn he]; exact id) ha
  have hb := fix_b hn he
  have hA := map_A hn he
  obtain ⟨c, hc, hm⟩ := he
  let i : Fin n := ⟨0, by omega⟩
  have h := product_first_component hn (e := e) c hm i i
  dsimp only at h
  rw [Finset.sum_eq_zero] at h
  · simp [monPt, hb, hpq, point, hc] at h
  · intro j _
    obtain ⟨a, b, hab⟩ := hA i j
    simp [monPt, hab, point]

/-- All B coordinates are permuted among themselves. -/
theorem map_B (hn : 4 ≤ n) (he : e ∈ monSymm I) (i j : Fin n) :
    ∃ p q, e (.c (.B j i)) = .c (.B q p) :=
  exists_B (by rw [high_map_iff hn he]; exact id)
    (by rw [← fix_a hn he, Ne, e.injective.eq_iff]; simp)

/-- Every row has an index at which the permuted A and transposed B
supports of a matching meet. The pivot term cannot cancel otherwise. -/
theorem matching_row (hn : 4 ≤ n) (he : e ∈ monSymm I)
    (s : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃ j, matching s (e (.c (.A i j))) ≠ 0 ∧ matching s (e (.c (.B j i))) ≠ 0 := by
  have ha := fix_a hn he
  have hb := fix_b hn he
  have hA (j : Fin n) := high_map hn he (m := .c (.A i j)) trivial
  have hB (j : Fin n) : ¬ High (e (.c (.B j i))) := by rw [high_map_iff hn he]; exact id
  obtain ⟨c, hc, hm⟩ := he
  have hd : (monHom e c (productEquation i i)).IsHomogeneous (1 * 2) :=
    (productEquation_degree i i).aeval _ (fun m =>
      (isHomogeneous_C _ (c m)).mul (isHomogeneous_X ℂ (e m)))
  have h := mixed_vanish hn (hm (Ideal.mem_map_of_mem _ (productEquation_mem i i))) hd
    (matching_mem s) (by
      intro r
      simp only [productEquation, ite_true, map_add, map_mul, map_sum, monHom_X,
        algHom_C, aeval_X, Polynomial.algebraMap_eq, Algebra.algebraMap_self, RingHom.id_apply, ha, hb, highScale_high (hA _),
        highScale_low (hB _), mul_add, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        ring
      · simp only [highScale]
        ring)
  by_contra! hnone
  simp only [productEquation, ite_true, map_add, map_sum, map_mul, monHom_X, algHom_C,
    aeval_X, Algebra.algebraMap_self, RingHom.id_apply, ha, hb] at h
  rw [Finset.sum_eq_zero] at h
  · have hu := (WeylInv.isUnit_det_permMat s⁻¹).ne_zero
    simp [matching, point, hc, hu] at h
  · intro j _
    by_cases hj : matching s (e (.c (.A i j))) = 0
    · simp [hj]
    · simp [hnone j hj]

end
end UnionCorr.StripCone
