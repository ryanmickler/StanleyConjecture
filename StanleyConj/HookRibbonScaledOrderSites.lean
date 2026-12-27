import StanleyConj.HookRibbonScaledOrderIdeal

/-!
# Which factors vanish when the ratios stay independent?

The oriented characters in (11) of `notes/hook_family/scaled_dilation.md`
at `93513a9` fall into two classes. The linear equations have no ratio
variable. Every matrix site involves a span or gap, because a weight
between two distinct nodes contains at least one consecutive ratio.
-/

noncomputable section
namespace SymFun.HookRibbon.Scaled.Order

open Characters Circular Finset

variable {p : ℕ}

/-- All linear normals are physical in the scaled presentation. -/
theorem normal_physical (p : ℕ) (w : Weight) :
    Physical (normal (equivariant p) w) := by
  intro v
  simp [normal, equivariant, linear]

/-- An oriented matrix site contains a span or a gap in its universal
exponent, whichever of the two matrices it belongs to. -/
theorem site_ratio (e : Site p) :
    ∃ v : HookVar p, v ≠ .q ∧ v ≠ .t ∧ 0 < siteExp e v := by
  rcases e with x | x
  · by_cases h : x.col
    · have ht : x.tgt.val - 1 < p := by omega
      refine ⟨.gap ⟨_,ht⟩,by simp,by simp,?_⟩
      simp [siteExp,h,betaYXExp,gapAt,ht]
    · refine ⟨.span x.src,by simp,by simp,?_⟩
      simp [siteExp,h,upExp,spanAt]
  · have ht : p - 1 - x.tgt.val < p := by omega
    have hj : p - 1 - x.src.val - 1 < p := by omega
    by_cases h : x.col
    · refine ⟨.gap ⟨_,hj⟩,by simp,by simp,?_⟩
      simp [siteExp,h,downExp,gapAt,hj]
    · refine ⟨.span ⟨_,ht⟩,by simp,by simp,?_⟩
      simp [siteExp,h,xBetaYExp,spanAt,ht]

/-- Independent span and gap characters retain the ratio in a matrix
weight after substitution of any two physical profiles. -/
theorem matrix_ratio (x y : Profile p) (e : Site p) :
    ∃ v, 0 < (chamber (equivariant p) x y).siteWeight e (.ratio v) := by
  obtain ⟨v,hq,ht,hv⟩ := site_ratio e
  refine ⟨v,?_⟩
  rw [Chamber.siteWeight, Finsupp.finsetSum_apply]
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun w =>
    (siteExp e w • (chamber (equivariant p) x y).exponent w) (.ratio v))
    (fun _ _ => Nat.zero_le _) (mem_univ v))
  simpa [Finsupp.smul_apply, chamber_degree, degree, geometry, hq, ht, equivariant] using hv

open MvPolynomial

variable {E I M : Type} [Fintype E] [Fintype I]

/-- Product of the linear Euler factors oriented as character minus one. -/
def linearPart (w : E → Dir p →₀ ℕ) : MvPolynomial (Dir p) ℚ :=
  ∏ i, (monomial (w i) 1 - 1)

/-- The matrix interval sum after removal of the common monomial.
The remaining prefactors have nonnegative exponents. -/
def matrixPart (r : I → Dir p →₀ ℕ) (m : M → Dir p →₀ ℕ) (B : I → Finset M) :
    MvPolynomial (Dir p) ℚ :=
  ∑ i, monomial (r i) 1 * ∏ e ∈ B i, (monomial (m e) 1 - 1)

/-- The product of linear equations has one factor of the physical
ideal per equation. -/
theorem linear_mem {w : E → Dir p →₀ ℕ} (hw : ∀ i, Physical (w i)) :
    linearPart w ∈ physicalIdeal p ^ Fintype.card E := by
  rw [linearPart, ← card_univ]
  exact prod_mem _ _ _ (fun i _ => factor_mem (hw i))

/-- On the diagonal line the quotient by the predicted power has
positive constant term. This includes an empty product of normals. -/
theorem linear_leading {w : E → Dir p →₀ ℕ} (hw : ∀ i, Physical (w i))
    (hne : ∀ i, w i ≠ 0) (z : HookVar p → ℚ) :
    ∃ g : Polynomial ℚ, line z (linearPart w) = Polynomial.X ^ Fintype.card E * g ∧
      0 < atZero g := by
  choose g hg hpos using fun i => simple_factor (hw i) (hne i) z
  refine ⟨∏ i, g i, ?_, ?_⟩
  · rw [linearPart, map_prod]
    simp only [hg, prod_mul_distrib, prod_const, card_univ]
  · rw [map_prod]
    exact prod_pos fun i _ => hpos i

/-- Every interval has a positive contribution when the plane and
dilation variables are one and the independent ratios are above one. -/
theorem matrix_positive [Nonempty I] (r : I → Dir p →₀ ℕ) {m : M → Dir p →₀ ℕ}
    (hm : ∀ e, ∃ v, 0 < m e (.ratio v)) (B : I → Finset M)
    {z : HookVar p → ℚ} (hz : ∀ v, 1 < z v) :
    0 < atZero (line z (matrixPart r m B)) := by
  rw [matrixPart, map_sum, map_sum]
  apply sum_pos _ univ_nonempty
  intro i _
  rw [map_mul, map_mul, map_prod, map_prod]
  refine mul_pos (constant_pos _ hz) (prod_pos fun e _ => ?_)
  rw [map_sub, map_one (line z), map_sub, map_one atZero]
  exact sub_pos.mpr (constant_gt_one (hm e) hz)

/-- The exact order comes from the common linear equations. Positivity
of the matrix sum at ratios greater than one rules out cancellation. -/
theorem product_order [Nonempty I] {w : E → Dir p →₀ ℕ} (hw : ∀ i, Physical (w i))
    (hne : ∀ i, w i ≠ 0) (r : I → Dir p →₀ ℕ) {m : M → Dir p →₀ ℕ}
    (hm : ∀ e, ∃ v, 0 < m e (.ratio v)) (B : I → Finset M) :
    ExactOrder (Fintype.card E)
      (algebraMap _ (Rat (Dir p)) (linearPart w * matrixPart r m B)) := by
  refine ⟨_,rfl,Ideal.mul_mem_right _ _ (linear_mem hw),?_⟩
  let z : HookVar p → ℚ := fun _ => 2
  obtain ⟨g,he,hg⟩ := linear_leading hw hne z
  apply not_mem_succ (z := z) (g := g * line z (matrixPart r m B))
  · rw [map_mul, he, mul_assoc]
  · change 0 < atZero _
    rw [map_mul]
    exact mul_pos hg (matrix_positive r hm B (by intro; norm_num [z]))

/-- Reversing the signs in every Euler factor does not change a product
of even length. -/
theorem orient_even {R : Type} [CommRing R] (f : M → R) (S : Finset M)
    (h : Even S.card) : ∏ i ∈ S, (1 - f i) = ∏ i ∈ S, (f i - 1) := by
  calc
    _ = ∏ i ∈ S, (-1 : R) * (f i - 1) := by
      refine prod_congr rfl fun i _ => ?_
      ring
    _ = _ := by rw [prod_mul_distrib, prod_const, h.neg_one_pow, one_mul]

end SymFun.HookRibbon.Scaled.Order
