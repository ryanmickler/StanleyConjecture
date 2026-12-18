import StanleyConj.HookExponent
import StanleyConj.MacAtZero
import StanleyConj.MacdonaldExists
import StanleyConj.SmoothHornFinal
import StanleyConj.StanleySumDict

/-!
# Upper and lower hooks determined by the three partitions

At Schur multiplicity one the common Jack and Macdonald diagrams have prescribed
numbers of effective upper and lower hooks for each arm and leg. The counts pool
all three partitions and use the flipped state on the output, as in `StanleyDiagram.value`.

The formula uses three monomial Gram systems. They compute the monic polynomials
of Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), VI (4.7),
with scalar product VI (1.5). Multiplication by the three lower hook products
implements VI (8.1), (8.3). The exponent calculation and uniqueness deduction are ours.

Choose B greater than every arm. Under q = X^(B+1), t = X^B, a lower hook gives
1 − X^k for k = B(a + ℓ + 1) + a. An upper hook increases k by one. At cutoff k
the decrease in the number of exponents at most k therefore counts exactly the
upper hooks of type (a, ℓ). This argument needs the Macdonald identity. It gives
no uniqueness assertion for diagrams satisfying only the Jack identity.
-/

open Polynomial SymFun StanleyDiagram

namespace UnionCorr.StanleySmooth

open StanleySum StanleySum.Aux MacZero

noncomputable section

/-! ## A polynomial from the triple -/

open scoped Classical in
/-- Solve the Gram system on the partitions strictly dominated by ρ and use the
solution as the lower monomial coefficients, with leading coefficient one. -/
def gramP (ρ : YoungDiagram) : SymFun QQt :=
  JackLimit.mQ ρ + ∑ i : JackLimit.below ρ,
    ((lowerGram ρ)⁻¹.mulVec (lowerRhs ρ)) i • JackLimit.mQ i

/-- The Gram formula gives every Macdonald family in the monic normalization.
The Hall specialization at the origin certifies invertibility before specialization. -/
theorem gramP_eq {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P) :
    gramP = P := by
  classical
  funext ρ
  have hu : IsUnit (lowerGram ρ).det := isUnit_iff_ne_zero.mpr fun h =>
    lowerGram_res_det_ne_zero ρ (hasRes_zero_iff (hasRes_det _ (lowerGram_reg ρ)) h)
  unfold gramP
  rw [← lowerGram_mulVec hP ρ, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
    Matrix.one_mulVec]
  exact (congrArg (JackLimit.mQ ρ + ·) (Finset.sum_coe_sort (JackLimit.below ρ)
    (fun i => monCoeff ρ.size i (P ρ) • JackLimit.mQ i))).trans
      (JackLimit.eq_mQ_add_sum (form := macForm macQ macT) hP ρ).symm

/-- One more than the largest arm of any box in the triple, with value one
for the empty triple. -/
def armBase (μ ν lam : YoungDiagram) : ℕ :=
  (Finset.univ.sup fun b : Box μ ν lam => (boxAL b).1) + 1

/-- Exponent of the lower hook of type `p = (a, ℓ)` under q = X^(B+1), t = X^B. -/
def lowerExponent (B : ℕ) (p : ℕ × ℕ) : ℕ :=
  B * (p.1 + p.2 + 1) + p.1

/-- Compute the integral scalar product from the three Gram systems. Take its
polynomial representative in ℚ[q,t] before the power substitution. The formula
is used when a Macdonald diagram exists, so this representative exists and is unique.
No choice of a lift outside the polynomial subring affects the result. -/
def triplePolynomial (μ ν lam : YoungDiagram) : ℚ[X] :=
  let B := armBase μ ν lam
  let G := macC macQ macT μ * macC macQ macT ν * macC macQ macT lam *
    macForm macQ macT (gramP μ * gramP ν) (gramP lam)
  MvPolynomial.aeval ![X ^ (B + 1), X ^ B]
    (Function.invFun (algebraMap (MvPolynomial (Fin 2) ℚ) QQt) G)

variable {μ ν lam : YoungDiagram}

/-- The number of actual hooks of state `s` and arm and leg `p` in the product.
The output states are flipped by `boxState`. -/
def armLegCount (D : StanleyDiagram μ ν lam) (p : ℕ × ℕ) (s : HookState) : ℕ :=
  (Finset.univ.filter fun b => boxAL b = p ∧ boxState D b = s).card

/-- The number of boxes of type `p` across all three partitions. -/
def armLegTotal (μ ν lam : YoungDiagram) (p : ℕ × ℕ) : ℕ :=
  (Finset.univ.filter fun b : Box μ ν lam => boxAL b = p).card

/-- The all-lower count through the exponent of `p`, minus the number of factors
through that exponent in the triple polynomial. Arms outside the chosen base
cannot occur. At multiplicity one this gives the number of upper hooks of type `p`. -/
def upperFromTriple (μ ν lam : YoungDiagram) (p : ℕ × ℕ) : ℕ :=
  let B := armBase μ ν lam
  let k := lowerExponent B p
  if p.1 < B then
    (Finset.univ.filter fun b : Box μ ν lam => lowerExponent B (boxAL b) ≤ k).card -
      (removeBinomials (triplePolynomial μ ν lam) k).2
  else 0

/-- Counts from the three shapes alone. Lower hooks account for the boxes
of each type left over after counting upper hooks. -/
def countFromTriple (μ ν lam : YoungDiagram) (p : ℕ × ℕ) : HookState → ℕ
  | .U => upperFromTriple μ ν lam p
  | .L => armLegTotal μ ν lam p - upperFromTriple μ ν lam p

/-! ## Specialization of the hook product -/

/-- The two Macdonald binomials indexed by arm and leg, over any coefficient ring. -/
private def factor {R : Type*} [CommRing R] (q t : R) (p : ℕ × ℕ) : HookState → R
  | .U => 1 - q ^ (p.1 + 1) * t ^ p.2
  | .L => 1 - q ^ p.1 * t ^ (p.2 + 1)

/-- The value of a diagram is the product over the disjoint union of the three
sets of boxes, using the effective state on each box. -/
private theorem value_eq_prod (D : StanleyDiagram μ ν lam) :
    value (macHook macQ macT) D =
      ∏ b, factor macQ macT (boxAL b) (boxState D b) := by
  have h (s : HookState) (ρ : YoungDiagram) (c : ℕ × ℕ) :
      macHook macQ macT s ρ c = factor macQ macT (ρ.arm c, ρ.leg c) s := by cases s <;> rfl
  simp only [value, Fintype.prod_sum_type, boxState, boxAL, h, mul_assoc]

/-- A ring homomorphism acts on a hook by acting on the two parameters. -/
private theorem map_factor {R S : Type*} [CommRing R] [CommRing S]
    {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) (q t : R)
    (p : ℕ × ℕ) (s : HookState) :
    f (factor q t p s) = factor (f q) (f t) p s := by
  cases s <;> simp [factor]

/-- The exponent for a box increases by exactly one if its hook is upper. -/
private def exponent (D : StanleyDiagram μ ν lam) (b : Box μ ν lam) : ℕ :=
  lowerExponent (armBase μ ν lam) (boxAL b) + if boxState D b = .U then 1 else 0

/-- A diagram realizing the Macdonald product certifies the polynomial lift and
gives the complete factorization after substitution. -/
private theorem triplePolynomial_eq_prod {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (D : StanleyDiagram μ ν lam)
    (hD : macPair macQ macT P μ ν lam = value (macHook macQ macT) D) :
    triplePolynomial μ ν lam = ∏ b, (1 - X ^ exponent D b : ℚ[X]) := by
  let f := algebraMap (MvPolynomial (Fin 2) ℚ) QQt
  let H : MvPolynomial (Fin 2) ℚ :=
    ∏ b, factor (MvPolynomial.X 0) (MvPolynomial.X 1) (boxAL b) (boxState D b)
  have hlift : macPair macQ macT P μ ν lam = f H := by
    rw [hD, value_eq_prod]
    simp only [H, map_prod, map_factor]
    rfl
  unfold triplePolynomial
  have hpoly : Function.invFun f (f H) = H :=
    Function.leftInverse_invFun (IsFractionRing.injective _ _) H
  simp only [gramP_eq hP, ← JackLimit.macPair_eq_mul, hlift]
  rw [hpoly]
  simp only [H, map_prod, map_factor, MvPolynomial.aeval_X]
  refine Finset.prod_congr rfl fun b _ => ?_
  unfold exponent
  cases boxState D b <;>
    simp [factor, lowerExponent, ← pow_mul, ← pow_add] <;> congr 1 <;> ring

/-! ## Recovering the hook counts -/

/-- Every arm in the triple is smaller than the base used for substitution. -/
private theorem arm_lt_base (b : Box μ ν lam) : (boxAL b).1 < armBase μ ν lam :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun b => (boxAL b).1) (Finset.mem_univ b))

/-- The residue modulo B gives the arm and the quotient gives the hook length. -/
private theorem lowerExponent_eq_iff {B : ℕ} {p r : ℕ × ℕ} (hp : p.1 < B) (hr : r.1 < B) :
    lowerExponent B p = lowerExponent B r ↔ p = r := by
  refine ⟨fun h => ?_, fun h => congrArg _ h⟩
  unfold lowerExponent at h
  have ha := congrArg (· % B) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hr] at ha
  have hd := Nat.mul_left_cancel (lt_of_le_of_lt (Nat.zero_le _) hp)
    (show B * (p.1 + p.2 + 1) = B * (r.1 + r.2 + 1) from by omega)
  exact Prod.ext ha (by omega)

/-- Of the boxes whose lower exponents are at most the cutoff, exactly the upper
hooks at the cutoff have actual exponents above it. -/
private theorem cutoff_count (D : StanleyDiagram μ ν lam) (p : ℕ × ℕ)
    (hp : p.1 < armBase μ ν lam) :
    let B := armBase μ ν lam
    let k := lowerExponent B p
    (Finset.univ.filter fun b : Box μ ν lam => lowerExponent B (boxAL b) ≤ k).card =
      (Finset.univ.filter fun b => exponent D b ≤ k).card + armLegCount D p .U := by
  dsimp only [armLegCount]
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [← lowerExponent_eq_iff (arm_lt_base b) hp]
  by_cases hu : boxState D b = .U <;> simp [exponent, hu]
  split_ifs <;> omega

/-- The polynomial recipe gives the upper counts whenever the diagram realizes
the Macdonald coefficient. Existence of such a diagram suffices for the extraction. -/
private theorem upperFromTriple_eq {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (D : StanleyDiagram μ ν lam)
    (hD : macPair macQ macT P μ ν lam = value (macHook macQ macT) D) (p : ℕ × ℕ) :
    upperFromTriple μ ν lam p = armLegCount D p .U := by
  have he (b : Box μ ν lam) (_ : b ∈ Finset.univ) : 0 < exponent D b := by
    unfold exponent lowerExponent armBase
    positivity
  unfold upperFromTriple
  dsimp only
  split
  · rename_i hp
    rw [triplePolynomial_eq_prod hP D hD, removeBinomials_prod _ _ he, cutoff_count D p hp]
    exact Nat.add_sub_cancel_left _ _
  · rename_i hp
    symm
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    rintro b _ ⟨rfl, _⟩
    exact hp (arm_lt_base b)

/-- Every box of type p contributes exactly one of the two effective states. -/
theorem armLegCount_add (D : StanleyDiagram μ ν lam) (p : ℕ × ℕ) :
    armLegCount D p .U + armLegCount D p .L = armLegTotal μ ν lam p := by
  simp only [armLegCount, armLegTotal, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  cases boxState D b <;> simp

/-- Any Macdonald diagram has the counts given by the triple alone. This direction
does not require the multiplicity-one theorem or the smoothness proof. -/
theorem armLegCount_eq_of_macPair_eq_value {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (D : StanleyDiagram μ ν lam)
    (hD : macPair macQ macT P μ ν lam = value (macHook macQ macT) D) :
    armLegCount D = countFromTriple μ ν lam := by
  funext p s
  cases s <;> simp only [countFromTriple, upperFromTriple_eq hP D hD, ← armLegCount_add D,
    Nat.add_sub_cancel_left]

/-! ## Which assignments give the common product? -/

/-- Grouping factors by arm, leg and effective state expresses the entire
Macdonald value in terms of the counts. -/
private theorem value_by_arm_leg (D : StanleyDiagram μ ν lam) :
    value (macHook macQ macT) D =
      ∏ x ∈ (Finset.univ.image (boxAL (μ := μ) (ν := ν) (lam := lam))) ×ˢ
          (Finset.univ : Finset HookState),
        factor macQ macT x.1 x.2 ^ armLegCount D x.1 x.2 := by
  let g (b : Box μ ν lam) := (boxAL b, boxState D b)
  let t := (Finset.univ.image (boxAL (μ := μ) (ν := ν) (lam := lam))) ×ˢ
    (Finset.univ : Finset HookState)
  have hg (b : Box μ ν lam) (hb : b ∈ Finset.univ) : g b ∈ t :=
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hb, Finset.mem_univ _⟩
  rw [value_eq_prod, ← Finset.prod_fiberwise_of_maps_to hg]
  refine Finset.prod_congr rfl ?_
  rintro ⟨p, s⟩ _
  simp only [armLegCount, g, Prod.mk.injEq]
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun b hb => ?_
  obtain ⟨hp, hs⟩ := (Finset.mem_filter.mp hb).2
  rw [hp, hs]

/-- At Schur multiplicity one, a diagram gives the Macdonald coefficient exactly when
the number of each kind of hook equals the count calculated from the three shapes.
The reverse implication uses the existence theorem from smoothness. -/
theorem macPair_eq_value_iff_armLegCount {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (hc : lrCoeff μ ν lam = 1)
    (D : StanleyDiagram μ ν lam) :
    macPair macQ macT P μ ν lam = value (macHook macQ macT) D ↔
      armLegCount D = countFromTriple μ ν lam := by
  refine ⟨armLegCount_eq_of_macPair_eq_value hP D, fun h => ?_⟩
  obtain ⟨E, hE⟩ := macdonald_c1_diagram_value_exists_holds P hP μ ν lam hc
  rw [hE, value_by_arm_leg E, value_by_arm_leg D, h, armLegCount_eq_of_macPair_eq_value hP E hE]

/-- **Canonical arm and leg counts at multiplicity one.** At least one assignment
realizes the counts computed from μ, ν and λ. All assignments with those counts,
and only those assignments, give a weight-zero common Jack and Macdonald diagram.
Permutations among boxes with equal arm and leg may mix the three partitions,
with the output state flipped before comparing the hooks. -/
theorem canonical_arm_leg_counts (hc : lrCoeff μ ν lam = 1) :
    (∃ D : StanleyDiagram μ ν lam, armLegCount D = countFromTriple μ ν lam) ∧
    ∀ D : StanleyDiagram μ ν lam, armLegCount D = countFromTriple μ ν lam ↔
      weight D = 0 ∧
      (∀ P, IsJackP jackAlpha P → jackPair jackAlpha P μ ν lam = value (jackHook jackAlpha) D) ∧
      (∀ Q, IsMacdonaldP macQ macT Q →
        macPair macQ macT Q μ ν lam = value (macHook macQ macT) D) := by
  obtain ⟨Q, hQ⟩ := macdonald1995_vi_eq_4_7_existence
  constructor
  · obtain ⟨D, hD⟩ := macdonald_c1_diagram_value_exists_holds Q hQ μ ν lam hc
    exact ⟨D, armLegCount_eq_of_macPair_eq_value hQ D hD⟩
  intro D
  constructor
  · intro h
    have hD := (macPair_eq_value_iff_armLegCount hQ hc D).mpr h
    exact ⟨weight_eq_zero_of_macPair_eq_value hQ D hD,
      fun _ hP => jackPair_eq_value_of_macPair_eq_value hQ hP D hD,
      fun _ hR => (macPair_eq_value_iff_armLegCount hR hc D).mpr h⟩
  · rintro ⟨_, _, h⟩
    exact armLegCount_eq_of_macPair_eq_value hQ D (h Q hQ)

end

end UnionCorr.StanleySmooth
