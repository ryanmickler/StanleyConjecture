import StanleyConj.GenKTTGrading
import StanleyConj.GenKTTProduct
import StanleyConj.GenKTTSupport
import StanleyConj.StanleySumDegeneration
import StanleyConj.WindowTools

/-!
# Geometric KTT implies the factorization of King, Tollu and Toumazet

Write `c_T` for the Schur Littlewood–Richardson coefficient of a triple `T = (μ, ν; λ)`, and `TC_T`
for the tangent cone of the union correspondence at the monomial point of `T`. King, Tollu and
Toumazet, *Factorisation of Littlewood–Richardson coefficients*, JCTA 116 (2009), Theorem 1.4,
proved that `c_T = c_A c_B` when an essential Horn inequality of `T` is an equality, for the triple
`A` of the selected rows and the triple `B` of the remaining rows. Geometric KTT says that then
`TC_T = TC_A × TC_B`. This file deduces the numerical statement from the geometric one.

* `SplitCoordinates.lrCoeff_eq_mul`: `c_T = c_A c_B` for any three triples with simultaneous
  coordinates (`SplitCoordinates`). There is no Horn condition.
* `GeometricKTT.lrCoeff_factorization`: the statement `GeometricKTT` implies `c_T = c_A c_B` at
  every essential Horn splitting. If `c_T = 0`, one of the two factors is zero.

**The proof.** The class of `TC_T` for the torus of the plane and the dilations is a polynomial in
`ε₁`, `ε₂` and `σ`. We evaluate it at `ε₁ = 2`, `ε₂ = 0`, `σ = -1`, on the plane
`ε₁ + ε₂ + 2σ = 0`. There the torus preserves the symplectic form, and the class of `TC_T` in the
tangent space has the value

`(-1)^{|λ|} c_T Π_b (2a(b) + 1)`,

where `b` runs over the boxes of the three partitions and `a(b)` is the arm of `b`
(`oddSpec_mdeg_coneIdeal`, from `StanleySum.kappaZeroClass_holds`). The evaluation uses only the
horizontal weights, and these agree in simultaneous coordinates. So the value for `T` is the product
of the values for `A` and `B`. A coordinate of horizontal weight `h` has the value `2h - 1`, and the
product of these numbers over all coordinates is `±Π_b (2a(b) + 1)²` (`abs_prod_horizontal`). Hence
the products of the numbers `2a(b) + 1` agree as well, and `c_T = c_A c_B`.

**Inputs.** The value of the class uses the Jack formula `unionJack`, which rests on Haiman,
arXiv:math/0010246v2, Theorems 1 and 2. The proof uses neither hives nor the Lean proof of the
theorem of King, Tollu and Toumazet in `GenKTT.lean`. The argument is ours.

**Relation to the proof of Geometric KTT.** `geometricKTT_holds` proves `GeometricKTT`, and its
proof uses the theorem of King, Tollu and Toumazet. So this file shows that the geometric statement
is at least as strong as the numerical one. It does not give an independent proof of the numerical
theorem.
-/

open MvPolynomial Geo SymFun

noncomputable section

namespace UnionCorr.KTT

section Multidegree

variable {σ τ G G' : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/-- Let `w` and `ρ ∘ w` be positive gradings and `I` an ideal homogeneous for `w`. The
multidegree of `I` for `ρ ∘ w` is the image under `ρ` of its multidegree for `w`. -/
theorem mdeg_regrade (w : σ → G →₀ ℤ) (ρ : (G →₀ ℤ) →+ (G' →₀ ℤ)) (hw : IsPositiveGrading w)
    (hρw : IsPositiveGrading fun m => ρ (w m)) (I : Ideal (MvPolynomial σ ℂ))
    (hI : IsHomogeneousIdeal w I) :
    mdeg (fun m => ρ (w m)) I = linMap ρ (mdeg w I) := by
  classical
  by_cases hne : I = ⊤
  · subst hne
    rw [mdeg_eq_mdegF, mdeg_eq_mdegF, Window.kPoly_top, Window.kPoly_top,
      StairTC.mdegF_eq_zero _ fun k => by simp [mom],
      StairTC.mdegF_eq_zero _ fun k => by simp [mom], map_zero]
  · obtain ⟨c, hc⟩ : ∃ c : ℕ, krullDim I + (c : WithBot ℕ∞) =
        (Fintype.card σ : WithBot ℕ∞) := by
      refine ⟨Fintype.card σ - MultidegreeProofs.krullDimNat I hne, ?_⟩
      rw [MultidegreeProofs.krullDim_eq_krullDimNat I hne]
      exact_mod_cast Nat.add_sub_cancel' (MultidegreeProofs.krullDimNat_le_card I hne)
    rw [StairTC.mdeg_eq_of_codim _ hρw I (StairTC.isHomogeneousIdeal_comp w ρ I hI) hne c hc,
      StairTC.mdeg_eq_of_codim w hw I hI hne c hc, StairTC.kPoly_comp w ρ hw hρw I hI, map_smul,
      ← mom_push ρ _ (kPoly_support_finite w hw I hI) c]
    rfl

/-- The multidegree of a product of two schemes is the product of their multidegrees. -/
theorem mdeg_prodIdeal [DecidableEq G] (w : σ → G →₀ ℤ) (v : τ → G →₀ ℤ)
    (I : Ideal (MvPolynomial σ ℂ)) (J : Ideal (MvPolynomial τ ℂ))
    (hp : IsPositiveGrading (Sum.elim w v)) (hI : IsHomogeneousIdeal w I)
    (hJ : IsHomogeneousIdeal v J) :
    mdeg (Sum.elim w v) (prodIdeal I J) = mdeg w I * mdeg v J := by
  have hw : IsPositiveGrading w := by
    obtain ⟨χ, hχ⟩ := hp
    exact ⟨χ, fun i => hχ (.inl i)⟩
  have hv : IsPositiveGrading v := by
    obtain ⟨χ, hχ⟩ := hp
    exact ⟨χ, fun i => hχ (.inr i)⟩
  rw [ProductAux.mdeg_eq_mdegOf, ProductAux.mdeg_eq_mdegOf, ProductAux.mdeg_eq_mdegOf]
  exact ProductAux.mdegOf_conv _ _ _ (ProductAux.kMoment_conv _ w v _ I J
    (kPoly_prodIdeal w v I J hp hI hJ) (kPoly_support_finite w hw I hI)
    (kPoly_support_finite v hv J hJ))

end Multidegree

/-- The specialization `ε₁ ↦ 2`, `ε₂ ↦ 0`, `σ ↦ -1`. The linear form of a weight with horizontal
weight `h` and degree one is sent to `2h - 1`. -/
def oddSpec : MvPolynomial TBasis ℚ →ₐ[ℚ] ℚ :=
  aeval fun b => match b with
    | .e1 => 2
    | .e2 => 0
    | .deg => -1

/-- `oddSpec` sends the linear form of `γ` to `2 γ₁ - γ_deg`. -/
theorem oddSpec_lin (γ : PlaneDegree) : oddSpec (lin γ) = 2 * (γ .e1 : ℚ) - γ .deg := by
  induction γ using Finsupp.induction_linear with
  | zero => simp [Moments.lin_zero]
  | add f g hf hg =>
    rw [JackPoly.lin_add, map_add, hf, hg, Finsupp.add_apply, Finsupp.add_apply]
    push_cast
    ring
  | single b k =>
    have : lin (Finsupp.single b k) = C (k : ℚ) * X b := by
      simp [lin, Finsupp.sum_single_index]
    rw [this]
    rcases b <;> simp [oddSpec, mul_comm]

/-- `oddSpec` is the restriction to the plane `ε₁ + ε₂ + 2σ = 0` followed by `ε₁ ↦ 2`,
`ε₂ ↦ 0`. -/
theorem oddSpec_eq (p : MvPolynomial TBasis ℚ) :
    oddSpec p = aeval (![2, 0] : Fin 2 → ℚ) (StanleySum.kappaSpec p) := by
  have h : oddSpec = (aeval (![2, 0] : Fin 2 → ℚ)).comp StanleySum.kappaSpec := by
    apply MvPolynomial.algHom_ext
    rintro (_ | _ | _) <;> simp [oddSpec, StanleySum.kappaSpec]
  rw [h]
  rfl

/-- For a weight of degree one, the value `2h - 1` is an odd integer and hence nonzero. -/
theorem oddSpec_lin_ne_zero {γ : PlaneDegree} (h : γ .deg = 1) : oddSpec (lin γ) ≠ 0 := by
  rw [oddSpec_lin, h]
  intro h0
  have h1 : 2 * γ .e1 - 1 = 0 := by exact_mod_cast h0
  omega

/-- The product of the odd numbers `2a + 1` over the arms `a` of the boxes of the three
partitions. -/
def oddArms (T : Triple) : ℚ :=
  ∏ b : StanleySum.Box T.1 T.2.1 T.2.2, ((2 * (StanleySum.boxAL b).1 + 1 : ℕ) : ℚ)

/-- The product of the numbers `2a + 1` is positive. -/
theorem oddArms_pos (T : Triple) : 0 < oddArms T :=
  Finset.prod_pos fun b _ => by positivity

variable {T A B : Triple}

/-- The class of `V_T` in the chart has a nonzero value under `oddSpec`. -/
theorem oddSpec_classTS_ne_zero (U : Ambient T) :
    oddSpec (classTS T.1 T.2.1 T.2.2) ≠ 0 := by
  classical
  rw [U.classTS_eq, map_multiset_prod, Multiset.map_map]
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨v, hv, h0⟩ := Multiset.mem_map.mp h
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le tsub_le_self hv)
  exact oddSpec_lin_ne_zero (refineW_deg _ (wT_deg T.1 T.2.1 T.2.2) i) h0

/-- **The value of the multidegree of the tangent cone at `ε₁ = 2`, `ε₂ = 0`, `σ = -1`.** For
`T = (μ, ν; λ)` with `|λ| = |μ| + |ν|` it is `(-1)^{|λ|} c^λ_{μν} Π_b (2a(b) + 1)`, in every
system of coordinates of the tangent space. -/
theorem oddSpec_mdeg_coneIdeal (U : Ambient T) (hs : T.2.2.size = T.1.size + T.2.1.size) :
    oddSpec (mdeg U.weight U.coneIdeal) =
      (-1) ^ T.2.2.size * lrCoeff T.1 T.2.1 T.2.2 * oddArms T := by
  obtain ⟨P, hP, -⟩ := macdonald1995_vi_sec_10_jack_exists_unique
  have h := StanleySum.kappaZeroClass_holds P hP T.1 T.2.1 T.2.2 hs
  have h1 := congrArg (aeval (![2, 0] : Fin 2 → ℚ)) h
  rw [map_mul, ← oddSpec_eq, ← oddSpec_eq, U.classTC_eq, map_mul] at h1
  rw [mul_left_cancel₀ (oddSpec_classTS_ne_zero U) h1, map_mul, map_mul, map_pow, map_neg,
    map_one, aeval_C, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun b _ => ?_
  simp [StanleySum.ellB]
  ring

/-- The product of the numbers `2h - 1` over the horizontal weights `h` of the tangent space
`V_T` is, up to sign, the square of `Π_b (2a(b) + 1)`. -/
theorem abs_prod_horizontal (U : Ambient T) :
    |∏ i, oddSpec (lin (U.weight i))| = oddArms T ^ 2 := by
  classical
  -- The product times the value of `[V_T]` does not depend on the coordinates.
  have key : ∀ W : Ambient T, oddSpec (classTS T.1 T.2.1 T.2.2) *
      ∏ i, oddSpec (lin (W.weight i)) =
        ((Finset.univ.val.map (wT' T.1 T.2.1 T.2.2)).map fun v => oddSpec (lin v)).prod := by
    intro W
    have h : W.normalWeights + Finset.univ.val.map W.weight =
        Finset.univ.val.map (wT' T.1 T.2.1 T.2.2) := tsub_add_cancel_of_le W.weights_le
    rw [← h, Multiset.map_add, Multiset.prod_add, W.classTS_eq, map_multiset_prod,
      Multiset.map_map, Multiset.map_map]
    rfl
  obtain ⟨Φ, Ψ, R, hp, -, -⟩ := Lagrangian.exists_darboux_presentation T.1 T.2.1 T.2.2
  have h1 := mul_left_cancel₀ (oddSpec_classTS_ne_zero U)
    ((key U).trans (key (.ofDarboux hp)).symm)
  rw [h1]
  change |∏ i : StanleySum.Box T.1 T.2.1 T.2.2 ⊕ StanleySum.Box T.1 T.2.1 T.2.2,
    oddSpec (lin (Lagrangian.darbouxWeight T.1 T.2.1 T.2.2 i))| = _
  rw [Fintype.prod_sum_type, abs_mul, Finset.abs_prod, Finset.abs_prod, sq, oddArms]
  congr 1 <;> refine Finset.prod_congr rfl fun b _ => ?_
  · rw [oddSpec_lin]
    have : (2 * ((Lagrangian.darbouxWeight T.1 T.2.1 T.2.2 (Sum.inl b) .e1 : ℤ) : ℚ) -
        (Lagrangian.darbouxWeight T.1 T.2.1 T.2.2 (Sum.inl b) .deg : ℤ)) =
        ((2 * (StanleySum.boxAL b).1 + 1 : ℕ) : ℚ) := by
      simp [Lagrangian.darbouxWeight, addDeg, StanleySum.boxU, wt2]
      ring
    rw [this, Nat.abs_cast]
  · rw [oddSpec_lin]
    have : (2 * ((Lagrangian.darbouxWeight T.1 T.2.1 T.2.2 (Sum.inr b) .e1 : ℤ) : ℚ) -
        (Lagrangian.darbouxWeight T.1 T.2.1 T.2.2 (Sum.inr b) .deg : ℤ)) =
        -((2 * (StanleySum.boxAL b).1 + 1 : ℕ) : ℚ) := by
      simp [Lagrangian.darbouxWeight, addDeg, StanleySum.boxL, wt2]
      ring
    rw [this, abs_neg, Nat.abs_cast]

/-- A Schur Littlewood–Richardson coefficient is nonnegative, since it counts tableaux. -/
theorem lrCoeff_nonneg (μ ν lam : YoungDiagram) : 0 ≤ lrCoeff μ ν lam := by
  rw [SchurFacts.lrCoeff_eq_card_tableaux]
  exact Nat.cast_nonneg _

/-- The map of weights that forgets the vertical weight. -/
def forgetVertical : PlaneDegree →+ PlaneDegree :=
  Finsupp.eraseAddHom .e2

/-- `oddSpec` does not depend on the vertical weights. -/
theorem oddSpec_linMap_forgetVertical (p : MvPolynomial TBasis ℚ) :
    oddSpec (linMap forgetVertical p) = oddSpec p := by
  have h : oddSpec.comp (linMap forgetVertical) = oddSpec := by
    apply MvPolynomial.algHom_ext
    intro b
    rw [AlgHom.comp_apply, linMap, aeval_X, oddSpec_lin]
    rcases b <;> simp [forgetVertical, oddSpec]
  exact AlgHom.congr_fun h p

namespace SplitCoordinates

/-- The parent and the two children have equal weights after the vertical weight is forgotten. -/
theorem forgetVertical_weight (S : SplitCoordinates T A B) (i : S.left.Coord ⊕ S.right.Coord) :
    forgetVertical (S.parent.weight (S.join i)) =
      Sum.elim (fun k => forgetVertical (S.left.weight k))
        (fun k => forgetVertical (S.right.weight k)) i := by
  have h : forgetVertical (S.parent.weight (S.join i)) =
      forgetVertical (Sum.elim S.left.weight S.right.weight i) := by
    ext b
    cases b with
    | e1 => simpa [forgetVertical] using S.horizontal i
    | e2 => simp [forgetVertical]
    | deg => cases i <;> simp [forgetVertical, TangentCoordinates.degree]
  rw [h]
  cases i <;> rfl

/-- **The Littlewood–Richardson coefficient is multiplicative on simultaneous coordinates.** Let
`T`, `A` and `B` be triples in which the size of the output is the sum of the sizes of the
inputs. If they have simultaneous coordinates (`SplitCoordinates`), so that the tangent cone of
`T` is the product of the tangent cones of `A` and `B` and the horizontal weights agree, then
`c_T = c_A c_B`. -/
theorem lrCoeff_eq_mul (S : SplitCoordinates T A B)
    (hT : T.2.2.size = T.1.size + T.2.1.size) (hA : A.2.2.size = A.1.size + A.2.1.size)
    (hB : B.2.2.size = B.1.size + B.2.1.size) :
    lrCoeff T.1 T.2.1 T.2.2 = lrCoeff A.1 A.2.1 A.2.2 * lrCoeff B.1 B.2.1 B.2.2 := by
  classical
  have hdeg : ∀ γ : PlaneDegree, forgetVertical γ .deg = γ .deg := fun γ => by
    simp [forgetVertical]
  -- The multidegrees for the horizontal weights and the degree of dilation.
  have hreg : ∀ {U : Triple} (W : Ambient U),
      oddSpec (mdeg (fun k => forgetVertical (W.weight k)) W.coneIdeal) =
        oddSpec (mdeg W.weight W.coneIdeal) := fun W => by
    rw [mdeg_regrade W.weight forgetVertical (isPositive_of_deg _ W.degree)
      (isPositive_of_deg _ fun k => (hdeg _).trans (W.degree k)) _ W.homogeneous,
      oddSpec_linMap_forgetVertical]
  have hprod : mdeg (fun k => forgetVertical (S.parent.weight k)) S.parent.coneIdeal =
      mdeg (fun k => forgetVertical (S.left.weight k)) S.left.coneIdeal *
        mdeg (fun k => forgetVertical (S.right.weight k)) S.right.coneIdeal := by
    rw [mdeg_eq_mdegF, ← Window.kPoly_comap_renameEquiv S.join, S.equations,
      funext S.forgetVertical_weight, ← mdeg_eq_mdegF]
    refine mdeg_prodIdeal _ _ _ _ (isPositive_of_deg _ ?_)
      (StairTC.isHomogeneousIdeal_comp _ _ _ S.left.homogeneous)
      (StairTC.isHomogeneousIdeal_comp _ _ _ S.right.homogeneous)
    rintro (k | k)
    · exact (hdeg _).trans (S.left.degree k)
    · exact (hdeg _).trans (S.right.degree k)
  have h1 := congrArg oddSpec hprod
  rw [map_mul, hreg, hreg, hreg, oddSpec_mdeg_coneIdeal _ hT, oddSpec_mdeg_coneIdeal _ hA,
    oddSpec_mdeg_coneIdeal _ hB] at h1
  -- The products of the numbers `2a + 1` agree.
  have h2 : oddArms T = oddArms A * oddArms B := by
    have h : oddArms T ^ 2 = (oddArms A * oddArms B) ^ 2 := by
      rw [mul_pow, ← abs_prod_horizontal S.parent, ← abs_prod_horizontal S.left,
        ← abs_prod_horizontal S.right, ← abs_mul, ← Equiv.prod_comp S.join,
        Fintype.prod_sum_type]
      congr 2 <;> refine Finset.prod_congr rfl fun k _ => ?_
      · rw [oddSpec_lin, oddSpec_lin, S.horizontal, S.parent.degree, S.left.degree]
        rfl
      · rw [oddSpec_lin, oddSpec_lin, S.horizontal, S.parent.degree, S.right.degree]
        rfl
    exact (pow_left_inj₀ (oddArms_pos T).le
      (mul_pos (oddArms_pos A) (oddArms_pos B)).le two_ne_zero).mp h
  have h3 := congrArg abs h1
  have hpow : ∀ n : ℕ, |(-1 : ℚ) ^ n| = 1 := fun n => by simp
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, hpow, hpow, hpow, one_mul,
    one_mul, one_mul, abs_of_nonneg (lrCoeff_nonneg _ _ _),
    abs_of_nonneg (lrCoeff_nonneg _ _ _), abs_of_nonneg (lrCoeff_nonneg _ _ _),
    abs_of_pos (oddArms_pos T), abs_of_pos (oddArms_pos A), abs_of_pos (oddArms_pos B), h2] at h3
  have hne : oddArms A * oddArms B ≠ 0 :=
    (mul_pos (oddArms_pos A) (oddArms_pos B)).ne'
  apply mul_right_cancel₀ hne
  rw [h3]
  ring

end SplitCoordinates

/-- **Geometric KTT implies the factorization of King, Tollu and Toumazet.** Assume the statement
`GeometricKTT`. Let `|λ| = |μ| + |ν|`, and let `(I, J, K)` be an essential Horn splitting of
`(μ, ν; λ)`. Then `c^λ_{μν}` is the product of the coefficients of the triple of the selected rows
and of the triple of the remaining rows. Positivity of `c^λ_{μν}` is not assumed.

If the monomial point of the triple is on the union correspondence, this is
`SplitCoordinates.lrCoeff_eq_mul`. Otherwise `c^λ_{μν} = 0`, and one of the factors is zero by the
row-union inequality of Gutschwager, arXiv:0904.4778v3, Lemma 3.1. -/
theorem GeometricKTT.lrCoeff_factorization (h : GeometricKTT) (μ ν lam : YoungDiagram)
    (I J K : Finset ℕ) (hs : lam.size = μ.size + ν.size) (hspl : IsSplitting μ ν lam I J K)
    (hH : IsEssentialHorn I J K) :
    lrCoeff μ ν lam = lrCoeff (subRows μ I) (subRows ν J) (subRows lam K) *
      lrCoeff (subRowsCompl μ I) (subRowsCompl ν J) (subRowsCompl lam K) := by
  by_cases hon : OnUnion μ ν lam
  · obtain ⟨S⟩ := h μ ν lam I J K hs hspl hH hon
    exact S.lrCoeff_eq_mul hs hspl (complement_size hs hspl)
  · have h0 : lrCoeff μ ν lam = 0 := by
      by_contra hc
      exact hon (StanleySmooth.onUnion_of_lrCoeff hs hc)
    rw [h0]
    symm
    by_contra hc
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hc
    have hle := StanleySmooth.Horn.gutschwager2011_lem_3_1_row_union h₁ h₂
      (fun j => (colLen_subRows_add μ I j).symm) (fun j => (colLen_subRows_add ν J j).symm)
      (fun j => (colLen_subRows_add lam K j).symm)
    exact h₁ (le_antisymm (hle.trans h0.le) (lrCoeff_nonneg _ _ _))

end UnionCorr.KTT
