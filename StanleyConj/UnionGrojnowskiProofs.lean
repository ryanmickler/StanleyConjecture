import StanleyConj.UnionGrojnowski
import StanleyConj.MonomialBasis
import StanleyConj.MacCongruence
import StanleyConj.JackLimitMain

/-!
# Statement F and Conjecture 1: proofs of the two implications

Proofs of the statements `StatementFIffBasis`, `FImpliesUnionJack` and `UnionJackImpliesF` of
`UnionGrojnowski.lean`, and of their consequence `statementF_iff_unionJack`: given
`TangentSpaceNonzero`, Statement F is equivalent to Conjecture 1 (`UnionJack`).

The proofs use the Jack norm formula `SymFun.jackForm_jackJ_self` (Macdonald VI (10.16), p. 380,
and (10.22), p. 381), which is proved in `JackLimitMain.lean`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), VI
(10.16), (10.22). The statements are in `UnionGrojnowski.lean`, with the sources listed there.
The span statement `mem_span_P` follows the argument of `KnopTopPart.mem_span_P` (`KnopTopPart.lean`,
after F. Knop, arXiv:q-alg/9603028v1, proof of Theorem 2.3) for a general family.

Write `J_λ = jackJ jackAlpha P λ`, `j_λ = jackNorm jackAlpha λ`, `e_λ = eulerJ λ` and
`⟨·, ·⟩ = jackForm jackAlpha`.

* `GrojProofs.eulerJ_eq`: `e_λ = (-1)^{|λ|} j_λ`. Every hook is a nonzero element of `ℚ(α)`, so
  `e_λ`, `j_λ` and `c_λ` are nonzero.
* `GrojProofs.eq_sum_J`: a homogeneous `f` of degree `d` is
  `Σ_{|κ| = d} ⟨f, J_κ⟩ / j_κ · J_κ`. The `P_κ` with `|κ| = d` span the homogeneous part of
  degree `d` (`GrojProofs.mem_span_P`, the argument of `KnopTopPart.mem_span_P` for a general
  family), and both sides are linear in `f` and agree on each `P_κ`, by orthogonality and the norm
  formula.
* `StatementFIffBasis`: Statement F applied to the classes of two fixed points is
  `StatementFBasis`. Conversely `corrProd` and `toSym` are finite sums over the supports, and
  Statement F follows from `StatementFBasis` by bilinearity.
* `FImpliesUnionJack`: pairing `StatementFBasis` with `J_λ` gives
  `⟨J_μ J_ν, J_λ⟩ = [𝔏]|_{(μ,ν,λ)} / e_λ · j_λ = (-1)^{|λ|} [𝔏]|_{(μ,ν,λ)}`.
* `UnionJackImpliesF`: for `|λ| = |μ| + |ν|`, Conjecture 1 gives
  `[𝔏]|_{(μ,ν,λ)} / e_λ = ⟨J_μ J_ν, J_λ⟩ / j_λ`, so `StatementFBasis` is `eq_sum_J` for
  `f = J_μ J_ν`.
-/

open MvPolynomial SymFun

namespace UnionCorr

noncomputable section

namespace GrojProofs

/-! ## Hooks, Euler classes and norms -/

/-- `a + b α ≠ 0` in `ℚ(α)` for natural numbers `a`, `b`, not both `0`. -/
theorem natCast_add_mul_X_ne_zero (a b : ℕ) (h : a ≠ 0 ∨ b ≠ 0) :
    ((a : RatFunc ℚ) + (b : RatFunc ℚ) * RatFunc.X) ≠ 0 := by
  have e : ((a : RatFunc ℚ) + (b : RatFunc ℚ) * RatFunc.X) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ)
        ((a : Polynomial ℚ) + (b : Polynomial ℚ) * Polynomial.X) := by
    simp [RatFunc.algebraMap_X]
  rw [e]
  intro h0
  have h1 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)).1 h0
  have c0 := congrArg (Polynomial.coeff · 0) h1
  have c1 := congrArg (Polynomial.coeff · 1) h1
  simp at c0 c1
  omega

/-- The upper Jack hook `l + (a + 1) α` of every cell is nonzero in `ℚ(α)`. -/
theorem jackUpper_ne_zero (lam : YoungDiagram) (c : ℕ × ℕ) : jackUpper jackAlpha lam c ≠ 0 := by
  have h := natCast_add_mul_X_ne_zero (lam.leg c) (lam.arm c + 1) (Or.inr (Nat.succ_ne_zero _))
  unfold jackUpper
  push_cast at h
  exact h

/-- The lower Jack hook `l + 1 + a α` of every cell is nonzero in `ℚ(α)`. -/
theorem jackLower_ne_zero (lam : YoungDiagram) (c : ℕ × ℕ) : jackLower jackAlpha lam c ≠ 0 := by
  have h := natCast_add_mul_X_ne_zero (lam.leg c + 1) (lam.arm c) (Or.inl (Nat.succ_ne_zero _))
  unfold jackLower
  push_cast at h
  exact h

/-- The Euler class `e_λ = ∏_{b∈λ} hU_b · (-hL_b)` at `ε₁ = α`, `ε₂ = -1` is nonzero. -/
theorem eulerJ_ne_zero (lam : YoungDiagram) : eulerJ lam ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun c _ =>
    mul_ne_zero (jackUpper_ne_zero lam c) (neg_ne_zero.2 (jackLower_ne_zero lam c))

/-- The product of hooks `j_λ = ∏_{b∈λ} hU_b hL_b` (`jackNorm`) is nonzero in `ℚ(α)`. -/
theorem jackNorm_ne_zero (lam : YoungDiagram) : jackNorm jackAlpha lam ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun c _ => mul_ne_zero (jackUpper_ne_zero lam c) (jackLower_ne_zero lam c)

/-- The product of lower hooks `c_λ(α) = ∏_{b∈λ} hL_b` (`jackC`) is nonzero in `ℚ(α)`. -/
theorem jackC_ne_zero (lam : YoungDiagram) : jackC jackAlpha lam ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun c _ => jackLower_ne_zero lam c

/-- The Euler class `e_λ = ∏_{b∈λ} hU_b · (-hL_b)` of `T_{I_λ} H_{|λ|}` at `ε₁ = α`, `ε₂ = -1`
(`eulerJ`) is `(-1)^{|λ|} j_λ`, with `j_λ = ∏_{b∈λ} hU_b hL_b` (`jackNorm`). -/
theorem eulerJ_eq (lam : YoungDiagram) :
    eulerJ lam = (-1) ^ lam.size * jackNorm jackAlpha lam := by
  unfold eulerJ jackNorm
  have h : ∀ c ∈ lam.cells, jackUpper jackAlpha lam c * -jackLower jackAlpha lam c =
      (-1) * (jackUpper jackAlpha lam c * jackLower jackAlpha lam c) := fun c _ => by ring
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib, Finset.prod_const]
  rfl

/-! ## The Jack scalar product -/

variable {F : Type*} [Field F]

theorem jackForm_add_left (α : F) (f g h : SymFun F) :
    jackForm α (f + g) h = jackForm α f h + jackForm α g h := by
  unfold jackForm
  rw [diagForm_comm, diagForm_add_right, diagForm_comm _ h f, diagForm_comm _ h g]

/-- The Jack scalar product is linear in its first argument under scalars:
`⟨c f, g⟩_α = c ⟨f, g⟩_α`. -/
theorem jackForm_smul_left (α : F) (c : F) (f g : SymFun F) :
    jackForm α (c • f) g = c * jackForm α f g := by
  unfold jackForm
  rw [diagForm_comm, diagForm_smul_right, diagForm_comm]

/-- The Jack scalar product is linear in its second argument under scalars:
`⟨f, c g⟩_α = c ⟨f, g⟩_α`. -/
theorem jackForm_smul_right (α : F) (c : F) (f g : SymFun F) :
    jackForm α f (c • g) = c * jackForm α f g :=
  diagForm_smul_right _ f g c

theorem jackForm_zero_left (α : F) (g : SymFun F) : jackForm α 0 g = 0 := by
  simp [jackForm, diagForm]

/-- `⟨Σ_{i∈s} c_i f_i, g⟩_α = Σ_{i∈s} c_i ⟨f_i, g⟩_α` for the Jack scalar product. -/
theorem jackForm_sum_smul_left (α : F) {ι : Type*} (s : Finset ι) (c : ι → F)
    (f : ι → SymFun F) (g : SymFun F) :
    jackForm α (∑ i ∈ s, c i • f i) g = ∑ i ∈ s, c i * jackForm α (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jackForm_zero_left]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, jackForm_add_left, jackForm_smul_left, ih]

/-- `⟨J_λ, J_κ⟩ = 0` for `λ ≠ κ`. -/
theorem jackForm_J_J_of_ne {P : YoungDiagram → SymFun (RatFunc ℚ)} (hP : IsJackP jackAlpha P)
    {lam κ : YoungDiagram} (h : lam ≠ κ) :
    jackForm jackAlpha (jackJ jackAlpha P lam) (jackJ jackAlpha P κ) = 0 := by
  unfold jackJ
  rw [jackForm_smul_left, jackForm_smul_right, IsOrthoTriangular.orthogonal hP lam κ h, mul_zero,
    mul_zero]

/-- `⟨Σ_{κ ∈ T} c_κ J_κ, J_λ⟩ = c_λ j_λ` for `λ ∈ T`. -/
theorem jackForm_sum_J {P : YoungDiagram → SymFun (RatFunc ℚ)} (hP : IsJackP jackAlpha P)
    (T : Finset YoungDiagram) (c : YoungDiagram → RatFunc ℚ) {lam : YoungDiagram} (hlam : lam ∈ T) :
    jackForm jackAlpha (∑ κ ∈ T, c κ • jackJ jackAlpha P κ) (jackJ jackAlpha P lam) =
      c lam * jackNorm jackAlpha lam := by
  rw [jackForm_sum_smul_left, Finset.sum_eq_single lam]
  · rw [jackForm_jackJ_self hP]
  · intro κ _ hκ
    rw [jackForm_J_J_of_ne hP hκ, mul_zero]
  · intro h
    exact absurd hlam h

/-! ## Expansion in the basis `J_κ` -/

/-- The `P_κ` with `|κ| = d` span the homogeneous symmetric functions of degree `d`; the proof of
`KnopTopPart.mem_span_P` for a general family satisfying `IsOrthoTriangular`. -/
theorem mem_span_P {F : Type*} [Field F] [CharZero F] {form : SymFun F → SymFun F → F}
    {P : YoungDiagram → SymFun F} (hP : IsOrthoTriangular form P) {d : ℕ} {f : SymFun F}
    (hf : SymFun.IsHomogeneous f d) : f ∈ Submodule.span F (P '' {ν | ν.size = d}) := by
  rw [eq_sum_monomialSF hf]
  refine Submodule.sum_mem _ fun ν hν => Submodule.smul_mem _ _ ?_
  obtain ⟨h1, h2⟩ := (Set.Finite.mem_toFinset _).1 hν
  have hνd : ν.size = d := size_eq_of_monCoeff_ne_zero hf h1 h2
  subst hνd
  have hmhom : SymFun.IsHomogeneous (monomialSF ν : SymFun F) ν.size :=
    isHomogeneous_monomialSF ν
  have hhom : SymFun.IsHomogeneous (monomialSF ν - P ν : SymFun F) ν.size :=
    (weightedHomogeneousSubmodule F (fun k : ℕ+ => (k : ℕ)) ν.size).sub_mem hmhom
      (IsOrthoTriangular.homogeneous hP ν)
  have hsupp : ∀ μ : YoungDiagram, μ.length ≤ ν.size →
      monCoeff ν.size μ (monomialSF ν - P ν) ≠ 0 →
        μ.DomLE ν ∧ μ ≠ ν ∧ μ.domMeasure < ν.domMeasure := by
    intro μ hμ hne
    rw [monCoeff_sub, monCoeff_monomialSF ν μ hμ] at hne
    by_cases hμν : μ = ν
    · subst hμν
      rw [if_pos rfl, IsOrthoTriangular.monic hP, sub_self] at hne
      exact absurd rfl hne
    · rw [if_neg hμν, zero_sub, neg_ne_zero] at hne
      have hdom := IsOrthoTriangular.triangular hP ν μ hμ hne
      exact ⟨hdom, hμν, YoungDiagram.domMeasure_lt hdom hμν⟩
  have hsub := mem_span_of_monCoeff hP ν ν.domMeasure _ hhom hsupp
  have hmono : Submodule.span F (P '' {μ | μ.DomLE ν ∧ μ ≠ ν}) ≤
      Submodule.span F (P '' {μ | μ.size = ν.size}) :=
    Submodule.span_mono (Set.image_mono fun μ hμ => hμ.1.1)
  have hPν : P ν ∈ Submodule.span F (P '' {μ | μ.size = ν.size}) :=
    Submodule.subset_span ⟨ν, rfl, rfl⟩
  have h3 := Submodule.add_mem _ (hmono hsub) hPν
  rwa [sub_add_cancel] at h3

/-- A homogeneous `f` of degree `d` is `Σ_{|κ| = d} ⟨f, J_κ⟩ / j_κ · J_κ`. -/
theorem eq_sum_J {P : YoungDiagram → SymFun (RatFunc ℚ)} (hP : IsJackP jackAlpha P) {d : ℕ}
    {f : SymFun (RatFunc ℚ)} (hf : SymFun.IsHomogeneous f d) :
    f = ∑ κ ∈ MacCongruence.sizeEq d,
      (jackForm jackAlpha f (jackJ jackAlpha P κ) / jackNorm jackAlpha κ) •
        jackJ jackAlpha P κ := by
  haveI : CharZero (RatFunc ℚ) := algebraRat.charZero _
  have hspan := mem_span_P hP hf
  clear hf
  induction hspan using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨κ', hκ', rfl⟩ := hg
    have hκ'T : κ' ∈ MacCongruence.sizeEq d := MacCongruence.mem_sizeEq.2 hκ'
    rw [Finset.sum_eq_single κ']
    · have hN := jackForm_jackJ_self hP κ'
      have hC := jackC_ne_zero κ'
      have hNN := jackNorm_ne_zero κ'
      unfold jackJ at hN ⊢
      rw [jackForm_smul_left, jackForm_smul_right] at hN
      have hPP : jackForm jackAlpha (P κ') (P κ') ≠ 0 := by
        intro h0
        apply hNN
        rw [← hN, h0, mul_zero, mul_zero]
      rw [jackForm_smul_right, smul_smul, ← hN]
      have e : jackC jackAlpha κ' * jackForm jackAlpha (P κ') (P κ') /
          (jackC jackAlpha κ' * (jackC jackAlpha κ' * jackForm jackAlpha (P κ') (P κ'))) *
            jackC jackAlpha κ' = 1 := by
        field_simp
      rw [e, one_smul]
    · intro κ _ hκ
      unfold jackJ
      rw [jackForm_smul_right, IsOrthoTriangular.orthogonal hP κ' κ (Ne.symm hκ), mul_zero,
        zero_div, zero_smul]
    · intro h
      exact absurd hκ'T h
  | zero => simp [jackForm_zero_left]
  | add g h _ _ hg hh =>
    conv_lhs => rw [hg, hh]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [jackForm_add_left, add_div, add_smul]
  | smul c g _ hg =>
    conv_lhs => rw [hg]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [jackForm_smul_left, smul_smul, mul_div_assoc]

/-! ## Finite sums -/

theorem corrRestr_of_ne {μ ν lam : YoungDiagram} (h : lam.size ≠ μ.size + ν.size) :
    corrRestr μ ν lam = 0 :=
  if_neg h

/-- The sum of `StatementFBasis` over any finite set containing the partitions of size
`|μ| + |ν|`. -/
theorem finsum_corr_eq_sum (P : YoungDiagram → SymFun (RatFunc ℚ)) (μ ν : YoungDiagram)
    (T : Finset YoungDiagram) (hT : ∀ lam : YoungDiagram, lam.size = μ.size + ν.size → lam ∈ T) :
    ∑ᶠ lam, (corrRestr μ ν lam / eulerJ lam) • jackJ jackAlpha P lam =
      ∑ lam ∈ T, (corrRestr μ ν lam / eulerJ lam) • jackJ jackAlpha P lam := by
  apply finsum_eq_sum_of_support_subset
  intro lam hlam
  by_contra h
  apply hlam
  have hne : lam.size ≠ μ.size + ν.size := fun e => h (Finset.mem_coe.2 (hT lam e))
  simp only [corrRestr_of_ne hne, zero_div, zero_smul]

theorem toSym_eq_sum (P : YoungDiagram → SymFun (RatFunc ℚ)) (ϑ : YoungDiagram → RatFunc ℚ)
    (S : Finset YoungDiagram) (hS : ∀ lam, ϑ lam ≠ 0 → lam ∈ S) :
    toSym P ϑ = ∑ lam ∈ S, (ϑ lam / eulerJ lam) • jackJ jackAlpha P lam := by
  unfold toSym
  apply finsum_eq_sum_of_support_subset
  intro lam hlam
  by_contra h
  apply hlam
  have h0 : ϑ lam = 0 := by
    by_contra h'
    exact h (Finset.mem_coe.2 (hS lam h'))
  simp only [h0, zero_div, zero_smul]

/-- If the supports of `ϑ₁`, `ϑ₂` lie in the finite sets `S₁`, `S₂`, then the restriction of
`ϑ₁ ⋆ ϑ₂` to `I_λ` is the finite sum `Σ_{μ∈S₁} Σ_{ν∈S₂} [𝔏]|_{(μ,ν,λ)} ϑ₁(μ) ϑ₂(ν) / (e_μ e_ν)`. -/
theorem corrProd_eq_sum (ϑ₁ ϑ₂ : YoungDiagram → RatFunc ℚ) (S₁ S₂ : Finset YoungDiagram)
    (h1 : ∀ μ, ϑ₁ μ ≠ 0 → μ ∈ S₁) (h2 : ∀ ν, ϑ₂ ν ≠ 0 → ν ∈ S₂) (lam : YoungDiagram) :
    corrProd ϑ₁ ϑ₂ lam =
      ∑ μ ∈ S₁, ∑ ν ∈ S₂, corrRestr μ ν lam * ϑ₁ μ * ϑ₂ ν / (eulerJ μ * eulerJ ν) := by
  unfold corrProd
  rw [finsum_eq_sum_of_support_subset (s := S₁)]
  · refine Finset.sum_congr rfl fun μ _ => ?_
    apply finsum_eq_sum_of_support_subset
    intro ν hν
    by_contra h
    apply hν
    have h0 : ϑ₂ ν = 0 := by
      by_contra h'
      exact h (Finset.mem_coe.2 (h2 ν h'))
    simp only [h0, mul_zero, zero_div]
  · intro μ hμ
    by_contra h
    apply hμ
    have h0 : ϑ₁ μ = 0 := by
      by_contra h'
      exact h (Finset.mem_coe.2 (h1 μ h'))
    simp only [h0, mul_zero, zero_mul, zero_div, finsum_zero]

/-! ## The classes of the fixed points -/

theorem fixedClass_finite (μ : YoungDiagram) : (Function.support (fixedClass μ)).Finite := by
  classical
  unfold fixedClass
  exact (Set.finite_singleton μ).subset Pi.support_single_subset

theorem toSym_fixedClass (P : YoungDiagram → SymFun (RatFunc ℚ)) (μ : YoungDiagram) :
    toSym P (fixedClass μ) = jackJ jackAlpha P μ := by
  classical
  unfold toSym
  rw [finsum_eq_single _ μ]
  · simp only [fixedClass, Pi.single_eq_same]
    rw [div_self (eulerJ_ne_zero μ), one_smul]
  · intro x hx
    simp [fixedClass, Pi.single_eq_of_ne hx]

/-- The product `⋆` of the classes of the fixed points `I_μ` and `I_ν` has the restriction
`[𝔏]|_{(μ,ν,λ)}` (`corrRestr μ ν λ`) at `I_λ`. -/
theorem corrProd_fixedClass (μ ν lam : YoungDiagram) :
    corrProd (fixedClass μ) (fixedClass ν) lam = corrRestr μ ν lam := by
  classical
  unfold corrProd
  rw [finsum_eq_single _ μ]
  · rw [finsum_eq_single _ ν]
    · simp only [fixedClass, Pi.single_eq_same]
      rw [mul_assoc, mul_div_assoc, div_self (mul_ne_zero (eulerJ_ne_zero μ) (eulerJ_ne_zero ν)),
        mul_one]
    · intro x hx
      simp [fixedClass, Pi.single_eq_of_ne hx]
  · intro x hx
    simp [fixedClass, Pi.single_eq_of_ne hx]

/-! ## Statement F and its form on the fixed points -/

theorem statementF_imp_basis (hF : StatementF) : StatementFBasis := by
  intro P hP μ ν
  have h := hF P hP (fixedClass μ) (fixedClass ν) (fixedClass_finite μ) (fixedClass_finite ν)
  rw [toSym_fixedClass, toSym_fixedClass] at h
  rw [← h]
  unfold toSym
  simp only [corrProd_fixedClass]

theorem basis_imp_statementF (hB : StatementFBasis) : StatementF := by
  intro P hP ϑ₁ ϑ₂ hϑ₁ hϑ₂
  have h1 : ∀ μ, ϑ₁ μ ≠ 0 → μ ∈ hϑ₁.toFinset := fun μ h => hϑ₁.mem_toFinset.2 h
  have h2 : ∀ ν, ϑ₂ ν ≠ 0 → ν ∈ hϑ₂.toFinset := fun ν h => hϑ₂.mem_toFinset.2 h
  have hT : ∀ μ ∈ hϑ₁.toFinset, ∀ ν ∈ hϑ₂.toFinset, ∀ lam : YoungDiagram,
      lam.size = μ.size + ν.size →
        lam ∈ MacCongruence.sizeLE
          (hϑ₁.toFinset.sup YoungDiagram.size + hϑ₂.toFinset.sup YoungDiagram.size) := by
    intro μ hμ ν hν lam hlam
    rw [MacCongruence.mem_sizeLE, hlam]
    exact Nat.add_le_add (Finset.le_sup (f := YoungDiagram.size) hμ)
      (Finset.le_sup (f := YoungDiagram.size) hν)
  have hsupp : ∀ lam, corrProd ϑ₁ ϑ₂ lam ≠ 0 → lam ∈ MacCongruence.sizeLE
      (hϑ₁.toFinset.sup YoungDiagram.size + hϑ₂.toFinset.sup YoungDiagram.size) := by
    intro lam hne
    by_contra hlam
    apply hne
    rw [corrProd_eq_sum ϑ₁ ϑ₂ _ _ h1 h2]
    refine Finset.sum_eq_zero fun μ hμ => Finset.sum_eq_zero fun ν hν => ?_
    rw [corrRestr_of_ne (fun h => hlam (hT μ hμ ν hν lam h)), zero_mul, zero_mul, zero_div]
  rw [toSym_eq_sum P _ _ hsupp, toSym_eq_sum P ϑ₁ _ h1, toSym_eq_sum P ϑ₂ _ h2,
    Finset.sum_mul_sum]
  have hR : ∀ μ ∈ hϑ₁.toFinset, ∀ ν ∈ hϑ₂.toFinset,
      (ϑ₁ μ / eulerJ μ) • jackJ jackAlpha P μ * (ϑ₂ ν / eulerJ ν) • jackJ jackAlpha P ν =
        ∑ lam ∈ MacCongruence.sizeLE
            (hϑ₁.toFinset.sup YoungDiagram.size + hϑ₂.toFinset.sup YoungDiagram.size),
          (ϑ₁ μ / eulerJ μ * (ϑ₂ ν / eulerJ ν) * (corrRestr μ ν lam / eulerJ lam)) •
            jackJ jackAlpha P lam := by
    intro μ hμ ν hν
    rw [smul_mul_smul_comm, hB P hP μ ν, finsum_corr_eq_sum P μ ν _ (hT μ hμ ν hν),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [smul_smul]
  have hL : ∀ lam ∈ MacCongruence.sizeLE
      (hϑ₁.toFinset.sup YoungDiagram.size + hϑ₂.toFinset.sup YoungDiagram.size),
      (corrProd ϑ₁ ϑ₂ lam / eulerJ lam) • jackJ jackAlpha P lam =
        ∑ μ ∈ hϑ₁.toFinset, ∑ ν ∈ hϑ₂.toFinset,
          (ϑ₁ μ / eulerJ μ * (ϑ₂ ν / eulerJ ν) * (corrRestr μ ν lam / eulerJ lam)) •
            jackJ jackAlpha P lam := by
    intro lam _
    rw [corrProd_eq_sum ϑ₁ ϑ₂ _ _ h1 h2, Finset.sum_div, Finset.sum_smul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_div, Finset.sum_smul]
    refine Finset.sum_congr rfl fun ν _ => ?_
    congr 1
    ring
  rw [Finset.sum_congr rfl fun μ hμ => Finset.sum_congr rfl fun ν hν => hR μ hμ ν hν,
    Finset.sum_congr rfl hL]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun μ _ => Finset.sum_comm)

end GrojProofs

open GrojProofs

/-- Statement F is equivalent to its form on the classes of the fixed points. -/
theorem statementFIffBasis : StatementFIffBasis :=
  ⟨statementF_imp_basis, basis_imp_statementF⟩

/-- Statement F implies Conjecture 1, given `TangentSpaceNonzero`. -/
theorem fImpliesUnionJack : FImpliesUnionJack := by
  intro hTS hF P hP μ ν lam hsize
  have hB := statementF_imp_basis hF P hP μ ν
  have hpair : jackPair jackAlpha P μ ν lam =
      corrRestr μ ν lam / eulerJ lam * jackNorm jackAlpha lam := by
    unfold jackPair
    rw [hB, finsum_corr_eq_sum P μ ν (MacCongruence.sizeEq (μ.size + ν.size))
      (fun κ h => MacCongruence.mem_sizeEq.2 h),
      jackForm_sum_J hP _ _ (MacCongruence.mem_sizeEq.2 hsize)]
  have hTSl := hTS μ ν lam hsize
  have hN := jackNorm_ne_zero lam
  rw [hpair, eulerJ_eq, corrRestr, if_pos hsize]
  rcases neg_one_pow_eq_or (RatFunc ℚ) lam.size with h | h <;> rw [h] <;> field_simp <;> ring

/-- Conjecture 1 implies Statement F, given `TangentSpaceNonzero`. -/
theorem unionJackImpliesF : UnionJackImpliesF := by
  intro hTS hU
  apply basis_imp_statementF
  intro P hP μ ν
  have hμ : SymFun.IsHomogeneous (jackJ jackAlpha P μ) μ.size :=
    (weightedHomogeneousSubmodule (RatFunc ℚ) (fun k : ℕ+ => (k : ℕ)) μ.size).smul_mem _
      (IsOrthoTriangular.homogeneous hP μ)
  have hν : SymFun.IsHomogeneous (jackJ jackAlpha P ν) ν.size :=
    (weightedHomogeneousSubmodule (RatFunc ℚ) (fun k : ℕ+ => (k : ℕ)) ν.size).smul_mem _
      (IsOrthoTriangular.homogeneous hP ν)
  have hhom : SymFun.IsHomogeneous (jackJ jackAlpha P μ * jackJ jackAlpha P ν)
      (μ.size + ν.size) :=
    IsWeightedHomogeneous.mul hμ hν
  rw [eq_sum_J hP hhom, finsum_corr_eq_sum P μ ν (MacCongruence.sizeEq (μ.size + ν.size))
    (fun κ h => MacCongruence.mem_sizeEq.2 h)]
  refine Finset.sum_congr rfl fun lam hlam => ?_
  have hsize := MacCongruence.mem_sizeEq.1 hlam
  have hU' := hU P hP μ ν lam hsize
  have hTSl := hTS μ ν lam hsize
  have hN := jackNorm_ne_zero lam
  unfold jackPair at hU'
  congr 1
  rw [corrRestr, if_pos hsize, hU', eulerJ_eq]
  rcases neg_one_pow_eq_or (RatFunc ℚ) lam.size with h | h
  · rw [h]
    field_simp
  · rw [h]
    field_simp

/-- Given `TangentSpaceNonzero`, Statement F is equivalent to Conjecture 1. -/
theorem statementF_iff_unionJack (h : TangentSpaceNonzero) : StatementF ↔ UnionJack :=
  ⟨fImpliesUnionJack h, unionJackImpliesF h⟩

end

end UnionCorr
