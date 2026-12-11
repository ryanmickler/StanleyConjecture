import StanleyConj.UnionMacWeyl
import StanleyConj.WGAAssembly
import StanleyConj.WindowDEval

/-!
# The K-theoretic window comparison

The two ambient weight multisets in the window germ theorem are compared after the
chart tangent-space factor is included. Common factors are cancelled in the grading
refined by total degree, before the specialization can send a weight to zero.
-/

open MvPolynomial Geo SymFun

namespace UnionCorr.Window

noncomputable section

/-- Forget the character description of the free factor in the window germ theorem. -/
theorem windowGermTC_of_weights (h : WGA.WindowGermTCw) : WindowGermTC := by
  intro μ ν lam hle hs
  obtain ⟨L, e, hL, _, he⟩ := h μ ν lam hle hs
  exact ⟨L, e, hL, he⟩

/-- The product of the K-theoretic Euler factors of a multiset at Macdonald parameters. -/
def macEuler (M : Multiset (TBasis →₀ ℤ)) : QQt :=
  (M.map fun w => 1 - macQ ^ (w TBasis.e1) * macT⁻¹ ^ (w TBasis.e2)).prod

/-- The denominator after cancellation is nonzero precisely when none of its weights
restricts to the trivial character on the two-dimensional torus. -/
theorem macEuler_ne_zero_iff (M : Multiset (TBasis →₀ ℤ)) :
    macEuler M ≠ 0 ↔ ∀ w ∈ M, w TBasis.e1 ≠ 0 ∨ w TBasis.e2 ≠ 0 := by
  constructor
  · intro h w hw
    by_contra! hz
    apply h
    apply Multiset.prod_eq_zero
    exact Multiset.mem_map.mpr ⟨w, hw, by simp [hz.1, hz.2]⟩
  · intro h
    apply Multiset.prod_ne_zero
    intro hz
    obtain ⟨w, hw, he⟩ := Multiset.mem_map.mp hz
    exact (macQ_zpow_mul_ne_one _ _ (h w hw)) (sub_eq_zero.mp he).symm

/-- The multiset of weights including the total degree of each coordinate. -/
def refinedWeights {σ : Type*} [Fintype σ] (w : σ → TBasis →₀ ℤ) :
    Multiset (TBasis →₀ ℤ) := Finset.univ.val.map (refineW TBasis.deg w)

/-- View a finitely supported coefficient function as an integral Laurent polynomial. -/
def charPoly {G : Type*} (f : (G →₀ ℤ) → ℤ) (hf : (Function.support f).Finite) :
    AddMonoidAlgebra ℤ (G →₀ ℤ) :=
  AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite f hf)

/-- Alternating shifts by a multiset of weights multiply its Euler factors. -/
theorem charPoly_altSumM (M : Multiset (TBasis →₀ ℤ))
    (f : (TBasis →₀ ℤ) → ℤ) (hf : (Function.support f).Finite) :
    charPoly (altSumM M f) (StairTC.altSumM_support_finite M f hf) =
      (M.map fun w => 1 - ex w).prod * charPoly f hf := by
  induction M using Multiset.induction_on with
  | empty => simp [StairTC.altSumM_zero]
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_assoc, ← ih]
    apply AddMonoidAlgebra.coeff_injective
    ext γ
    simp only [ex, sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_single_mul_apply, charPoly, AddMonoidAlgebra.coeff_ofCoeff,
      Finsupp.ofSupportFinite_coe, StairTC.altSumM_cons, dOp]
    rw [sub_eq_add_neg γ, add_comm γ]

/-- Forget total degree and evaluate the two torus characters at `q` and `t⁻¹`. -/
def charEval : Char →ₐ[ℤ] QQt :=
  AddMonoidAlgebra.lift ℤ QQt _ {
    toFun := fun γ => macQ ^ γ.toAdd TBasis.e1 * macT⁻¹ ^ γ.toAdd TBasis.e2
    map_one' := by change _ ^ (0 : TBasis →₀ ℤ) TBasis.e1 * _ ^ (0 : TBasis →₀ ℤ) TBasis.e2 = _; simp
    map_mul' := fun a b => by
      change macQ ^ ((a.toAdd + b.toAdd) TBasis.e1) *
        macT⁻¹ ^ ((a.toAdd + b.toAdd) TBasis.e2) = _
      simp only [Finsupp.add_apply, zpow_add₀ macQ_ne_zero, zpow_add₀ (inv_ne_zero macT_ne_zero)]
      ring }

private theorem charEval_ex (w : TBasis →₀ ℤ) :
    charEval (ex w) = macQ ^ (w TBasis.e1) * macT⁻¹ ^ (w TBasis.e2) := by
  show (AddMonoidAlgebra.lift ℤ QQt _ _) (AddMonoidAlgebra.single w 1) = _
  rw [AddMonoidAlgebra.lift_single]
  rw [Algebra.smul_def, map_one, one_mul]
  rfl

/-- Character-algebra evaluation agrees with the coefficient sum `kEval`. -/
theorem charEval_poly (f : (TBasis →₀ ℤ) → ℤ) (hf : (Function.support f).Finite) :
    charEval (charPoly f hf) = kEval macQ macT⁻¹ f := by
  unfold charEval charPoly kEval
  rw [AddMonoidAlgebra.lift_apply, AddMonoidAlgebra.coeff_ofCoeff]
  let ff := Finsupp.ofSupportFinite f hf
  change ff.sum _ = _
  rw [finsum_eq_sum_of_support_subset (s := ff.support) _ (by
    intro x hx
    apply Finsupp.mem_support_iff.mpr
    change f x ≠ 0
    contrapose! hx
    simp [hx])]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro γ _
  dsimp only
  rw [Algebra.smul_def, show (algebraMap ℤ QQt) (ff γ) = (ff γ : QQt) by
    simpa only [Int.cast_id] using (map_intCast (algebraMap ℤ QQt) (ff γ))]
  change (f γ : QQt) * (macQ ^ (γ TBasis.e1) * macT⁻¹ ^ (γ TBasis.e2)) = _
  rw [mul_assoc]

/-- Character-algebra evaluation sends an Euler product to `macEuler`. -/
theorem charEval_euler (M : Multiset (TBasis →₀ ℤ)) :
    charEval (M.map fun w => 1 - ex w).prod = macEuler M := by
  induction M using Multiset.induction_on with
  | empty => simp [macEuler]
  | cons w M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, ih, map_sub, map_one, charEval_ex]
    simp only [macEuler, Multiset.map_cons, Multiset.prod_cons]

/-- With the window-germ comparison and Claim K, the exact exterior factor is the ratio of
the remaining Euler products. `M` is the common refined weight multiset of the two sides.
The denominator condition concerns only the weights *after* cancellation of `M`.
No hypothesis on the shape of `ν` is needed. -/
theorem normalizedMacPair_eq_window (hW : WindowGermTC) (hK : UnionMacAll)
    {Q : YoungDiagram → SymFun QQt} (hQ : IsMacdonaldP macQ macT Q)
    {μ ν lam : YoungDiagram} (hle : μ ≤ lam) (hs : lam.size = μ.size + ν.size) :
    ∃ L : Fin (2 * μ.size + ν.size) → TBasis →₀ ℤ, (∀ j, L j TBasis.deg = 0) ∧
      ∀ M D E : Multiset (TBasis →₀ ℤ),
        refinedWeights (Sum.elim (wA μ ν lam) L) = M + D →
        (vtWts μ ν lam).map addDeg + refinedWeights (glWt μ lam) = M + E →
        macEuler D ≠ 0 →
        normalizedMacPair Q μ ν lam =
          (macEuler E / macEuler D) * kEval macQ macT⁻¹ (kA μ ν lam) := by
  obtain ⟨L, hL, h⟩ := window_altSum hW μ ν lam hle hs
  have hLA : ∀ j, Sum.elim (wA μ ν lam) L j TBasis.deg = 0 := by
    rintro (j | j)
    · exact wA_deg μ ν lam j
    · exact hL j
  have hfTC := kTC_finite_of_homogeneous μ ν lam (window_core hW μ ν lam hle hs).choose_spec.2.1
  have hTS := tangentSpaceKPoly μ ν lam
  have hsplit : refinedWeights (Sum.elim (wT μ ν lam) (glWt μ lam)) =
      refinedWeights (wT μ ν lam) + refinedWeights (glWt μ lam) := by
    unfold refinedWeights
    rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum, Multiset.map_add,
      Multiset.map_map, Multiset.map_map]
    rfl
  refine ⟨L, hL, fun M D E hD hE hne => ?_⟩
  change altSumM (refinedWeights (Sum.elim (wA μ ν lam) L)) (kTC μ ν lam) =
    altSumM (refinedWeights (Sum.elim (wT μ ν lam) (glWt μ lam))) (kA μ ν lam) at h
  change altSumM ((vtWts μ ν lam).map addDeg) (kTS μ ν lam) =
    altSumM (refinedWeights (wT μ ν lam)) delta0 at hTS
  have hM : ∀ γ ∈ M, γ ≠ 0 := by
    intro γ hγ
    apply multiset_refine_ne_zero _ hLA γ
    change γ ∈ refinedWeights (Sum.elim (wA μ ν lam) L)
    rw [hD]
    exact Multiset.mem_add.mpr (Or.inl hγ)
  let U (M : Multiset (TBasis →₀ ℤ)) : Char := (M.map fun w => 1 - ex w).prod
  have hU (M N : Multiset (TBasis →₀ ℤ)) : U (M + N) = U M * U N := by
    simp [U, Multiset.map_add, Multiset.prod_add]
  have hchar₀ : charPoly (G := TBasis) delta0 StairTC.delta0_support_finite = 1 := by
    apply AddMonoidAlgebra.coeff_injective
    ext γ
    simp only [charPoly, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.ofSupportFinite_coe,
      AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, delta0]
    by_cases hγ : γ = 0
    · subst γ; simp
    · rw [if_neg hγ, if_neg (Ne.symm hγ)]
  have hcongr {f g : (TBasis →₀ ℤ) → ℤ} (hf : (Function.support f).Finite)
      (hg : (Function.support g).Finite) (he : f = g) : charPoly f hf = charPoly g hg := by
    subst g
    rfl
  have hw : U (M + D) * charPoly (kTC μ ν lam) hfTC =
      U (refinedWeights (wT μ ν lam) + refinedWeights (glWt μ lam)) *
        charPoly (kA μ ν lam) (kA_finite μ ν lam) := by
    rw [← hD, ← hsplit]
    unfold U
    rw [← charPoly_altSumM, ← charPoly_altSumM]
    exact hcongr _ _ h
  have ht : U ((vtWts μ ν lam).map addDeg) * charPoly (kTS μ ν lam) (kTS_finite μ ν lam) =
      U (refinedWeights (wT μ ν lam)) := by
    rw [← mul_one (U (refinedWeights (wT μ ν lam))), ← hchar₀]
    unfold U
    rw [← charPoly_altSumM, ← charPoly_altSumM]
    exact hcongr _ _ hTS
  have hR : U (refinedWeights (wT μ ν lam) + refinedWeights (glWt μ lam)) =
      U M * U E * charPoly (kTS μ ν lam) (kTS_finite μ ν lam) := by
    rw [hU, ← ht, mul_right_comm, ← hU, hE, hU]
  rw [hU, hR] at hw
  have hM' : U M ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro h0
    obtain ⟨γ, hγ, he⟩ := Multiset.mem_map.mp h0
    have he' := congrArg (fun a : Char => a.coeff 0) (sub_eq_zero.mp he)
    simp [ex, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      hM γ hγ] at he'
  have hv : U D * charPoly (kTC μ ν lam) hfTC =
      U E * charPoly (kTS μ ν lam) (kTS_finite μ ν lam) *
        charPoly (kA μ ν lam) (kA_finite μ ν lam) := by
    apply mul_left_cancel₀ hM'
    simpa only [mul_assoc] using hw
  have hc := congrArg charEval hv
  simp only [U, map_mul, charEval_poly, charEval_euler] at hc
  rw [normalizedMacPair_eq_corrRestrK hK hQ hs, corrRestrK, if_pos hs]
  have hT := tangentSpaceKNonzero_of_kPoly tangentSpaceKPoly μ ν lam hs
  rw [div_mul_eq_mul_div, div_eq_div_iff hT hne]
  linear_combination hc

/-- For a nonempty block of empty rows, the window factor multiplies the K-polynomial of the
smaller germ with the row-shift character specialized at `θ = k ε₂`. -/
theorem normalizedMacPair_eq_window_removeRows (hW : WindowGermTC) (hK : UnionMacAll)
    {Q : YoungDiagram → SymFun QQt} (hQ : IsMacdonaldP macQ macT Q)
    {μ ν lam : YoungDiagram} {i k : ℕ} (hrow : EmptyRows μ lam i k) (hk : 1 ≤ k)
    (hs : lam.size = μ.size + ν.size) :
    ∃ L : Fin (2 * μ.size + ν.size) → TBasis →₀ ℤ, (∀ j, L j TBasis.deg = 0) ∧
      ∀ M D E : Multiset (TBasis →₀ ℤ),
        refinedWeights (Sum.elim (wA μ ν lam) L) = M + D →
        (vtWts μ ν lam).map addDeg + refinedWeights (glWt μ lam) = M + E →
        macEuler D ≠ 0 →
        normalizedMacPair Q μ ν lam =
          (macEuler E / macEuler D) * kEval macQ macT⁻¹
            (kPush (specTh (wt2 0 k))
              (refineW (some TBasis.deg) (wAg (removeRows μ i k) ν (removeRows lam i k)
                (fun b => lowerI i b.1)))
              (tangentConeIdeal (Aideal (removeRows μ i k) ν (removeRows lam i k)))) := by
  rw [← window_rows_kA _ _ _ i (isZChar_of_rows μ lam i k hrow hk) μ lam k hrow rfl rfl]
  exact normalizedMacPair_eq_window hW hK hQ hrow.le hs

end

end UnionCorr.Window

namespace UnionCorr.Windowing

/-- At the independent Macdonald parameters, a nonzero two-torus weight gives a
nonzero Euler factor under `u = q` and `v = 1/t`. -/
theorem mac_kFactor_ne_zero (w : LinForm) (hw : w ≠ 0) :
    kFactor macQ macT⁻¹ w ≠ 0 := by
  rw [kFactor, sub_ne_zero]
  apply Ne.symm (macQ_zpow_mul_ne_one w.1 w.2 _)
  contrapose! hw
  exact Prod.ext hw.1 hw.2

end UnionCorr.Windowing
