import StanleyConj.StanleySmoothDefs
import StanleyConj.GenLinearCone
import StanleyConj.StanleySumCor

/-!
# Stanley's Conjecture 8.5 from smoothness: the Jack statements

Source: `stanley/hidden_structure_2/positivity_s85_from_smoothness_for_lean.md` (report of
9 December 2026), §2, and `positivity_notes.md` 59.2.

**No form of Claim K is used.** The inputs are the hypotheses `StanleyDegeneration` (Theorem 1.2
(i)–(ii) of `stanley_sums_note.tex`) and `JackAtOne`, the theorems `Aux.jackPair_eq_sum` and
`signedSum_eq_lrCoeff` of `StanleySumCor.lean`, and `GenLinearCone.lean`: at a smooth point the
tangent cone is a linear space, so its class and the class of `V_T` are `1` at `ε₁ = ε₂ = 0`,
`σ = 1`. The `sorry`s reached (checked with `#sorry_deps` on 9 December 2026) are
`costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes_holds` (a published
statement without proof, whose form in the classes `[𝔑_μ]` and whose proof are ours) and
`nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi_holds` (Nakajima's published theorem
composed with our identification of Nakajima's isomorphism with `Ψ`), through `unionJack`; see
their docstrings.
`WGA.initialChart` reaches no `sorry`.

Here `Λ_A ⊂ V_T` is the coordinate subspace `{u_b = 0 (b ∈ A), l_b = 0 (b ∉ A)}` of Theorem 1.2 of
`stanley_sums_note.tex`, `D(A) = diagOf A` is the Stanley diagram attached to the set `A` of boxes
there, and `σ` is the weight of the total degree.

**What is proved.**
* `degClass_single` (report §2, step 2): at a smooth point, `Σ_A c_A = 1`, so exactly one set
  `A₀` of boxes has `c_{A₀} = 1` and the others have `c_A = 0`.
* `ktcLinear_of_smooth`: then `𝒦(TC_T) = 𝒦(V_T) ∏_{b∈A₀} (1 - e^{U_b + σ}) ∏_{b∉A₀} (1 - e^{-L_b + σ})`,
  by unique factorization of products of linear forms.
* `lrCoeff_eq_sign_of_smooth` (report §2, steps 3 and 4): at a smooth point
  `c^λ_{μν} = (-1)^{|wt D(A₀)|}` and `g_T = (-1)^{|wt D(A₀)|} [D(A₀)]`.
* `jackPair_eq_value_with_even_weight_of_smooth_triple`,
  `jackPair_eq_value_with_even_weight_of_smoothness`: the first sentence of Conjecture 8.5 (with
  `c^λ_{μν} = 1`, `g_T` is the value of one Stanley diagram, of even weight) at a smooth point,
  and for all triples from statement (S) of notes 59.2, given `StanleyDegeneration` and
  `JackAtOne`. It does not need (W).
* `stanley1989_conj_8_5_c1_hook_product_of_stanley_degeneration_and_jack_at_one_and_smoothness_and_statement_w`:
  Conjecture 8.5 with its count, from (S) and (W). The count needs (W), which
  is not proved here. Its proof in the notes (Corollary 59.2) goes through Proposition 59.1 and
  the combinatorial statement (Σ) (report §3).
-/

open MvPolynomial SymFun StanleyDiagram

namespace UnionCorr

namespace StanleySmooth

open StanleySum KTT LinCone

noncomputable section

/-- `degEval` of the class `∏_{b∈A} (U_b + σ) ∏_{b∉A} (-L_b + σ)` of `Λ_A` is `1`. -/
theorem degEval_term {μ ν lam : YoungDiagram} (A : Finset (Box μ ν lam)) :
    degEval ((∏ b ∈ A, Geo.lin (addDeg (boxU b))) * ∏ b ∈ Aᶜ, Geo.lin (addDeg (-boxL b))) = 1 := by
  have hU : ∀ b : Box μ ν lam, degEval (Geo.lin (addDeg (boxU b))) = 1 := by
    intro b
    rw [degEval_lin]
    simp [addDeg, boxU, wt2_deg]
  have hL : ∀ b : Box μ ν lam, degEval (Geo.lin (addDeg (-boxL b))) = 1 := by
    intro b
    rw [degEval_lin]
    simp [addDeg, boxL, wt2_deg]
  rw [map_mul, map_prod, map_prod]
  simp only [hU, hL, Finset.prod_const_one, mul_one]

/-- The normal weights `U_b + σ`, `-L_b + σ` have total-degree coordinate `1`. -/
theorem normalWts_deg {μ ν lam : YoungDiagram} (A : Finset (Box μ ν lam)) :
    ∀ v ∈ normalWts A, v TBasis.deg = 1 := by
  intro v hv
  rcases Multiset.mem_add.mp hv with h | h
  · obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp h
    simp [addDeg, boxU, wt2_deg]
  · obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp h
    simp [addDeg, boxL, wt2_deg]

/-- `∏_{b∈A} (U_b + σ) ∏_{b∉A} (-L_b + σ)` is the product of the linear forms of `normalWts A`. -/
theorem prod_normalWts {μ ν lam : YoungDiagram} (A : Finset (Box μ ν lam)) :
    (∏ b ∈ A, Geo.lin (addDeg (boxU b))) * ∏ b ∈ Aᶜ, Geo.lin (addDeg (-boxL b)) =
      ((normalWts A).map Geo.lin).prod := by
  rw [normalWts, Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_map,
    Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod]
  rfl

/-- **One set of boxes at a smooth point** (report §2, step 2; Theorem 1.2 (iv): `Σ_A c_A` is the
multiplicity, and a linear space has multiplicity `1`). If `𝔏` is smooth at `I_T` and the `c_A`
satisfy `DegenerationClass`, then exactly one set `A₀` of boxes has `c_{A₀} = 1`, and `c_A = 0`
for the others. Proof: at `ε₁ = ε₂ = 0`, `σ = 1` the classes of `TC_T`, of `V_T` and of each `Λ_A`
are `1`, so `Σ_A c_A = 1`. -/
theorem degClass_single {μ ν lam : YoungDiagram} {c : Finset (Box μ ν lam) → ℕ}
    (_hs : lam.size = μ.size + ν.size) (h : ∃ d, SmoothAtDim (μ, ν, lam) d)
    (hc : DegenerationClass μ ν lam c) :
    ∃ A₀, c A₀ = 1 ∧ ∀ A, A ≠ A₀ → c A = 0 := by
  obtain ⟨d, hd⟩ := h
  have h1 := congrArg degEval hc
  rw [degEval_classTC hd, map_mul, degEval_classTS, one_mul, map_sum] at h1
  simp only [map_smul, degEval_term, smul_eq_mul, mul_one] at h1
  have h2 : ∑ A, c A = 1 := by exact_mod_cast h1.symm
  obtain ⟨A₀, -, hA₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := c)
    (by rw [h2]; exact one_ne_zero)
  have hsplit := Finset.add_sum_erase Finset.univ c (Finset.mem_univ A₀)
  rw [h2] at hsplit
  have hA₀1 : c A₀ = 1 := by omega
  refine ⟨A₀, hA₀1, fun A hA => ?_⟩
  have h0 : ∑ x ∈ Finset.univ.erase A₀, c x = 0 := by omega
  exact (Finset.sum_eq_zero_iff.mp h0) A (Finset.mem_erase.mpr ⟨hA, Finset.mem_univ A⟩)

/-- **The `K`-polynomial at a smooth point** (report §2, item 4 and its proof). If `𝔏` is smooth
at `I_T` and `c` is the indicator of `A₀` in `DegenerationClass`, then
`𝒦(TC_T) = 𝒦(V_T) ∏_{b∈A₀} (1 - e^{U_b + σ}) ∏_{b∉A₀} (1 - e^{-L_b + σ})`. Proof: both classes are
products of linear forms with total-degree coordinate `1` (`linearCone_of_smoothAtDim`,
`tangentSpace_linear`), `DegenerationClass` makes the multisets of these forms agree by unique
factorization (`eq_of_prod_lin_eq`), and the `K`-polynomials are the corresponding products. -/
theorem ktcLinear_of_smooth {μ ν lam : YoungDiagram} {c : Finset (Box μ ν lam) → ℕ}
    {A₀ : Finset (Box μ ν lam)} (_hs : lam.size = μ.size + ν.size)
    (h : ∃ d, SmoothAtDim (μ, ν, lam) d) (hc : DegenerationClass μ ν lam c) (hA₀ : c A₀ = 1)
    (hA : ∀ A, A ≠ A₀ → c A = 0) : KTCLinear μ ν lam A₀ := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨N, -, hkN, hcN, hdN⟩ := linearCone_of_smoothAtDim hd
  obtain ⟨NV, -, hkV, hcV, hdV⟩ := tangentSpace_linear μ ν lam
  have hsum : ∑ A : Finset (Box μ ν lam), (c A : ℚ) •
      ((∏ b ∈ A, Geo.lin (addDeg (boxU b))) * ∏ b ∈ Aᶜ, Geo.lin (addDeg (-boxL b))) =
        ((normalWts A₀).map Geo.lin).prod := by
    rw [Finset.sum_eq_single A₀ (fun A _ hA' => by rw [hA A hA', Nat.cast_zero, zero_smul])
      (fun h => absurd (Finset.mem_univ A₀) h), hA₀, Nat.cast_one, one_smul, prod_normalWts]
  unfold DegenerationClass at hc
  rw [hsum, hcN, hcV, ← Multiset.prod_add, ← Multiset.map_add] at hc
  have hdV' : ∀ v ∈ NV + normalWts A₀, v TBasis.deg = 1 := by
    intro v hv
    rcases Multiset.mem_add.mp hv with h | h
    · exact hdV v h
    · exact normalWts_deg A₀ v h
  have hNe : N = NV + normalWts A₀ := eq_of_prod_lin_eq hdN hdV' hc
  unfold KTCLinear
  rw [hkN, hNe, add_comm, StairTC.altSumM_add, ← hkV]

/-- **A smooth point has `c^λ_{μν} = ±1`** (report §2, steps 3 and 4; notes 59.2 (2)). If
`|λ| = |μ| + |ν|` and `𝔏` is smooth at `I_T`, there is a set `A₀` of boxes with
`c^λ_{μν} = (-1)^{|wt D(A₀)|}` and `g_T = (-1)^{|wt D(A₀)|} [D(A₀)]` with Jack hooks, where
`D(A₀) = diagOf A₀` and `|wt D(A₀)|` is the absolute value of its weight. This is given
`StanleyDegeneration` and `JackAtOne`, for a Jack family `P`. -/
theorem lrCoeff_eq_sign_of_smooth (hS : StanleyDegeneration) (hJ : JackAtOne)
    (P : YoungDiagram → SymFun (RatFunc ℚ)) (hP : IsJackP jackAlpha P) (μ ν lam : YoungDiagram)
    (hs : lam.size = μ.size + ν.size) (h : ∃ d, SmoothAtDim (μ, ν, lam) d) :
    ∃ A₀ : Finset (Box μ ν lam),
      lrCoeff μ ν lam = (-1) ^ (weight (diagOf A₀)).natAbs ∧
      jackPair jackAlpha P μ ν lam =
        (-1) ^ (weight (diagOf A₀)).natAbs * value (jackHook jackAlpha) (diagOf A₀) := by
  obtain ⟨c, hc⟩ := hS μ ν lam hs
  obtain ⟨A₀, hA₀, hA⟩ := degClass_single hs h hc
  refine ⟨A₀, ?_, ?_⟩
  · rw [← signedSum_eq_lrCoeff hJ P hP μ ν lam hs c hc, Finset.sum_eq_single A₀
      (fun A _ hA' => by rw [hA A hA', Nat.cast_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ A₀) h), hA₀]
    push_cast
    ring
  · rw [Aux.jackPair_eq_sum P hP μ ν lam hs c hc, Finset.sum_eq_single A₀
      (fun A _ hA' => by rw [hA A hA', Nat.cast_zero, mul_zero, Int.cast_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ A₀) h), hA₀]
    push_cast
    ring

/-- **The first sentence of Conjecture 8.5 at a smooth point** (report §2, step 4; notes 59.2).
Given `StanleyDegeneration` and `JackAtOne`, for a Jack family `P`: if `c^λ_{μν} = 1` and `𝔏` is
smooth at `I_T`, then `g_T = [D]` for a Stanley diagram `D` of even weight, namely `D = D(A₀)`. -/
theorem jackPair_eq_value_with_even_weight_of_smooth_triple (hS : StanleyDegeneration)
    (hJ : JackAtOne) (P : YoungDiagram → SymFun (RatFunc ℚ)) (hP : IsJackP jackAlpha P)
    (μ ν lam : YoungDiagram)
    (hc1 : lrCoeff μ ν lam = 1) (h : ∃ d, SmoothAtDim (μ, ν, lam) d) :
    ∃ D : StanleyDiagram μ ν lam,
      jackPair jackAlpha P μ ν lam = value (jackHook jackAlpha) D ∧ Even (weight D) := by
  have hs : lam.size = μ.size + ν.size := (lrCoeff_eq_one_size hc1).symm
  obtain ⟨A₀, h1, h2⟩ := lrCoeff_eq_sign_of_smooth hS hJ P hP μ ν lam hs h
  rw [hc1] at h1
  have hev : Even (weight (diagOf A₀)).natAbs := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow] at h1
    norm_num at h1
  refine ⟨diagOf A₀, ?_, Int.natAbs_even.mp hev⟩
  rw [h2, hev.neg_one_pow, one_mul]

/-- **The first sentence of Conjecture 8.5 from (S)** (report §2; notes 59.2). Given
`StanleyDegeneration`, `JackAtOne` and statement (S), for every triple with `c^λ_{μν} = 1` the
Jack coefficient `g_T` is the value `[D]` of a Stanley diagram `D` of even weight. -/
theorem jackPair_eq_value_with_even_weight_of_smoothness (hS : StanleyDegeneration)
    (hJ : JackAtOne) (hSm : StatementS) :
    ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
      ∀ μ ν lam : YoungDiagram, lrCoeff μ ν lam = 1 →
        ∃ D : StanleyDiagram μ ν lam,
          jackPair jackAlpha P μ ν lam = value (jackHook jackAlpha) D ∧ Even (weight D) :=
  fun P hP μ ν lam hc1 =>
    jackPair_eq_value_with_even_weight_of_smooth_triple hS hJ P hP μ ν lam hc1 (hSm μ ν lam hc1)

/-- The number of boxes of a triple is `|μ| + |ν| + |λ|`. -/
theorem card_box (μ ν lam : YoungDiagram) :
    Fintype.card (Box μ ν lam) = μ.size + ν.size + lam.size := by
  simp only [Box, Fintype.card_sum, Fintype.card_coe, YoungDiagram.size]
  ring

/-- **Conjecture 8.5 from (S) and (W)** (report §2, item 4; notes 59.2). Given
`StanleyDegeneration`, `JackAtOne`, statement (S) and statement (W), Stanley's Conjecture 8.5
holds. With (W), the set `A₀` has `|λ|` elements, so `D(A₀)` has weight `0` (`dictWeight`), and
`g_T = [D(A₀)]` by `Aux.jackPair_eq_sum`. The proof does not use `JackAtOne`: the sign
`(-1)^{|D(A₀)|}` is `1` because the weight is `0`. -/
theorem stanley1989_conj_8_5_c1_hook_product_of_stanley_degeneration_and_jack_at_one_and_smoothness_and_statement_w
    (hS : StanleyDegeneration) (_hJ : JackAtOne) (hSm : StatementS) (hW : StatementW) :
    stanley1989_conj_8_5_c1_hook_product := by
  rw [stanley1989_conj_8_5_c1_hook_product_iff_mickler_2401_01582v3_conj_1_5_c1_diagram_exists]
  intro P hP μ ν lam hc1
  have hs : lam.size = μ.size + ν.size := (lrCoeff_eq_one_size hc1).symm
  have h := hSm μ ν lam hc1
  obtain ⟨c, hc⟩ := hS μ ν lam hs
  obtain ⟨A₀, hA₀, hA⟩ := degClass_single hs h hc
  have hcard : A₀.card = lam.size := hW μ ν lam c hs h hc A₀ (by rw [hA₀]; exact one_ne_zero)
  have hw0 : weight (diagOf A₀) = 0 := by
    rw [dictWeight, Finset.card_compl, card_box, hcard, hs]
    omega
  refine ⟨diagOf A₀, hw0, ?_⟩
  rw [Aux.jackPair_eq_sum P hP μ ν lam hs c hc, Finset.sum_eq_single A₀
    (fun A _ hA' => by rw [hA A hA', Nat.cast_zero, mul_zero, Int.cast_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ A₀) h), hA₀, hw0]
  simp

end

end StanleySmooth

end UnionCorr
