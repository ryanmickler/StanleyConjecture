import StanleyConj.ShiftedJackLaurent

/-!
# Laurent integrality by Jack characters

Alexandersson–Féray, *A positivity conjecture on the structure constants of shifted
Jack functions*, [arXiv:1912.05203v1](https://arxiv.org/pdf/1912.05203v1#page=4),
Proposition 2, p. 4, prove rational polynomiality using scaled characters. Here the
unscaled character products of Ben Dali give integrality. The two input factors
`z_ρ z_τ` are integers and the projection introduces no inverse `z_π`.
-/

open SymFun MvPolynomial

noncomputable section

namespace ShiftedJack

local notation "K" => RatFunc ℚ
local notation "α" => jackAlpha
local notation "V" => YoungDiagram → K

variable {P : YoungDiagram → SymFun K}

/-- The character product theorem in the normalization of Ben Dali, §1.4, (3).
Each coefficient is an integer polynomial in `b = α - 1`, and the character filtration
bounds the output size by the sum of the two sizes. -/
def IntegralCharacterProducts (P : YoungDiagram → SymFun K) : Prop :=
  ∀ ρ τ : PowType, ∃ (s : Finset PowType) (b : PowType → Polynomial ℤ),
    (∀ π ∈ s, π.size ≤ ρ.size + τ.size) ∧
    character P ρ * character P τ =
      ∑ π ∈ s, Polynomial.aeval (α - 1) (b π) • character P π

/-- The scale relating power sums to characters is nonzero over the rational function field. -/
theorem characterScale_ne_zero (ρ : PowType) : characterScale ρ ≠ 0 :=
  div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (JackLimit.zee_pos ρ).ne')
    (pow_ne_zero _ RatFunc.X_ne_zero)) (pow_ne_zero _ RatFunc.X_ne_zero)

/-- A character contributes to exactly its own size. At that size its value is the
ordinary power-sum coefficient, and the projection supplies `α^|λ|`. -/
theorem project_character (hP : IsJackP α P) (lam : YoungDiagram) (π : PowType) :
    project P lam (character P π) =
      α ^ lam.size * (if π.size = lam.size then coeff π (jackJ α P lam) else 0) := by
  have hf : SymFun.IsHomogeneous (pMon π : SymFun K) π.size :=
    isWeightedHomogeneous_monomial _ _ _ (by
      simp [Finsupp.weight_apply, PowType.size, Finsupp.sum, mul_comm])
  have h := project_shift hP lam hf
  rw [shift_pMon, map_smul, smul_eq_mul, Pi.smul_apply, smul_eq_mul] at h
  apply mul_left_cancel₀ (characterScale_ne_zero π)
  rw [h]
  split_ifs with he
  · simp only [character, he, le_refl, if_true, Nat.sub_self, zero_add, Nat.choose_self,
      Nat.cast_one, Finsupp.single_zero, add_zero, one_mul]
    ring
  · simp

/-- Substituting `α-1` in an integer polynomial still gives an integer polynomial in `α`. -/
theorem aeval_sub_one_mem (f : Polynomial ℤ) :
    Polynomial.aeval (α - 1) f ∈ integerPolys := by
  refine ⟨f.comp (Polynomial.X - 1), ?_⟩
  change Polynomial.aeval α _ = _
  rw [Polynomial.aeval_comp]
  simp

/-- Ben Dali's product formula and the ordinary integral power-sum lattice give a factor
`α^|λ|` in every projected character product. -/
theorem project_character_mul (hP : IsJackP α P) (hb : IntegralCharacterProducts P)
    (lam : YoungDiagram) (ρ τ : PowType) :
    ∃ u ∈ integerPolys, project P lam (character P ρ * character P τ) = α ^ lam.size * u := by
  obtain ⟨s, b, _, he⟩ := hb ρ τ
  let term (π : PowType) := Polynomial.aeval (α - 1) (b π) *
    (if π.size = lam.size then coeff π (jackJ α P lam) else 0)
  refine ⟨∑ π ∈ s, term π, integerPolys.sum_mem (fun π _ => ?_), ?_⟩
  · unfold term
    refine integerPolys.mul_mem (aeval_sub_one_mem _) ?_
    split
    · exact jack_coeff_mem hP lam π
    · exact zero_mem _
  · rw [he, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [map_smul, smul_eq_mul, project_character hP, mul_left_comm]

/-- A nonempty partition has at least one part. -/
theorem length_pos_of_size_pos {ρ : PowType} (h : 0 < ρ.size) : 0 < ρ.length := by
  have hn : ρ ≠ 0 := by
    rintro rfl
    simp [PowType.size] at h
  obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hn
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
    (Finset.single_le_sum (f := fun i => ρ i) (fun _ _ => Nat.zero_le _) hk)

/-- Clear the input denominators and remove `e` powers of `α`, with `e = 0` always
allowed and `e = 1` allowed for a nonempty input. The remaining character coefficients
are integer polynomials. -/
theorem scaled_shiftedJ (hP : IsJackP α P) (μ : YoungDiagram) {e : ℕ}
    (he : e ≤ 1) (hm : e ≤ μ.size) :
    ∃ (s : Finset PowType) (c : PowType → K), (∀ ρ, c ρ ∈ integerPolys) ∧
      α ^ μ.size • shiftedJ P μ = α ^ e • ∑ ρ ∈ s, c ρ • character P ρ := by
  let c (ρ : PowType) := coeff ρ (jackJ α P μ) * (ρ.zee : K) * α ^ (ρ.length - e)
  refine ⟨(jackJ α P μ).support, c, fun ρ =>
    integerPolys.mul_mem (integerPolys.mul_mem (jack_coeff_mem hP μ ρ)
      (natCast_mem _ _)) (integerPolys.pow_mem alpha_mem _), ?_⟩
  rw [shiftedJ, shift_eq_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hf : SymFun.IsHomogeneous (jackJ α P μ) μ.size := isHomogeneous_smul (hP.homogeneous μ) _
  have hs := size_of_mem hf hρ
  have hl : e ≤ PowType.length ρ := by
    by_cases hz : e = 0
    · omega
    · have h := length_pos_of_size_pos (ρ := ρ) (by omega)
      omega
  rw [smul_smul, smul_smul]
  congr 1
  unfold c characterScale
  have ha : α ≠ 0 := RatFunc.X_ne_zero
  rw [hs, mul_left_comm (α ^ e), ← pow_add, Nat.add_sub_of_le hl]
  field_simp

/-- For any two sums of characters with integral coefficients, the projected product
is divisible by `α^|λ|` in the integer polynomial ring. -/
theorem project_sums (hP : IsJackP α P) (hb : IntegralCharacterProducts P)
    (lam : YoungDiagram) (s t : Finset PowType) (c v : PowType → K)
    (hc : ∀ ρ, c ρ ∈ integerPolys) (hv : ∀ τ, v τ ∈ integerPolys) :
    ∃ u ∈ integerPolys, project P lam ((∑ ρ ∈ s, c ρ • character P ρ) *
      (∑ τ ∈ t, v τ • character P τ)) = α ^ lam.size * u := by
  choose w hw he using project_character_mul hP hb lam
  refine ⟨∑ ρ ∈ s, ∑ τ ∈ t, c ρ * v τ * w ρ τ,
    integerPolys.sum_mem fun ρ _ => integerPolys.sum_mem fun τ _ =>
      integerPolys.mul_mem (integerPolys.mul_mem (hc ρ) (hv τ)) (hw ρ τ), ?_⟩
  rw [Finset.sum_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, he]
  ring

/-- The exponent estimate before division. Each nonempty input permits one
additional power of the parameter on the right. -/
theorem pairing_scaled (hP : IsJackP α P) (hb : IntegralCharacterProducts P)
    (μ ν lam : YoungDiagram) {e : ℕ} (he : e ≤ 1) (hm : e ≤ μ.size) (hn : e ≤ ν.size) :
    ∃ u ∈ integerPolys, α ^ (μ.size + ν.size) * pairing P μ ν lam =
      α ^ (lam.size + e + e) * u := by
  obtain ⟨s, c, hc, hs⟩ := scaled_shiftedJ hP μ he hm
  obtain ⟨t, v, hv, ht⟩ := scaled_shiftedJ hP ν he hn
  obtain ⟨u, hu, hj⟩ := project_sums hP hb lam s t c v hc hv
  refine ⟨u, hu, ?_⟩
  have h := congrArg (project P lam) (congrArg₂ (· * ·) hs ht)
  simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, hj] at h
  rw [pairing, pow_add, mul_assoc, mul_left_comm, h, pow_add, pow_add]
  ring

/-- The character proof of Laurent integrality, including empty inputs and zero coefficients. -/
theorem pairing_laurent_of_character_products (hP : IsJackP α P)
    (hb : IntegralCharacterProducts P) (μ ν lam : YoungDiagram) :
    pairing P μ ν lam ∈ laurent := by
  obtain ⟨u, hu, he⟩ := pairing_scaled hP hb μ ν lam (e := 0) (by decide)
    (Nat.zero_le _) (Nat.zero_le _)
  exact ⟨μ.size + ν.size, he.symm ▸ integerPolys.mul_mem (integerPolys.pow_mem alpha_mem _) hu⟩

/-- Integer strengthening of Alexandersson–Féray, Proposition 2, with both inputs nonempty.
The exponent is signed, so the statement also covers top degree and defect one. -/
theorem pairing_polynomial_of_character_products (hP : IsJackP α P)
    (hb : IntegralCharacterProducts P) {μ ν : YoungDiagram} (hm : 0 < μ.size)
    (hn : 0 < ν.size) (lam : YoungDiagram) :
    α ^ ((μ.size : ℤ) + ν.size - lam.size - 2) * pairing P μ ν lam ∈ integerPolys := by
  obtain ⟨u, hu, he⟩ := pairing_scaled hP hb μ ν lam le_rfl hm hn
  have ha : α ≠ 0 := RatFunc.X_ne_zero
  suffices α ^ ((μ.size : ℤ) + ν.size - lam.size - 2) * pairing P μ ν lam = u by
    rwa [this]
  apply mul_left_cancel₀ (pow_ne_zero (lam.size + 1 + 1) ha)
  rw [← he, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ ha, ← zpow_natCast]
  congr 2
  omega

/-- The filtration bound on the character products implies the support bound on
shifted Jack coefficients independently of finite-variable interpolation. -/
theorem pairing_zero_of_character_products (hP : IsJackP α P)
    (hb : IntegralCharacterProducts P) {μ ν lam : YoungDiagram}
    (hlt : μ.size + ν.size < lam.size) : pairing P μ ν lam = 0 := by
  have hj (σ : YoungDiagram) : SymFun.IsHomogeneous (jackJ α P σ) σ.size :=
    isHomogeneous_smul (hP.homogeneous σ) _
  rw [pairing, shiftedJ, shiftedJ, shift_eq_sum, shift_eq_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun ρ hρ => ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun τ hτ => ?_
  obtain ⟨s, b, hs, he⟩ := hb ρ τ
  rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, he, map_sum]
  have hz (π : PowType) (hπ : π ∈ s) : project P lam (character P π) = 0 := by
    have h := hs π hπ
    rw [size_of_mem (hj μ) hρ, size_of_mem (hj ν) hτ] at h
    rw [project_character hP, if_neg (by omega), mul_zero]
  rw [Finset.sum_eq_zero (fun π hπ => by rw [map_smul, hz π hπ, smul_zero]),
    smul_zero, smul_zero]

end ShiftedJack
