import StanleyConj.UnionGrojnowskiProofs

/-!
# Shifted Jack functions and extraction of a product coefficient

We work with values on all Young diagrams. The power sums are shifted by Lassalle's
character formula, with the unscaled characters of Ben Dali. Subtracting the contributions
of sizes below the output size implements the degree projection of Mickler, *Congruences
of shifted Jack Littlewood–Richardson coefficients*, arXiv:2606.17822v3, §§2.1–2.3.
The extraction theorem checks the normalization against multiplication in the integral basis.
-/

open SymFun MvPolynomial MacCongruence UnionCorr.GrojProofs

open scoped Classical

noncomputable section

namespace ShiftedJack

local notation "K" => RatFunc ℚ
local notation "α" => jackAlpha
local notation "V" => YoungDiagram → K

variable {P : YoungDiagram → SymFun K}

/-- Ben Dali, *Differential equations for the series of hypermaps with control on their full
degree profile*, [arXiv:2402.14668v2](https://arxiv.org/pdf/2402.14668v2#page=5), §1.3, p. 5.
For a partition of size at least `|ρ|`, append ones and count the choices of the original
ones. There is no `z_ρ` factor in this normalization. -/
def character (P : YoungDiagram → SymFun K) (ρ : PowType) (κ : YoungDiagram) : K :=
  if ρ.size ≤ κ.size then
    let q := κ.size - ρ.size
    (Nat.choose (q + ρ 1) (ρ 1) : K) * coeff (ρ + Finsupp.single 1 q) (jackJ α P κ)
  else 0

/-- The scalar multiplying the unscaled character in Lassalle's shift of `p_ρ`. -/
def characterScale (ρ : PowType) : K := (ρ.zee : K) * α ^ ρ.length / α ^ ρ.size

/-- The shift of the power sum `p_ρ` is `α^(ℓ(ρ)−|ρ|) z_ρ Θ_ρ`. We take the linear extension
as our definition of the shift on ordinary symmetric functions. This is Lassalle, *A positivity conjecture for Jack
polynomials*, [arXiv:math/0703487v2](https://arxiv.org/pdf/math/0703487v2#page=8), §3,
Proposition 2, (3.2), p. 8, with the vanishing below size from (3.1), p. 7. -/
def shift (P : YoungDiagram → SymFun K) : SymFun K →ₗ[K] (V) :=
  (basisMonomials ℕ+ K).constr K fun ρ => characterScale ρ • character P ρ

/-- Shift of a single power-sum monomial, in the normalization used for character products. -/
theorem shift_pMon (P : YoungDiagram → SymFun K) (ρ : PowType) :
    shift P (pMon ρ) = characterScale ρ • character P ρ := by
  change shift P (basisMonomials ℕ+ K ρ) = _
  exact Module.Basis.constr_basis _ _ _ _

/-- Expand the shifted function into characters on the support of its ordinary coefficients. -/
theorem shift_eq_sum (P : YoungDiagram → SymFun K) (f : SymFun K) :
    shift P f = ∑ ρ ∈ f.support, (coeff ρ f * characterScale ρ) • character P ρ := by
  conv_lhs => rw [f.as_sum, map_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have he : monomial ρ (coeff ρ f) = coeff ρ f • (pMon ρ : SymFun K) := by
    rw [pMon, ← map_smul, smul_eq_mul, mul_one]
  rw [he, map_smul, shift_pMon, smul_smul]

/-- The integral shifted Jack function `J#_μ` as a function on partitions. -/
def shiftedJ (P : YoungDiagram → SymFun K) (μ : YoungDiagram) : V :=
  shift P (jackJ α P μ)

/-- Each power sum in a homogeneous symmetric function has the specified total size. -/
theorem size_of_mem {f : SymFun K} {d : ℕ} (hf : SymFun.IsHomogeneous f d)
    {ρ : PowType} (hρ : ρ ∈ f.support) : ρ.size = d := by
  have h : Finsupp.weight (fun k : ℕ+ => (k : ℕ)) ρ = d := hf (mem_support_iff.1 hρ)
  simpa [Finsupp.weight_apply, PowType.size, Finsupp.sum, mul_comm] using h

/-- On diagrams of its degree the shift is the ordinary Jack pairing divided by `α^d`. -/
theorem shift_on_size (P : YoungDiagram → SymFun K) {f : SymFun K} {κ : YoungDiagram}
    (hf : SymFun.IsHomogeneous f κ.size) :
    shift P f κ = jackForm α f (jackJ α P κ) / α ^ κ.size := by
  rw [shift_eq_sum, Finset.sum_apply, jackForm, diagForm, Finset.sum_div]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, character, characterScale, size_of_mem hf hρ,
    le_refl, if_true, Nat.sub_self, zero_add, Nat.choose_self, Nat.cast_one,
    Finsupp.single_zero, add_zero, one_mul, jackWeight]
  ring

/-- Below its degree the shift vanishes, since all the character indices are too large. -/
theorem shift_below (P : YoungDiagram → SymFun K) {f : SymFun K} {d : ℕ}
    (hf : SymFun.IsHomogeneous f d) {κ : YoungDiagram} (hlt : κ.size < d) :
    shift P f κ = 0 := by
  rw [shift_eq_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun ρ hρ => ?_
  simp [character, size_of_mem hf hρ, not_le.mpr hlt]

/-- The interpolation matrix at a fixed size is diagonal, with diagonal `j_μ/α^|μ|`. -/
theorem shiftedJ_on_size (hP : IsJackP α P) {μ κ : YoungDiagram} (h : κ.size = μ.size) :
    shiftedJ P μ κ = if μ = κ then jackNorm α μ / α ^ κ.size else 0 := by
  have hf : SymFun.IsHomogeneous (jackJ α P μ) κ.size := by
    rw [h]
    exact isHomogeneous_smul (hP.homogeneous μ) _
  rw [shiftedJ, shift_on_size P hf]
  split_ifs with he
  · subst κ
    rw [jackForm_jackJ_self hP]
  · rw [jackForm_J_J_of_ne hP he, zero_div]

/-- Interpolate the size-`d` values by a linear combination of the shifted Jacks of size `d`. -/
def layer (P : YoungDiagram → SymFun K) (d : ℕ) : (V) →ₗ[K] (V) :=
  ∑ κ ∈ sizeEq d, ((α ^ d / jackNorm α κ) •
    (LinearMap.proj κ : (V) →ₗ[K] K)).smulRight (shiftedJ P κ)

/-- Remove the components of sizes strictly below `n`, in increasing order of size. -/
def residual (P : YoungDiagram → SymFun K) : ℕ → (V) →ₗ[K] (V)
  | 0 => LinearMap.id
  | n + 1 => (LinearMap.id - layer P n).comp (residual P n)

/-- Removing layers below the degree of a shifted Jack leaves it unchanged. -/
theorem residual_le (hP : IsJackP α P) (μ : YoungDiagram) {n : ℕ}
    (h : n ≤ μ.size) : residual P n (shiftedJ P μ) = shiftedJ P μ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [residual, LinearMap.comp_apply, ih (by omega), LinearMap.sub_apply, LinearMap.id_apply]
    suffices layer P n (shiftedJ P μ) = 0 by rw [this, sub_zero]
    rw [layer, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun κ hκ => ?_
    have hκ' := mem_sizeEq.mp hκ
    have hz : shiftedJ P μ κ = 0 := shift_below P
      (isHomogeneous_smul (hP.homogeneous μ) _) (by omega)
    simp [hz]

/-- The diagonal interpolation values ensure that each layer fixes its own Jack functions. -/
theorem layer_same (hP : IsJackP α P) (μ : YoungDiagram) :
    layer P μ.size (shiftedJ P μ) = shiftedJ P μ := by
  rw [layer, LinearMap.sum_apply, Finset.sum_eq_single μ]
  · simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, shiftedJ_on_size hP (μ := μ) rfl, if_true]
    have hn := jackNorm_ne_zero μ
    have ha : α ≠ 0 := RatFunc.X_ne_zero
    rw [show α ^ μ.size / jackNorm α μ * (jackNorm α μ / α ^ μ.size) = 1 by
      field_simp, one_smul]
  · intro κ hk hne
    simp [shiftedJ_on_size hP (mem_sizeEq.mp hk), Ne.symm hne]
  · exact fun h => (h (mem_sizeEq.mpr rfl)).elim

/-- After its own layer is removed, a shifted Jack contributes zero to every larger size. -/
theorem residual_gt (hP : IsJackP α P) (μ : YoungDiagram) {n : ℕ}
    (h : μ.size < n) : residual P n (shiftedJ P μ) = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [residual, LinearMap.comp_apply]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with he | hl
    · subst n
      rw [residual_le hP μ le_rfl, LinearMap.sub_apply, LinearMap.id_apply,
        layer_same hP, sub_self]
    · rw [ih hl, map_zero]

/-- Project onto degree `|λ|` and evaluate at `λ`, clearing the factor `α^(-|λ|)`. -/
def project (P : YoungDiagram → SymFun K) (lam : YoungDiagram) : (V) →ₗ[K] K :=
  α ^ lam.size • (LinearMap.proj lam).comp (residual P lam.size)

/-- At the size of a homogeneous input the projected shift gives the ordinary pairing.
All other sizes give zero. This is the degree projection in the congruences paper. -/
theorem project_shift (hP : IsJackP α P) (lam : YoungDiagram)
    {d : ℕ} {f : SymFun K} (hf : SymFun.IsHomogeneous f d) :
    project P lam (shift P f) =
      if d = lam.size then α ^ lam.size * shift P f lam else 0 := by
  have hr : residual P lam.size (shift P f) =
      if lam.size ≤ d then shift P f else 0 := by
    conv_lhs => rw [eq_sum_J hP hf, map_sum, map_sum]
    split_ifs with h
    · conv_rhs => rw [eq_sum_J hP hf, map_sum]
      refine Finset.sum_congr rfl fun κ hk => ?_
      rw [map_smul, map_smul]
      exact congrArg (_ • ·) (residual_le hP κ (by rw [mem_sizeEq.mp hk]; exact h))
    · refine Finset.sum_eq_zero fun κ hk => ?_
      rw [map_smul, map_smul, ← shiftedJ, residual_gt hP _ (by
        rw [mem_sizeEq.mp hk]; exact lt_of_not_ge h), smul_zero]
  simp only [project, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    smul_eq_mul, hr]
  rcases lt_trichotomy d lam.size with h | h | h
  · simp [h.ne, not_le.mpr h]
  · simp [h]
  · simp [h.ne', h.le, shift_below P hf h]

/-- The functional extracting the coefficient of `J#_λ` takes value `j_λ` on that basis
element, and zero on every other shifted Jack. -/
theorem project_shiftedJ (hP : IsJackP α P) (lam κ : YoungDiagram) :
    project P lam (shiftedJ P κ) = if κ = lam then jackNorm α lam else 0 := by
  have hf : SymFun.IsHomogeneous (jackJ α P κ) κ.size := isHomogeneous_smul (hP.homogeneous κ) _
  rw [shiftedJ, project_shift hP lam hf]
  by_cases he : κ.size = lam.size
  · rw [if_pos he, ← shiftedJ, shiftedJ_on_size hP he.symm]
    split_ifs with h
    · subst κ
      have ha : α ≠ 0 := RatFunc.X_ne_zero
      field_simp
    · exact mul_zero _
  · simp [he, show κ ≠ lam from fun h => he (h ▸ rfl)]

/-- The norm-cleared shifted Jack coefficient, denoted `g^λ_{μν}` in Alexandersson–Féray,
[*A positivity conjecture on the structure constants of shifted Jack functions*,
arXiv:1912.05203v1](https://arxiv.org/pdf/1912.05203v1#page=3), §4, (4)–(5), p. 3.
The ordinary Jack coefficient in the library uses a different normalization. -/
def pairing (P : YoungDiagram → SymFun K) (μ ν lam : YoungDiagram) : K :=
  project P lam (shiftedJ P μ * shiftedJ P ν)

/-- For every finite expansion of the shifted product the extracted value is the
integral-basis coefficient times `j_λ`. Outside the expansion it is zero. -/
theorem pairing_of_expansion (hP : IsJackP α P) {μ ν : YoungDiagram}
    {s : Finset YoungDiagram} {c : YoungDiagram → K}
    (h : shiftedJ P μ * shiftedJ P ν = ∑ κ ∈ s, c κ • shiftedJ P κ) (lam : YoungDiagram) :
    pairing P μ ν lam = if lam ∈ s then c lam * jackNorm α lam else 0 := by
  rw [pairing, h, map_sum]
  simp only [map_smul, project_shiftedJ hP, smul_eq_mul, mul_ite, mul_zero]
  simp

/-- The projections separate arbitrary functions on partitions. If they all vanish then
each successive subtraction in the definition of `residual` subtracts zero. -/
theorem eq_zero_of_project_eq_zero {F : V} (h : ∀ κ, project P κ F = 0) : F = 0 := by
  have hval (κ : YoungDiagram) : residual P κ.size F κ = 0 := by
    have he : α ^ κ.size * residual P κ.size F κ = 0 := h κ
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ RatFunc.X_ne_zero)
  have hr (n : ℕ) : residual P n F = F := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [residual, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
      suffices layer P n (residual P n F) = 0 by rw [this, sub_zero, ih]
      rw [layer, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun κ hk => ?_
      have hκ := hval κ
      rw [mem_sizeEq.mp hk] at hκ
      simp [hκ]
  funext κ
  simpa only [hr, Pi.zero_apply] using hval κ

/-- The coefficient of the product in the integral shifted Jack basis, with its output
norm removed. The norm is nonzero over the rational function field. -/
def lrCoeff (P : YoungDiagram → SymFun K) (μ ν lam : YoungDiagram) : K :=
  pairing P μ ν lam / jackNorm α lam

/-- When all projections above the product degree vanish, the shifted product is exactly
the finite sum over diagrams up to that degree. The extraction lemma gives uniqueness. -/
theorem expand_of_support (hP : IsJackP α P) (μ ν : YoungDiagram)
    (hs : ∀ lam : YoungDiagram, μ.size + ν.size < lam.size → pairing P μ ν lam = 0) :
    shiftedJ P μ * shiftedJ P ν =
      ∑ κ ∈ sizeLE (μ.size + ν.size), lrCoeff P μ ν κ • shiftedJ P κ := by
  apply sub_eq_zero.mp
  apply eq_zero_of_project_eq_zero (P := P)
  intro lam
  rw [map_sub, map_sum]
  simp only [map_smul, project_shiftedJ hP, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', mem_sizeLE, sub_eq_zero]
  rw [← pairing]
  split_ifs with h
  · exact (div_mul_cancel₀ _ (jackNorm_ne_zero lam)).symm
  · exact hs lam (lt_of_not_ge h)

end ShiftedJack
