import StanleyConj.Hook21BddLabels
import StanleyConj.KernelSymmetry

/-!
# The rational constant term of the hook path

In §3 of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), equation (7)
is evaluated by residues. We use the interpolation in `KernelSymmetry`
with the extra node moved from zero to the auxiliary variable `z`.
The inside poles contribute multiples of `ξᵢ/(ξᵢ-z)`, with only negative
powers of `z`. The outside poles contribute the constant and multiples of
`Cⱼ z/(1-Cⱼ z)`, with only positive powers in the latter terms.

The conclusion is an identity of rational expressions off their poles.
It specifies the constant for this choice of geometric expansions. It
does not specialize a convergent infinite sum at the physical parameters.
-/

noncomputable section

open Finset

namespace UnionCorr.Zeta.HookFan

variable {K : Type*} [Field K] {n : ℕ}

/-- The nodes used in `kernelSum_node_identity`, with the extra node
at `z` instead of zero. -/
private def movingNode (β : K) (x y : Fin n → K) (z : K) : Option (Fin n ⊕ Fin n) → K
  | none => z
  | some i => kernelNode β x y (some i)

/-- A Lagrange summand at a node of the enlarged set. -/
private def nodeTerm (β : K) (x y : Fin n → K) (z : K) (i : Option (Fin n ⊕ Fin n)) : K :=
  (∏ k, (movingNode β x y z i - kernelRoot β x y k)) /
    ∏ j ∈ univ.erase i, (movingNode β x y z i - movingNode β x y z j)

/-- Moving the extra node changes just one denominator factor of any
old summand. This gives its simple pole as a function of `z`. -/
private theorem nodeTerm_some (β : K) (x y : Fin n → K) (z : K) (i : Fin n ⊕ Fin n)
    (h : kernelNode β x y (some i) ≠ 0) :
    nodeTerm β x y z (some i) =
      ((∏ k, (kernelNode β x y (some i) - kernelRoot β x y k)) /
        ∏ j ∈ univ.erase (some i), (kernelNode β x y (some i) - kernelNode β x y j)) *
      (kernelNode β x y (some i) / (kernelNode β x y (some i) - z)) := by
  have aux (a b c : K) (hc : c ≠ 0) : a / ((c-z)*b) = a / (c*b) * (c/(c-z)) := by
    simp only [div_eq_mul_inv, mul_inv]
    field_simp
  unfold nodeTerm
  cases i with
  | inl i =>
    rw [prod_univ_erase_some_inl, prod_univ_erase_some_inl]
    simp only [movingNode, kernelNode, sub_zero] at *
    exact aux _ _ _ h
  | inr j =>
    rw [prod_univ_erase_some_inr, prod_univ_erase_some_inr]
    simp only [movingNode, kernelNode, sub_zero] at *
    exact aux _ _ _ h

/-- The sum of the Lagrange summands is one whenever the extra node
avoids all the row and column poles. -/
private theorem nodeTerm_sum {β : K} {x y : Fin n → K}
    (hβ : β ≠ 0) (hx : Function.Injective x) (hy : Function.Injective y)
    (hx0 : ∀ i, x i ≠ 0) (hy0 : ∀ j, y j ≠ 0)
    (hxy : ∀ i j, 1 - β * x i * y j ≠ 0) (z : K)
    (hz : ∀ i, z ≠ kernelNode β x y (some i)) :
    nodeTerm β x y z none + ((∑ i, nodeTerm β x y z (some (.inl i))) +
      ∑ j, nodeTerm β x y z (some (.inr j))) = 1 := by
  have hinj : Function.Injective (movingNode β x y z) := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact (hz j h).elim
    · exact (hz i h.symm).elim
    · exact kernelNode_injective hβ hx hy hx0 hy0 hxy h
  have h := Lagrange.sum_prod_sub_div_prod_sub_eq_one hinj.injOn univ (kernelRoot β x y)
    (by rw [card_univ, card_univ, Fintype.card_option])
  rw [Fintype.sum_option, Fintype.sum_sum_type] at h
  exact h

/-- A coefficient of an inside or outside pole in the kernel notation
of Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed. (1995),
VI (3.5), specialized to a single index. -/
def poleWeight (β : K) (x y : Fin n → K) (i : Fin n) : K :=
  kernelCoeff β x i * ∏ j, (1 - x i * y j) / (1 - β * x i * y j)

/-- The rational split for the interpolated function. After taking out the
constant, the first sum expands in strictly negative powers and the second
in strictly positive powers. -/
private theorem nodeTerm_split {β : K} {x y : Fin n → K}
    (hβ : β ≠ 0) (hx : Function.Injective x) (hy : Function.Injective y)
    (hx0 : ∀ i, x i ≠ 0) (hy0 : ∀ j, y j ≠ 0)
    (hxy : ∀ i j, 1 - β * x i * y j ≠ 0) (z : K)
    (hz : ∀ i, z ≠ kernelNode β x y (some i)) :
    nodeTerm β x y z none =
      1 - (1 - β) * kernelSum β y x +
      (1 - β) * (∑ i, poleWeight β x y i * (x i / (x i - z))) -
      (1 - β) * ∑ j, poleWeight β y x j * (β * y j * z / (1 - β * y j * z)) := by
  have h := nodeTerm_sum hβ hx hy hx0 hy0 hxy z hz
  have ha (i : Fin n) : nodeTerm β x y z (some (.inl i)) =
      (β - 1) * (poleWeight β x y i * (x i / (x i - z))) := by
    rw [nodeTerm_some β x y z (.inl i) (hx0 i), kernelNode_term_inl hβ hx hx0 hy0 hxy, mul_assoc]
    rfl
  have hb (j : Fin n) : nodeTerm β x y z (some (.inr j)) =
      (1 - β) * (poleWeight β y x j +
        poleWeight β y x j * (β * y j * z / (1 - β * y j * z))) := by
    have hn := mul_ne_zero hβ (hy0 j)
    have hz' : z ≠ (β * y j)⁻¹ := hz (.inr j)
    have hv : (β * y j)⁻¹ / ((β * y j)⁻¹ - z) =
        1 + β * y j * z / (1 - β * y j * z) := by
      have he : 1 - β * y j * z ≠ 0 := by
        apply sub_ne_zero.mpr
        intro h'
        exact hz' (by rw [← one_div, eq_div_iff hn, mul_comm, ← h'])
      rw [add_div' _ _ _ he, one_mul, sub_add_cancel, div_eq_div_iff
        (sub_ne_zero.mpr hz'.symm) he]
      rw [mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ hn, one_mul, one_mul]
    rw [nodeTerm_some β x y z (.inr j) (inv_ne_zero hn), kernelNode_term_inr hβ hy hy0 hxy]
    simp only [kernelNode, hv, poleWeight]
    ring
  simp only [ha, hb, ← mul_sum, sum_add_distrib] at h
  change nodeTerm β x y z none = 1 - (1 - β) * (∑ j, poleWeight β y x j) + _ - _
  linear_combination h

/-- The outside kernel sum after changing variables to the column
characters. The other `m` columns each contribute one power of `β`. -/
theorem kernelSum_gMacF {m : ℕ} {β : K} {ξ C : Fin (m + 1) → K}
    (hβ : β ≠ 0) (hc : ∀ j, C j ≠ 0) :
    kernelSum β (fun j => C j / β) ξ = β ^ m * gMacF (m + 1) ξ C β⁻¹ := by
  rw [kernelSum, gMacF, mul_sum]
  apply sum_congr rfl
  intro j _
  have hprod : kernelCoeff β (fun j => C j / β) j =
      β ^ m * ∏ i ∈ univ.erase j, (1 - β⁻¹ * C i / C j) / (1 - C i / C j) := by
    have hcard : (univ.erase j).card = m := by simp
    have hconst : (∏ _i ∈ univ.erase j, β) = β ^ m := by rw [prod_const, hcard]
    rw [kernelCoeff, ← hconst, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    have hn := hc j
    have h₁ : β * (C j / β) - C i / β = C j * (1 - β⁻¹ * C i / C j) := by
      field_simp
    have h₂ : C j / β - C i / β = C j / β * (1 - C i / C j) := by
      field_simp
    rw [h₁, h₂, mul_div_mul_comm, div_div_eq_mul_div, mul_div_cancel_left₀ _ hn]
  have hrow : (∏ i, (1 - C j / β * ξ i) / (1 - β * (C j / β) * ξ i)) =
      ∏ i, (1 - β⁻¹ * (ξ i * C j)) / (1 - ξ i * C j) := by
    apply prod_congr rfl
    intro i _
    rw [mul_div_cancel₀ _ hβ, mul_comm (C j) (ξ i), div_eq_mul_inv]
    ring
  rw [hprod, hrow]
  ring

/-- The product `D` of the even edges. -/
def evenProduct (β : K) (ξ C : Fin n → K) : K :=
  ∏ i, β / (ξ i * C i)

/-- The integrand of (7) multiplied by `W`. After rescaling the auxiliary
variable, the weights on the two sides are `z/ξᵢ` and `1/(Cⱼ z)`. -/
def weightedIntegrand (β : K) (ξ C : Fin n → K) (z : K) : K :=
  (∏ i, ((1 - β * z / ξ i) / (1 - ξ i / z)) *
    ((1 - β / (C i * z)) / (1 - C i * z))) / (1 - β)

/-- The prefactor relating the integrand to the interpolated function
is `D/(1-β)`. The identity holds away from the zero weights and poles. -/
private theorem weightedIntegrand_node {β z : K} {ξ C : Fin n → K}
    (hβ : β ≠ 0) (hx : ∀ i, ξ i ≠ 0) (hc : ∀ j, C j ≠ 0) (hz : z ≠ 0)
    (hzx : ∀ i, z ≠ ξ i) (hzc : ∀ j, z ≠ (C j)⁻¹) :
    weightedIntegrand β ξ C z =
      evenProduct β ξ C * nodeTerm β ξ (fun j => C j / β) z none / (1 - β) := by
  rw [weightedIntegrand, evenProduct, nodeTerm, prod_univ_erase_none,
    Fintype.prod_sum_type, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_div_distrib,
    ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  simp only [movingNode, kernelNode, kernelRoot, mul_div_cancel₀ _ hβ]
  have h₁ : 1 - C i * z ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    exact hzc i (by rw [← one_div, eq_div_iff (hc i), mul_comm, ← h])
  have h₂ : 1 - ξ i / z ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    exact hzx i (by simpa using (eq_div_iff hz).mp h)
  have h₃ := sub_ne_zero.mpr (hzx i)
  have h₄ := sub_ne_zero.mpr (hzc i)
  have h₅ := hc i
  have h₆ := hx i
  rw [div_mul_div_comm, ← mul_div_assoc, div_eq_div_iff (mul_ne_zero h₂ h₁)
    (mul_ne_zero h₃ h₄)]
  field_simp
  ring

/-- A rational function of the auxiliary variable has constant `a` for
the expansion with inside poles `ξ` and outside poles `1/C` if it is `a`
plus pure negative and pure positive geometric tails. The equality is
required at every nonzero argument away from the poles. -/
def HasGeometricSplit (ξ C : Fin n → K) (f : K → K) (a : K) : Prop :=
  ∃ A B : Fin n → K, ∀ z : K, z ≠ 0 → (∀ i, z ≠ ξ i) → (∀ j, z ≠ (C j)⁻¹) →
    f z = a + (∑ i, A i * (ξ i / (ξ i - z))) + ∑ j, B j * (C j * z / (1 - C j * z))

/-- Rational decomposition in equation (7), with `W` multiplied through.
For nonzero distinct row nodes, nonzero distinct column nodes and no
row-column collision, the constant is `D/(1-β) - D β^m gMacF`.
The two remaining sums are simple geometric tails. -/
theorem weightedIntegrand_split {m : ℕ} {β : K} {ξ C : Fin (m + 1) → K}
    (hβ : β ≠ 0) (h1 : β ≠ 1) (hx : Function.Injective ξ) (hC : Function.Injective C)
    (hx0 : ∀ i, ξ i ≠ 0) (hc : ∀ j, C j ≠ 0) (hxc : ∀ i j, 1 - ξ i * C j ≠ 0) :
    HasGeometricSplit ξ C (weightedIntegrand β ξ C)
      (evenProduct β ξ C / (1 - β) - evenProduct β ξ C *
        (β ^ m * gMacF (m + 1) ξ C β⁻¹)) := by
  let y := fun j => C j / β
  have hy : Function.Injective y := by
    intro i j he
    exact hC (by simpa [y, hβ] using he)
  have hy0 (j) : y j ≠ 0 := div_ne_zero (hc j) hβ
  have hyc (j) : β * y j = C j := mul_div_cancel₀ _ hβ
  have hxy (i j) : 1 - β * ξ i * y j ≠ 0 := by
    rw [mul_comm β, mul_assoc, hyc]
    exact hxc i j
  refine ⟨fun i => evenProduct β ξ C * poleWeight β ξ y i,
    fun j => -evenProduct β ξ C * poleWeight β y ξ j, ?_⟩
  intro z hz hzx hzc
  have hn : ∀ i, z ≠ kernelNode β ξ y (some i) := by
    rintro (i | j)
    · exact hzx i
    · simpa only [kernelNode, hyc] using hzc j
  rw [weightedIntegrand_node hβ hx0 hc hz hzx hzc,
    nodeTerm_split hβ hx hy hx0 hy0 hxy z hn]
  have hs : kernelSum β y ξ = β ^ m * gMacF (m + 1) ξ C β⁻¹ := kernelSum_gMacF hβ hc
  simp only [hyc, hs, mul_assoc, ← mul_sum]
  have he : 1 - β ≠ 0 := sub_ne_zero.mpr h1.symm
  field_simp
  ring

section Physical

open SymFun YoungDiagram Hook21Mac StanleySmooth.MacAux

variable {μ lam : YoungDiagram} {m k : ℕ} (hn : (KTT.stripCols μ lam).card = m + 1)

local notation "c" => compCol μ lam hn
local notation "ξ" => zetaRowQ μ lam hn
local notation "C" => zetaColQ μ lam hn

/-- Distinct physical columns give distinct row nodes and distinct column
nodes. Their powers of `q` already distinguish them. -/
theorem physical_injective : Function.Injective ξ ∧ Function.Injective C := by
  constructor
  · intro i j h
    have he := (qtMono_inj (a := (c i : ℤ) + 1) («c» := (c j : ℤ) + 1)
      (b := -(firstRow μ lam hn i + 1)) (d := -(firstRow μ lam hn j + 1)) h).1
    exact (compCol_strictMono μ lam hn).injective (by omega)
  · intro i j h
    have he := (qtMono_inj (a := -(c i : ℤ)) («c» := -(c j : ℤ))
      (b := lastRow μ lam hn i + 1) (d := lastRow μ lam hn j + 1) h).1
    exact (compCol_strictMono μ lam hn).injective (by omega)

/-- No inside pole coincides with an outside pole. In the lower triangle
the `q`-exponent is positive and in the upper triangle the `t`-exponent
is negative. -/
theorem physical_poles (hs : KTT.IsVerticalStrip μ lam) (i j : Fin (m + 1)) :
    1 - ξ i * C j ≠ 0 := by
  rw [row_mul_col hn]
  intro h
  have he : qtMono ((c i : ℤ) + 1 - c j)
      ((lam.colLen (c j) : ℤ) - μ.colLen (c i) - 1) = qtMono 0 0 := by
    simpa [qtMono] using (sub_eq_zero.mp h).symm
  obtain ⟨ha, hb⟩ := qtMono_inj he
  rcases le_or_gt j i with hji | hij
  · have := (compCol_strictMono μ lam hn).monotone hji
    omega
  · have := ee_le_ff hn hs hij
    omega

/-- The even edge of the full path has reciprocal character `t^h`, where
`h` is the height of the strip component. -/
theorem even_character (i : Fin (m + 1)) :
    (macQ / macT) / (ξ i * C i) = (macT ^ (lam.colLen (c i) - μ.colLen (c i)))⁻¹ := by
  have he := ff_lt_ee hn i
  rw [row_mul_col hn, show (c i : ℤ) + 1 - c i = 1 by omega, zpow_one,
    show (lam.colLen (c i) : ℤ) - μ.colLen (c i) - 1 =
      ((lam.colLen (c i) - μ.colLen (c i) : ℕ) : ℤ) - 1 by omega,
    zpow_sub₀ macT_ne_zero, zpow_one, zpow_natCast]
  have := macQ_ne_zero
  have := macT_ne_zero
  field_simp

/-- The product of the even edge labels is `t^(-(k+2))` since the
diagonal `ξᵢ Cᵢ` is `q t^(hᵢ-1)` and the heights sum to the strip size. -/
theorem physical_evenProduct (hL : LShaped μ lam k) :
    evenProduct (macQ / macT) ξ C = (macT ^ (k + 2))⁻¹ := by
  unfold evenProduct
  simp_rw [even_character hn]
  rw [prod_inv_distrib, ← prod_stripCols hn (fun j => macT ^ (lam.colLen j - μ.colLen j)),
    prod_pow_eq_pow_sum, ← KTT.card_skew_eq_sum,
    card_sdiff_of_subset (cells_subset_iff.mpr hL.1.1)]
  have hs := hL.2.1
  unfold YoungDiagram.size at hs
  rw [hs, Nat.add_sub_cancel_left]

/-- The parameter `q/t` is distinct from one in the rational function field. -/
theorem beta_ne_one : macQ / macT ≠ 1 := by
  intro h
  have he : qtMono 1 0 = qtMono 0 1 := by
    simpa [qtMono] using (div_eq_one_iff_eq macT_ne_zero).mp h
  exact one_ne_zero (qtMono_inj he).1

/-- Equation (7) at the physical hook dictionary. The denominator `W`
is still multiplied through. The second term gives the residue in (2). -/
theorem physical_integrand_split (hL : LShaped μ lam k) :
    HasGeometricSplit ξ C (weightedIntegrand (macQ / macT) ξ C)
      ((macT ^ (k + 2))⁻¹ / (1 - macQ / macT) -
        (macT ^ (k + 2))⁻¹ * ((macT / macQ)⁻¹ ^ m * gMacF (m + 1) ξ C (macT / macQ))) := by
  have hx (i) : ξ i ≠ 0 := mul_ne_zero (zpow_ne_zero _ macQ_ne_zero)
    (zpow_ne_zero _ macT_ne_zero)
  have hc (j) : C j ≠ 0 := mul_ne_zero (zpow_ne_zero _ macQ_ne_zero)
    (zpow_ne_zero _ macT_ne_zero)
  obtain ⟨hi, hj⟩ := physical_injective hn
  have h := weightedIntegrand_split (div_ne_zero macQ_ne_zero macT_ne_zero) beta_ne_one
    hi hj hx hc (physical_poles hn hL.1)
  simpa only [physical_evenProduct hn hL, inv_div] using h

/-- The rational expression obtained by including the even-edge subtraction,
pivot correction, and final difference in the integrand of (7). -/
def correctedIntegrand (k : ℕ) (z : QQt) : QQt :=
  (1 - ξ (Fin.last m) * C 0) / edgeDenominator hn *
    (weightedIntegrand (macQ / macT) ξ C z - (macT ^ (k + 2))⁻¹ / (1 - macQ / macT) +
      (1 - (macT ^ (k + 2))⁻¹) / (macQ * macT ^ (k + 1) - 1))

/-- The constant of the corrected rational split is the very same
`pathSeries` used by `PMacF_eq_pathSeries`. Identifying this split with
the sum on the projected lattice requires a compatible series expansion. -/
theorem pathSeries_split (hL : LShaped μ lam k) :
    HasGeometricSplit ξ C (correctedIntegrand hn k) (pathSeries hn k) := by
  obtain ⟨A, B, h⟩ := physical_integrand_split hn hL
  let scale := (1 - ξ (Fin.last m) * C 0) / edgeDenominator hn
  refine ⟨fun i => scale * A i, fun j => scale * B j, ?_⟩
  intro z hz hzx hzc
  rw [correctedIntegrand, h z hz hzx hzc, pathSeries]
  simp only [scale, mul_assoc, ← mul_sum]
  ring

end Physical

end UnionCorr.Zeta.HookFan
