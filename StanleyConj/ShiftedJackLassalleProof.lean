import StanleyConj.ShiftedJackInterpolation
import StanleyConj.MacExtraVanishing
import StanleyConj.JackLimitMain

/-!
# Lassalle's theorem on the shift of a symmetric function

Let `P` be the Jack family over `ℚ(α)`. We prove `HasShiftPolynomial P`: for a homogeneous
symmetric function `f` of degree `d` and any `N ≥ d` with `N > 0`, there is a symmetric
polynomial `g` over `ℚ(α)` in `N` variables, of degree at most `d`, whose part of degree `d` is
`f` in `N` variables and whose value at `node N κ` is `shift P f κ` for every partition `κ` with
at most `N` rows.

**Source.** M. Lassalle, *A positivity conjecture for Jack polynomials*, Math. Res. Lett. 15
(2008), 661–681, [arXiv:math/0703487v2](https://arxiv.org/pdf/math/0703487v2#page=7), §3,
unnumbered Theorem after (3.1), p. 7. Lassalle derives it from two published identities for the
generalized binomial coefficients, (2.3) and (2.4), and leaves a direct proof outside the paper.
The proof here is ours. It takes a limit of the integral shifted Macdonald functions `J#_μ`. Their
part of top degree is computed in `KnopTopPart.shiftedMacJ_top_holds` from results of F. Knop,
*Symmetric and non-symmetric quantum Capelli polynomials*, arXiv:q-alg/9603028v1. The proof uses no
admitted result.

## Notation

`JackLimit.ι` embeds `ℚ(q,t)` in `L = ℚ(α)((ε))` by `q ↦ 1 + α ε` and `t ↦ 1 + ε`. An element of
`L` is integral if it has no negative powers of `ε`. Its residue is then its value at `ε = 0`.
The scalar `s_d = ((-1)^d α^d ε^{2d})⁻¹` is `scaleL d`.

## Proof

1. **Uniqueness of interpolation (`eq_zero_of_eval_node`).** A symmetric polynomial in `N`
   variables of degree at most `d` is zero if it vanishes at `node N κ` for every partition `κ`
   with `|κ| ≤ d`. The proof is by induction on `N` and `d`, as for the Macdonald nodes in
   `ShiftedMacExistence.lean`.
2. **The values of `J#_μ` in the limit (`shiftedMacJ_eval_limit`).** Write `p°₁` for the first
   shifted power sum. The product of `J#_μ` with the function of the one-box partition gives
   `(p°₁(q^κ) - p°₁(q^μ)) J#_μ(q^κ) = Σ_τ (c_μ ψ'_{τ/μ} / c_τ) J#_τ(q^κ)`,
   where `τ` runs over the partitions obtained from `μ` by adding a box. In the limit this becomes
   the identity for Jack polynomials given by Lassalle's Proposition 1 (i) with `r = 1` and the
   vertical Pieri rule. Induction on `|κ| - |μ|` shows that `s_{|μ|} J#_μ(q^κ)` is integral, with
   residue `shiftedJ P μ κ`.
3. **The interpolating polynomial for `J_μ` (`exists_shiftPoly_jackJ`).** Let `|μ| = d ≤ N`. Write
   `J#_μ` as a polynomial in `N` variables, substitute `Y_i = t^{1-N}(1 + α ε y_i)` and multiply
   by `s_d`. The coefficients of the result in the power-sum products of degree at most `d` solve
   a square linear system given by its values at the Macdonald nodes. The system is integral, and
   by step 1 the residue of its determinant is nonzero. Cramer's rule shows that the coefficients
   are integral. Their residues define the required polynomial. Its top part is `J_μ` by
   `KnopTopPart.shiftedMacJ_top_holds`, and its values are those of step 2.
4. **Linearity (`hasShiftPolynomial_holds`).** Expand `f` in the integral Jack polynomials of
   degree `d` and add the polynomials of step 3.
-/

open SymFun MvPolynomial MacCongruence JackLimit

open scoped Classical

noncomputable section

namespace ShiftedJack
namespace LassalleProof

local notation "K" => RatFunc ℚ
local notation "α" => jackAlpha
local notation "L" => JackLimit.L

/-! ## The partition with one box, and multiplication by `p₁` -/

/-- The partition `(1)`, with one box. -/
private def oneBox : YoungDiagram := YoungDiagram.rect 1 1

/-- The only cell of the one-box partition is `(0, 0)`. -/
private theorem oneBox_cells : oneBox.cells = {(0, 0)} := by
  ext ⟨i, j⟩
  simp only [oneBox, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.rowLen_rect, Finset.mem_singleton, Prod.mk.injEq]
  split_ifs <;> omega

/-- The one-box partition has size one. -/
private theorem oneBox_size : oneBox.size = 1 := by
  rw [YoungDiagram.size, oneBox_cells, Finset.card_singleton]

/-- The one-box partition has one row. -/
private theorem oneBox_length : oneBox.length = 1 := by
  have h1 : (0, 0) ∈ oneBox := by rw [← YoungDiagram.mem_cells, oneBox_cells]; simp
  have h2 : (1, 0) ∉ oneBox := by rw [← YoungDiagram.mem_cells, oneBox_cells]; simp
  have hlt := YoungDiagram.mem_iff_lt_colLen.mp h1
  have hge := mt YoungDiagram.mem_iff_lt_colLen.mpr h2
  unfold YoungDiagram.length
  omega

/-- The row of the one-box partition has length one. -/
private theorem oneBox_rowLen_zero : oneBox.rowLen 0 = 1 := by
  simp [oneBox, YoungDiagram.rowLen_rect]

/-- The one-box partition is its own transpose. -/
private theorem oneBox_transpose : oneBox.transpose = oneBox := by
  ext ⟨i, j⟩
  change (i, j) ∈ oneBox.transpose ↔ (i, j) ∈ oneBox
  rw [YoungDiagram.mem_transpose, ← YoungDiagram.mem_cells, ← YoungDiagram.mem_cells,
    oneBox_cells, Finset.mem_singleton, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
  tauto

/-- The cell of the one-box partition has arm zero. -/
private theorem oneBox_arm : oneBox.arm (0, 0) = 0 := by
  simp [YoungDiagram.arm, oneBox_rowLen_zero]

/-- The cell of the one-box partition has leg zero. -/
private theorem oneBox_leg : oneBox.leg (0, 0) = 0 := by
  simp [YoungDiagram.leg, show oneBox.colLen 0 = 1 from oneBox_length]

/-- For the one-box partition, the factor `u_λ = (-1)^{|λ|} q^{n(λ')} t^{-2n(λ)}` is `-1`. -/
private theorem uFactor_oneBox : uFactor oneBox = -1 := by
  have hn : nPart oneBox = 0 := by
    simp [nPart, oneBox_length]
  rw [uFactor, oneBox_size, oneBox_transpose, hn]
  simp

/-- The norm of the integral Macdonald polynomial of one box is `(1 - q)(1 - t)`. -/
private theorem macNorm_oneBox : macNorm macQ macT oneBox = (1 - macQ) * (1 - macT) := by
  simp [macNorm, oneBox_cells, macUpper, macLower, oneBox_arm, oneBox_leg]

/-- For the one-box partition, the product `c_λ` of the lower hook factors is `1 - t`. -/
private theorem macC_oneBox : macC macQ macT oneBox = 1 - macT := by
  simp [macC, oneBox_cells, macLower, oneBox_arm, oneBox_leg]

/-- The value of `p°₁` at the one-box partition is `q - 1`. -/
private theorem shiftedPowerSumAt_oneBox_one : shiftedPowerSumAt oneBox 1 = macQ - 1 := by
  simp [shiftedPowerSumAt, oneBox_length, oneBox_rowLen_zero]

/-- The value of `p°₁` at the empty partition is zero. -/
private theorem shiftedPowerSumAt_bot_one : shiftedPowerSumAt (⊥ : YoungDiagram) 1 = 0 := by
  have hlen : (⊥ : YoungDiagram).length = 0 := by
    have := YoungDiagram.length_le_size (⊥ : YoungDiagram)
    have h0 : (⊥ : YoungDiagram).size = 0 := rfl
    omega
  simp [shiftedPowerSumAt, hlen]

/-- A partition of size at most one is empty or has one box. -/
private theorem eq_bot_or_oneBox_of_size_le_one {lam : YoungDiagram} (h : lam.size ≤ 1) :
    lam = ⊥ ∨ lam = oneBox := by
  rcases Nat.eq_zero_or_pos lam.size with h0 | hpos
  · left
    exact YoungDiagram.ext (Finset.card_eq_zero.mp h0)
  · right
    have h1 : lam.size = 1 := by omega
    have h00 : (0, 0) ∈ lam := by
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [← YoungDiagram.size]; omega : 0 < lam.cells.card)
      exact lam.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.zero_le c.1, Nat.zero_le c.2⟩)
        ((YoungDiagram.mem_cells _).mp hc)
    have hsub : oneBox.cells ⊆ lam.cells := by
      rw [oneBox_cells]
      intro c hc
      rw [Finset.mem_singleton.mp hc, YoungDiagram.mem_cells]
      exact h00
    exact YoungDiagram.ext (Finset.eq_of_subset_of_card_le hsub (by rw [← YoungDiagram.size,
      ← YoungDiagram.size, oneBox_size, h1])).symm

/-- Appending one part of size `1` multiplies `z_ρ` by `ρ(1) + 1`. -/
private theorem zee_add_single_one (ρ : PowType) :
    (ρ + Finsupp.single 1 1).zee = ρ.zee * (ρ 1 + 1) := by
  let ρ' : PowType := ρ + Finsupp.single 1 1
  have hpart : ∀ k : ℕ+,
      (k : ℕ) ^ ρ' k * (ρ' k).factorial =
      ((k : ℕ) ^ ρ k * (ρ k).factorial) * (if k = 1 then ρ 1 + 1 else 1) := by
    intro k
    by_cases hk : k = 1
    · subst hk
      have h1 : ρ' 1 = ρ 1 + 1 := by simp [ρ']
      rw [h1]
      simp [Nat.factorial_succ, mul_comm]
    · have hk' : ρ' k = ρ k := by simp [ρ', Finsupp.single_eq_of_ne hk]
      rw [hk']
      simp only [hk, ↓reduceIte, mul_one]
  unfold PowType.zee
  let s : Finset ℕ+ := ρ.support ∪ {1}
  have hs1 : ρ'.support ⊆ s := by
    intro k hk
    rcases Finset.mem_union.mp (Finsupp.support_add hk) with h | h
    · exact Finset.mem_union_left _ h
    · rw [Finsupp.mem_support_iff] at h
      have hk1 : k = 1 := by
        by_contra hne
        exact h (Finsupp.single_eq_of_ne hne)
      exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hk1)
  have hs2 : ρ.support ⊆ s := Finset.subset_union_left
  change ρ'.prod _ = _
  rw [Finsupp.prod_of_support_subset _ hs1 _ (fun _ _ => by simp),
    Finsupp.prod_of_support_subset _ hs2 _ (fun _ _ => by simp)]
  simp_rw [hpart]
  have h1s : (1 : ℕ+) ∈ s := Finset.mem_union_right _ (Finset.mem_singleton_self 1)
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' s (1 : ℕ+)]
  simp only [h1s, ↓reduceIte]

/-- Appending one part of size `1` increases the number of parts by one. -/
private theorem length_add_single_one (ρ : PowType) :
    (ρ + Finsupp.single 1 1).length = ρ.length + 1 := by
  unfold PowType.length
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)]

/-- Multiplying a product of power sums by `p₁` appends one part of size `1`. -/
private theorem pMon_mul_p_one {F : Type*} [Field F] (ρ : PowType) :
    (pMon ρ : SymFun F) * p 1 = pMon (ρ + Finsupp.single 1 1) := by
  simp [pMon, p, X]

/-- The first elementary symmetric function is `p₁`. -/
private theorem eFun_one_eq_p_one {F : Type*} [Field F] : (eFun 1 : SymFun F) = p 1 := by
  rw [eFun_eq one_ne_zero]
  have hflt : (Finset.HasAntidiagonal.antidiagonal (1 : ℕ)).filter
      (fun a : ℕ × ℕ => a.1 < 1) = {(0, 1)} := by decide
  rw [hflt]
  norm_num [eFun_zero, pNat, p]

/-- Multiplying a homogeneous symmetric function of degree `d` by `p₁` multiplies its shift at `κ`
by `|κ| - d` if `|κ| ≥ d`, and both sides are zero otherwise. This is Lassalle,
arXiv:math/0703487v2, Proposition 1 (i), p. 8, for `r = 1`. -/
private theorem shift_mul_p_one (P : YoungDiagram → SymFun K) {d : ℕ} {f : SymFun K}
    (hf : SymFun.IsHomogeneous f d) (κ : YoungDiagram) :
    shift P (f * p 1) κ = ((κ.size - d : ℕ) : K) * shift P f κ := by
  have hmon : ∀ ρ : PowType,
      shift P (pMon ρ * p 1) κ = ((κ.size - ρ.size : ℕ) : K) * shift P (pMon ρ) κ := by
    intro ρ
    rw [pMon_mul_p_one, shift_pMon, shift_pMon]
    simp only [Pi.smul_apply, smul_eq_mul, characterScale, character, PowType.size_add,
      PowType.size_single, PNat.val_ofNat, mul_one, length_add_single_one, zee_add_single_one,
      Finsupp.add_apply, Finsupp.single_eq_same]
    by_cases hd : ρ.size + 1 ≤ κ.size
    · let r := κ.size - (ρ.size + 1)
      have he : κ.size - ρ.size = r + 1 := by unfold r; omega
      have hc : ((r + 1 + ρ 1).choose (ρ 1 + 1) : K) * ((ρ 1 : K) + 1) =
          ((r + 1 + ρ 1).choose (ρ 1) : K) * ((r : K) + 1) := by
        have H := Nat.choose_succ_right_eq (r + 1 + ρ 1) (ρ 1)
        rw [Nat.add_sub_cancel] at H
        exact_mod_cast H
      have ha : α ≠ 0 := RatFunc.X_ne_zero
      have hd0 : ρ.size ≤ κ.size := by omega
      simp only [hd, hd0, ↓reduceIte]
      rw [he, ← add_assoc]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      have hq : κ.size - (ρ.size + 1) + ρ 1 + 1 = r + 1 + ρ 1 := by unfold r; omega
      rw [hq, add_assoc ρ, ← Finsupp.single_add, Nat.add_comm 1 (κ.size - (ρ.size + 1))]
      field_simp
      linear_combination (ρ.zee : K) *
        coeff (ρ + Finsupp.single 1 (κ.size - (ρ.size + 1) + 1)) (jackJ α P κ) * hc
    · simp only [hd, ↓reduceIte, Nat.sub_eq_zero_of_le (by omega : κ.size ≤ ρ.size)]
      simp
  have hsum : f = ∑ ρ ∈ f.support, coeff ρ f • (pMon ρ : SymFun K) := by
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pMon, ← map_smul, smul_eq_mul, mul_one]
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [smul_mul_assoc, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, hmon ρ,
    size_of_mem hf hρ, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-! ## Uniqueness of interpolation at the Jack nodes -/

/-- The point of `ℚ(α)^n` with coordinates `a_i + α⁻¹ (n - 1 - i)`, for `a : Fin n → ℕ`. If `a` is a
partition, this is `node n a`. -/
private def jackPoint (n : ℕ) (a : Fin n → ℕ) (i : Fin n) : K :=
  (a i : K) + α⁻¹ * ((n - 1 - i.val : ℕ) : K)

/-- The coordinates of `jackPoint n a` are nonzero if every `a i` is positive. -/
private theorem jackPoint_ne_zero {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) (i : Fin n) :
    jackPoint n a i ≠ 0 := by
  have hlin : (a i : K) * α + ((n - 1 - i.val : ℕ) : K) ≠ 0 :=
    JackLimit.natLinForm_ne_zero (Or.inl (ha i).ne')
  have hα : α ≠ 0 := RatFunc.X_ne_zero
  intro h
  apply hlin
  have h' : α * jackPoint n a i = 0 := by rw [h, mul_zero]
  unfold jackPoint at h'
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hα, one_mul, mul_comm α] at h'
  exact h'

/-- A weakly decreasing sequence remains weakly decreasing if a zero is appended. -/
private theorem antitone_snoc_zero {n : ℕ} {b : Fin n → ℕ} (hb : Antitone b) :
    Antitone (Fin.snoc b 0 : Fin (n + 1) → ℕ) := by
  intro i j
  refine Fin.lastCases (fun _ => by simp) (fun j' => ?_) j
  refine Fin.lastCases (fun h => absurd h (not_le.mpr (Fin.castSucc_lt_last j')))
    (fun i' h => ?_) i
  simpa [Fin.snoc_castSucc] using hb (Fin.castSucc_le_castSucc_iff.mp h)

/-- Extend a permutation of `Fin n` to `Fin (n + 1)` fixing `Fin.last n`. -/
private def permSnoc {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun k => (e k).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun k => (e.symm k).castSucc)
  left_inv i := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp
    · simp
  right_inv i := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp
    · simp

/-- **Uniqueness of interpolation.** A symmetric polynomial in `n` variables over `ℚ(α)` of total
degree at most `d` that vanishes at `jackPoint n a` for every weakly decreasing `a : Fin n → ℕ`
with `∑ i, a i ≤ d` is zero.

Set the last variable to zero. By induction on `n` the result is zero, so by symmetry every
variable divides the polynomial. The quotient by the product of the variables, translated by one,
satisfies the same hypotheses in degree `d - n`, and induction on `d` applies. -/
theorem eq_zero_of_eval_jackPoint :
    ∀ (n d : ℕ) (G : NodePoly n), G.IsSymmetric → G.totalDegree ≤ d →
      (∀ a : Fin n → ℕ, Antitone a → ∑ i, a i ≤ d → eval (jackPoint n a) G = 0) →
        G = 0 := by
  intro n
  induction n with
  | zero =>
    intro d G _ _ h
    have h0 := h (fun i => i.elim0) (fun i => i.elim0) (by simp)
    rw [eq_C_of_isEmpty G, eval_C] at h0
    rw [eq_C_of_isEmpty G, h0, C_0]
  | succ n ih =>
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
      intro G hsym hdeg hvan
      -- Substitute `x_{i.castSucc} ↦ z_i + α⁻¹` and `x_{Fin.last n} ↦ 0`
      let ψ : Fin (n + 1) → NodePoly n :=
        Fin.snoc (fun i : Fin n => X i + C α⁻¹) 0
      have hψsym : (aeval ψ G).IsSymmetric := by
        refine ShiftedInterp.isSymmetric_aeval ψ
          (fun e => ⟨permSnoc e, fun i => ?_⟩) hsym
        refine Fin.lastCases ?_ (fun k => ?_) i
        · simp [ψ, permSnoc]
        · simp [ψ, permSnoc]
      have hψdeg : (aeval ψ G).totalDegree ≤ d := by
        refine (ShiftedInterp.totalDegree_aeval_le ψ (fun i => ?_) G).trans hdeg
        refine Fin.lastCases ?_ (fun k => ?_) i
        · simp [ψ]
        · simp only [ψ, Fin.snoc_castSucc]
          simpa using ShiftedInterp.totalDegree_affine_le (1 : K) α⁻¹ k
      have hψvan : ∀ b : Fin n → ℕ, Antitone b → ∑ i, b i ≤ d →
          eval (jackPoint n b) (aeval ψ G) = 0 := by
        intro b hb hbd
        rw [ShiftedInterp.eval_aeval_poly]
        have hpt : (fun i => eval (jackPoint n b) (ψ i)) =
            jackPoint (n + 1) (Fin.snoc b 0 : Fin (n + 1) → ℕ) := by
          funext i
          refine Fin.lastCases ?_ (fun k => ?_) i
          · simp [ψ, jackPoint]
          · simp only [ψ, Fin.snoc_castSucc, map_add, eval_X, eval_C, jackPoint,
              Fin.val_castSucc]
            have hsub : n - k.val = (n - 1 - k.val) + 1 := by omega
            rw [Nat.add_sub_cancel, hsub, Nat.cast_add, Nat.cast_one]
            ring
        rw [hpt]
        exact hvan _ (antitone_snoc_zero hb) (by
          rw [Fin.sum_univ_castSucc]
          simpa [Fin.snoc_castSucc, Fin.snoc_last] using hbd)
      have hψ0 : aeval ψ G = 0 := ih d _ hψsym hψdeg hψvan
      -- Shift back by `-α⁻¹` to get `aeval (Fin.snoc X 0) G = 0`, then rotate to `Fin.cons 0 X`
      have hres : aeval (Fin.cons 0 X : Fin (n + 1) → NodePoly n) G = 0 := by
        let e : Equiv.Perm (Fin (n + 1)) := (finRotate (n + 1)).symm
        have h1 : aeval (Fin.snoc X 0 : Fin (n + 1) → NodePoly n) G = 0 := by
          have heq : aeval (Fin.snoc X 0 : Fin (n + 1) → NodePoly n) G =
              aeval (fun k : Fin n => X k - C α⁻¹) (aeval ψ G) := by
            rw [ShiftedInterp.aeval_aeval_poly]
            refine congrArg (fun f => aeval f G) (funext fun i => ?_)
            refine Fin.lastCases ?_ (fun k => ?_) i
            · simp [ψ]
            · simp [ψ]
          rw [heq, hψ0, map_zero]
        have h2 : aeval (Fin.cons 0 X : Fin (n + 1) → NodePoly n) G =
            aeval (Fin.snoc X 0 : Fin (n + 1) → NodePoly n) (rename e G) := by
          rw [aeval_rename]
          refine congrArg (fun f => aeval f G) (funext fun i => ?_)
          refine Fin.cases ?_ (fun k => ?_) i
          · have he0 : e 0 = Fin.last n := by
              apply (finRotate (n + 1)).injective
              simp [e]
            simp [he0]
          · have hek : e k.succ = k.castSucc := by
              apply (finRotate (n + 1)).injective
              simp [e]
            simp [hek]
        rw [h2, hsym e, h1]
      have hX0 : X 0 ∣ G := ShiftedInterp.X_zero_dvd_of_aeval_cons_zero hres
      have hXi : ∀ i, X i ∣ G := by
        intro i
        have := map_dvd (rename (Equiv.swap 0 i)) hX0
        rwa [rename_X, Equiv.swap_apply_left, hsym] at this
      have hsupp : ∀ m ∈ G.support, ∀ i, m i ≠ 0 := by
        intro m hm i hmi
        obtain ⟨r, hr⟩ := hXi i
        rw [mem_support_iff, hr, coeff_X_mul'] at hm
        split_ifs at hm with h1
        · exact (Finsupp.mem_support_iff.mp h1) hmi
        · exact hm rfl
      -- Factor out `x_0 ⋯ x_n`
      let G1 := G.divMonomial (ShiftedInterp.onesVec (n + 1))
      have hGM : G = monomial (ShiftedInterp.onesVec (n + 1)) 1 * G1 :=
        ShiftedInterp.eq_monomial_mul_divMonomial hsupp
      have hMne : (monomial (ShiftedInterp.onesVec (n + 1)) (1 : K)) ≠ 0 := by
        rw [Ne, monomial_eq_zero]
        exact one_ne_zero
      have hG1sym : G1.IsSymmetric := by
        intro e
        apply mul_left_cancel₀ hMne
        have := hsym e
        conv_rhs => rw [← hGM]
        conv_rhs => rw [← this, hGM, map_mul, ShiftedInterp.rename_monomial_onesVec]
      have hG1deg : ∀ m ∈ G1.support, m.sum (fun _ e => e) + (n + 1) ≤ d := by
        intro m hm
        have hm' : ShiftedInterp.onesVec (n + 1) + m ∈ G.support := by
          rw [mem_support_iff] at hm ⊢
          rwa [coeff_divMonomial] at hm
        have := (le_totalDegree hm').trans hdeg
        rw [ShiftedInterp.sum_onesVec_add] at this
        omega
      have hG10 : G1 = 0 := by
        by_cases hdn : d < n + 1
        · rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
          intro m hm
          have := hG1deg m hm
          omega
        · have hG2sym := ShiftedInterp.isSymmetric_affineSubst (n + 1) (1 : K) 1 hG1sym
          have hG2deg : (ShiftedInterp.affineSubst (n + 1) (1 : K) 1 G1).totalDegree ≤
              d - (n + 1) := by
            refine (ShiftedInterp.totalDegree_affineSubst_le _ _ _ _).trans ?_
            unfold totalDegree
            refine Finset.sup_le fun m hm => ?_
            have := hG1deg m hm
            omega
          have hG2van : ∀ b : Fin (n + 1) → ℕ, Antitone b → ∑ i, b i ≤ d - (n + 1) →
              eval (jackPoint (n + 1) b) (ShiftedInterp.affineSubst (n + 1) (1 : K) 1 G1) = 0 := by
            intro b hb hbd
            rw [ShiftedInterp.eval_affineSubst]
            have hva := hvan (fun i => b i + 1)
              (fun i j hij => Nat.add_le_add_right (hb hij) 1)
              (by rw [Finset.sum_add_distrib]; simp; omega)
            rw [hGM, map_mul, eval_monomial, one_mul] at hva
            have hfun : (fun i => (1 : K) * jackPoint (n + 1) b i + 1) =
                jackPoint (n + 1) (fun i => b i + 1) := by
              funext i
              simp only [jackPoint, Nat.cast_add, Nat.cast_one]
              ring
            rw [hfun]
            refine (mul_eq_zero.mp hva).resolve_left ?_
            rw [Finsupp.prod]
            refine Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ?_
            exact jackPoint_ne_zero (fun j => Nat.succ_pos (b j)) i
          exact ShiftedInterp.eq_zero_of_affineSubst_eq_zero one_ne_zero
            (ihd (d - (n + 1)) (by omega) _ hG2sym hG2deg hG2van)
      rw [hGM, hG10, mul_zero]

/-- A symmetric polynomial of total degree at most `d` that vanishes at `node N κ` for every
partition `κ` with `|κ| ≤ d` is zero. This is `eq_zero_of_eval_jackPoint` for partitions. -/
theorem eq_zero_of_eval_node {N d : ℕ} {G : NodePoly N}
    (hsym : G.IsSymmetric) (hdeg : G.totalDegree ≤ d)
    (hvan : ∀ κ : YoungDiagram, κ.size ≤ d → eval (node N κ) G = 0) : G = 0 := by
  refine eq_zero_of_eval_jackPoint N d G hsym hdeg fun a ha had => ?_
  let b : ℕ → ℕ := fun i => if h : i < N then a ⟨i, h⟩ else 0
  have hb : Antitone b := by
    intro i i' hii'
    simp only [b]
    split_ifs with h1 h2
    · exact ha (Fin.mk_le_mk.mpr hii')
    · omega
    · exact Nat.zero_le _
    · exact le_rfl
  let κ := ShiftedInterp.ydOfAntitone b hb N
  have hκsize : κ.size ≤ d := by
    rw [ShiftedInterp.size_ydOfAntitone, ← Fin.sum_univ_eq_sum_range]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) had
    simp [b]
  have hnode : node N κ = jackPoint N a := by
    funext i
    simp only [node, jackPoint, κ, ShiftedInterp.rowLen_ydOfAntitone i.isLt, b, i.isLt, ↓reduceDIte]
  rw [← hnode]
  exact hvan κ hκsize

/-! ## The one-box product, and the values of `J#_μ` in the limit -/

/-- The difference of two shifted symmetric functions of degree at most `d` has degree at most `d`. -/
private theorem degLE_sub {f g : SymFun QQt} {d : ℕ} (hf : DegLE f d) (hg : DegLE g d) :
    DegLE (f - g) d := by
  intro ρ hρ
  rw [coeff_sub] at hρ
  by_cases h1 : coeff ρ f = 0
  · rw [h1, zero_sub, neg_ne_zero] at hρ
    exact hg ρ hρ
  · exact hf ρ h1

/-- Evaluating the variable `p°₁` at `q^λ` gives `shiftedPowerSumAt λ 1`. -/
private theorem shiftedEval_X_one (lam : YoungDiagram) :
    shiftedEval lam (X 1 : SymFun QQt) = shiftedPowerSumAt lam 1 :=
  aeval_X _ _

/-- For the partition with one box, `J# = (1 - t) p°₁`. -/
private theorem shiftedMacJ_oneBox {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js) :
    Js oneBox = (1 - macT) • (X 1 : SymFun QQt) := by
  apply sub_eq_zero.mp
  refine eq_zero_of_shiftedEval_eq_zero (d := 1) ?_ fun lam hlam => ?_
  · have h1 : DegLE (Js oneBox) 1 := oneBox_size ▸ hJs.deg oneBox
    have h2 : DegLE ((1 - macT) • (X 1 : SymFun QQt)) 1 := by
      rw [smul_eq_C_mul]
      simpa using ShiftedInterp.degLE_mul (ShiftedInterp.degLE_C (1 - macT))
        (ShiftedInterp.degLE_X 1)
    exact degLE_sub h1 h2
  · rw [map_sub, map_smul, shiftedEval_X_one, smul_eq_mul, sub_eq_zero]
    rcases eq_bot_or_oneBox_of_size_le_one hlam with rfl | rfl
    · have hne : (⊥ : YoungDiagram) ≠ oneBox := by
        intro h
        have := congrArg YoungDiagram.size h
        have hbot : (⊥ : YoungDiagram).size = 0 := rfl
        rw [hbot, oneBox_size] at this
        exact Nat.zero_ne_one this
      have hle : (⊥ : YoungDiagram).size ≤ oneBox.size := by
        rw [oneBox_size]; exact Nat.zero_le 1
      rw [hJs.vanish oneBox ⊥ hne hle, shiftedPowerSumAt_bot_one, mul_zero]
    · rw [hJs.diag, uFactor_oneBox, macNorm_oneBox, shiftedPowerSumAt_oneBox_one]
      ring

/-- The Macdonald polynomial of the partition with one box is `e₁`. -/
private theorem macP_oneBox {Q : YoungDiagram → SymFun QQt} (hQ : IsMacdonaldP macQ macT Q) :
    Q oneBox = eFun 1 := by
  have h1 : SymFun.IsHomogeneous (Q oneBox) 1 := oneBox_size ▸ hQ.homogeneous oneBox
  have hsupp : ∀ ρ : PowType, coeff ρ (Q oneBox) ≠ 0 → ρ = Finsupp.single 1 1 := by
    intro ρ hρ
    have hs := h1 hρ
    rw [Finsupp.weight_apply] at hs
    have hsize : ρ.size = 1 := by
      simpa [PowType.size, Finsupp.sum, mul_comm] using hs
    have h1le : ρ 1 = 1 := by
      by_contra hne
      have h10 : ρ 1 = 0 := by
        have hle := ShiftedInterp.powType_mul_le_size ρ 1
        simp only [PNat.val_ofNat, one_mul] at hle
        omega
      have hne0 : ρ ≠ 0 := by
        intro hz
        rw [hz] at hsize
        simp [PowType.size] at hsize
      obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hne0
      have hk1 : k ≠ 1 := fun e => by subst e; exact (Finsupp.mem_support_iff.mp hk) h10
      have hk2 : 2 ≤ (k : ℕ) := by
        have := k.pos
        have : (k : ℕ) ≠ 1 := fun e => hk1 (Subtype.ext e)
        omega
      have hle := ShiftedInterp.powType_mul_le_size ρ k
      have hpk : 1 ≤ ρ k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)
      have : 2 ≤ (k : ℕ) * ρ k := by nlinarith
      omega
    ext k
    by_cases hk : k = 1
    · subst hk; simp [h1le]
    · rw [Finsupp.single_eq_of_ne hk]
      by_contra hpk
      have hpk1 : 1 ≤ ρ k := Nat.one_le_iff_ne_zero.mpr hpk
      have hmem1 : (1 : ℕ+) ∈ ρ.support := Finsupp.mem_support_iff.mpr (by omega)
      have hmemk : k ∈ ρ.support := Finsupp.mem_support_iff.mpr hpk
      have hsum : (1 : ℕ) * ρ 1 + (k : ℕ) * ρ k ≤ ρ.size := by
        have hsub : ({1, k} : Finset ℕ+) ⊆ ρ.support := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hmem1
          · rw [Finset.mem_singleton.mp hx]; exact hmemk
        have := Finset.sum_le_sum_of_subset (f := fun x : ℕ+ => (x : ℕ) * ρ x) hsub
        rw [Finset.sum_pair (Ne.symm hk)] at this
        exact this
      have := k.pos
      nlinarith
  have hQeq : Q oneBox = coeff (Finsupp.single 1 1) (Q oneBox) • (p 1 : SymFun QQt) := by
    ext ρ
    rw [coeff_smul, smul_eq_mul, p, coeff_X]
    split_ifs with h
    · subst h; rw [mul_one]
    · rw [mul_zero]
      by_contra hne
      exact h (hsupp ρ hne).symm
  have hmon := hQ.monic oneBox
  rw [hQeq, monCoeff, map_smul, coeff_smul, smul_eq_mul, p, toPoly, aeval_X, psum] at hmon
  have hcoeff1 : coeff (expVec oneBox oneBox.size)
      (∑ i : Fin oneBox.size, (X i : MvPolynomial (Fin oneBox.size) QQt) ^ 1) = 1 := by
    let i0 : Fin oneBox.size := ⟨0, by rw [oneBox_size]; omega⟩
    have hmv : expVec oneBox oneBox.size = Finsupp.single i0 1 := by
      ext i
      have hi0 : i = i0 := by
        ext; have hi : (i : ℕ) < 1 := oneBox_size ▸ i.isLt; dsimp [i0]; omega
      subst hi0
      simp [expVec, i0, oneBox_rowLen_zero]
    rw [hmv, coeff_sum, Finset.sum_eq_single i0]
    · simp [pow_one, coeff_X]
    · intro j _ hj
      exfalso; apply hj; ext; have hj' : (j : ℕ) < 1 := oneBox_size ▸ j.isLt; dsimp [i0]; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [PNat.val_ofNat] at hmon
  rw [hcoeff1, mul_one] at hmon
  rw [hQeq, hmon, one_smul, eFun_one_eq_p_one]

/-- The structure constants of the integral shifted Macdonald functions with `|κ| = |μ| + |ν|` are
those of the integral Macdonald polynomials: `J_μ J_ν = Σ_κ d^κ_{μν} J_κ`. The proof compares the
parts of top degree. -/
private theorem macJ_mul_eq_top {Q Js : YoungDiagram → SymFun QQt}
    (hQ : IsMacdonaldP macQ macT Q) (hJs : IsShiftedMacJ Js)
    {dLR : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hdLR : IsShiftedLR Js dLR)
    (μ ν : YoungDiagram) :
    macJ macQ macT Q μ * macJ macQ macT Q ν =
      ∑ κ ∈ sizeEq (μ.size + ν.size), dLR μ ν κ • macJ macQ macT Q κ := by
  let n := μ.size + ν.size
  let w : ℕ+ → ℕ := fun k => (k : ℕ)
  have hcomp_mul : ∀ {A B : SymFun QQt} {a b : ℕ}, DegLE A a → DegLE B b →
      weightedHomogeneousComponent w (a + b) (A * B) =
        weightedHomogeneousComponent w a A * weightedHomogeneousComponent w b B := by
    intro A B a b hA hB
    ext ρ
    rw [coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul]
    split_ifs with hρ
    · refine Finset.sum_congr rfl fun ij hij => ?_
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      have hsum : PowType.size ij.1 + PowType.size ij.2 = a + b := by
        rw [← PowType.size_add, hadd]
        simpa [Finsupp.weight_apply, w, PowType.size, Finsupp.sum, mul_comm] using hρ
      rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
      have hw1 : Finsupp.weight w ij.1 = PowType.size ij.1 := by
        simp [Finsupp.weight_apply, w, PowType.size, Finsupp.sum, mul_comm]
      have hw2 : Finsupp.weight w ij.2 = PowType.size ij.2 := by
        simp [Finsupp.weight_apply, w, PowType.size, Finsupp.sum, mul_comm]
      rw [hw1, hw2]
      by_cases h1 : coeff ij.1 A = 0
      · simp [h1]
      · by_cases h2 : coeff ij.2 B = 0
        · simp [h2]
        · have ha' := hA ij.1 h1
          have hb' := hB ij.2 h2
          simp only [show PowType.size ij.1 = a by omega, show PowType.size ij.2 = b by omega,
            ↓reduceIte]
    · symm
      refine Finset.sum_eq_zero fun ij hij => ?_
      rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
      split_ifs with h1 h2
      · exfalso
        apply hρ
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, map_add, h1, h2]
      · simp
      · simp
      · simp
  have hcomp_lt : ∀ {A : SymFun QQt} {a k : ℕ}, DegLE A a → a < k →
      weightedHomogeneousComponent w k A = 0 := by
    intro A a k hA hlt
    ext ρ
    rw [coeff_weightedHomogeneousComponent, coeff_zero]
    split_ifs with hρ
    · by_contra hne
      have := hA ρ hne
      have hsz : PowType.size ρ = k := by
        simpa [Finsupp.weight_apply, w, PowType.size, Finsupp.sum, mul_comm] using hρ
      omega
    · rfl
  have ht := KnopTopPart.shiftedMacJ_top_holds hQ hJs
  have he := congrArg (weightedHomogeneousComponent w n)
    (hdLR.expand μ ν (sizeLE n) fun _ => mem_sizeLE)
  rw [map_sum, hcomp_mul (hJs.deg μ) (hJs.deg ν), ht, ht] at he
  rw [he, sizeEq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  by_cases h : κ.size = μ.size + ν.size
  · simp only [h, ↓reduceIte]
    rw [show n = κ.size from h.symm, map_smul, ht]
  · simp only [h, ↓reduceIte]
    rw [map_smul, hcomp_lt (hJs.deg κ) (lt_of_le_of_ne (mem_sizeLE.mp hκ) h), smul_zero]

/-- The one-box recurrence for the integral shifted Macdonald functions:
`(p°₁(q^κ) - p°₁(q^μ)) J#_μ(q^κ) = Σ_τ (c_μ ψ'_{τ/μ} / c_τ) J#_τ(q^κ)`,
where `τ` runs over the partitions obtained from `μ` by adding one box.

Expand the product of `J#_μ` with the function of the one-box partition. By extra vanishing only
`μ` and partitions of size `|μ| + 1` occur. The coefficient of `J#_μ` comes from the value at
`q^μ`, and the others from Macdonald's vertical Pieri rule in top degree. -/
private theorem shiftedMacJ_oneBox_recurrence {Q Js : YoungDiagram → SymFun QQt}
    (hQ : IsMacdonaldP macQ macT Q) (hJs : IsShiftedMacJ Js)
    {dLR : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hdLR : IsShiftedLR Js dLR)
    (μ κ : YoungDiagram) :
    (shiftedPowerSumAt κ 1 - shiftedPowerSumAt μ 1) * shiftedEval κ (Js μ) =
      ∑ τ ∈ vStrips μ 1,
        (macC macQ macT μ * vPieriCoeff μ τ / macC macQ macT τ) * shiftedEval κ (Js τ) := by
  have h1t : (1 - macT : QQt) ≠ 0 := by
    have h := ShiftedInterp.macQ_pow_mul_macT_pow_ne_one (a := 0) (j := 1) (Or.inr one_ne_zero)
    simp only [pow_zero, one_mul, pow_one] at h
    exact sub_ne_zero.mpr h.symm
  have hJs1 : Js oneBox = (1 - macT) • (X 1 : SymFun QQt) := shiftedMacJ_oneBox hJs
  -- Diagonal coefficient `dLR μ oneBox μ = (1 - t) p°₁(q^μ)`
  have hdiag : dLR μ oneBox μ = (1 - macT) * shiftedPowerSumAt μ 1 := by
    have he := congrArg (shiftedEval μ)
      (hdLR.expand μ oneBox (sizeLE (μ.size + oneBox.size)) fun _ => mem_sizeLE)
    rw [map_mul, hJs1, map_smul, shiftedEval_X_one, smul_eq_mul, hJs.diag, map_sum,
      Finset.sum_eq_single μ] at he
    · rw [map_smul, hJs.diag, smul_eq_mul] at he
      have hu : uFactor μ * macNorm macQ macT μ ≠ 0 :=
        mul_ne_zero (ShiftedInterp.uFactor_ne_zero μ) (ShiftedInterp.macNorm_ne_zero μ)
      apply mul_right_cancel₀ hu
      linear_combination -he
    · intro τ _ hne
      rw [map_smul, smul_eq_mul]
      by_cases hle : μ.size ≤ τ.size
      · rw [hJs.vanish τ μ hne.symm hle, mul_zero]
      · have hnot : ¬ μ ≤ τ := fun h => hle (Finset.card_le_card h)
        rw [shiftedLR_eq_zero_of_not_le hJs hdLR hnot, zero_mul]
    · intro h
      exact absurd (mem_sizeLE.mpr (by omega)) h
  -- Off-diagonal top coefficients `dLR μ oneBox τ` for `|τ| = |μ| + 1`
  have htop : ∀ τ : YoungDiagram, τ.size = μ.size + 1 →
      dLR μ oneBox τ = if τ ∈ vStrips μ 1 then
        (1 - macT) * (macC macQ macT μ * vPieriCoeff μ τ / macC macQ macT τ) else 0 := by
    intro τ hτ
    have hmul := macJ_mul_eq_top hQ hJs hdLR μ oneBox
    rw [oneBox_size] at hmul
    have hpieri : macJ macQ macT Q μ * macJ macQ macT Q oneBox =
        ∑ σ ∈ vStrips μ 1,
          ((1 - macT) * (macC macQ macT μ * vPieriCoeff μ σ / macC macQ macT σ)) •
            macJ macQ macT Q σ := by
      rw [macJ, macJ, macC_oneBox, macP_oneBox hQ, smul_mul_smul_comm,
        macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds Q hQ μ 1 le_rfl, Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hcσ : macC macQ macT σ ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun c _ => ?_
        exact sub_ne_zero.mpr (ShiftedInterp.macQ_pow_mul_macT_pow_ne_one
          (Or.inr (Nat.succ_ne_zero _))).symm
      rw [macJ, smul_smul, smul_smul]
      congr 1
      field_simp
    have hpair := congrArg (fun x => macForm macQ macT x (macJ macQ macT Q τ))
      (hmul.symm.trans hpieri)
    rw [macForm_sum_smul_left', macForm_sum_smul_left', Finset.sum_eq_single τ] at hpair
    · have hnorm_ne : macForm macQ macT (macJ macQ macT Q τ) (macJ macQ macT Q τ) ≠ 0 := by
        rw [macdonald1995_vi_eq_8_7_integral_form_norm_of_norm_formula
          macdonald1995_vi_eq_6_19_norm_formula_holds hQ]
        exact ShiftedInterp.macNorm_ne_zero τ
      by_cases hmem : τ ∈ vStrips μ 1
      · rw [Finset.sum_eq_single τ] at hpair
        · simp only [hmem, ↓reduceIte]
          exact mul_right_cancel₀ hnorm_ne hpair
        · intro σ _ hne
          rw [macJ_orthogonal hQ hne, mul_zero]
        · intro h; exact absurd hmem h
      · rw [Finset.sum_eq_zero] at hpair
        · simp only [hmem, ↓reduceIte]
          exact (mul_eq_zero.mp hpair).resolve_right hnorm_ne
        · intro σ hσ
          have hne : σ ≠ τ := fun e => hmem (e ▸ hσ)
          rw [macJ_orthogonal hQ hne, mul_zero]
    · intro σ _ hne
      rw [macJ_orthogonal hQ hne, mul_zero]
    · intro h
      exact absurd (mem_sizeEq.mpr hτ) h
  -- Evaluate `hdLR.expand μ oneBox` at `κ`
  have he := congrArg (shiftedEval κ)
    (hdLR.expand μ oneBox (sizeLE (μ.size + oneBox.size)) fun _ => mem_sizeLE)
  rw [map_mul, hJs1, map_smul, shiftedEval_X_one, smul_eq_mul, map_sum, oneBox_size] at he
  -- Split `sizeLE (μ.size + 1)` into `{μ}`, `vStrips μ 1`, and terms with `dLR = 0`
  have hsub : insert μ (vStrips μ 1) ⊆ sizeLE (μ.size + 1) := by
    intro τ hτ
    rw [mem_sizeLE]
    rcases Finset.mem_insert.mp hτ with rfl | hτ
    · omega
    · have := ((SchurFacts.mem_vStrips_iff μ τ 1).mp hτ).1
      omega
  have hnotmem : μ ∉ vStrips μ 1 := by
    intro h
    have := ((SchurFacts.mem_vStrips_iff μ μ 1).mp h).1
    omega
  have hsum : ∑ τ ∈ sizeLE (μ.size + 1), shiftedEval κ (dLR μ oneBox τ • Js τ) =
      shiftedEval κ (dLR μ oneBox μ • Js μ) +
        ∑ τ ∈ vStrips μ 1, shiftedEval κ (dLR μ oneBox τ • Js τ) := by
    rw [← Finset.sum_insert (f := fun τ => shiftedEval κ (dLR μ oneBox τ • Js τ)) hnotmem]
    symm
    refine Finset.sum_subset hsub fun τ hτ hnot => ?_
    rw [map_smul, smul_eq_mul]
    have hτle : τ.size ≤ μ.size + 1 := mem_sizeLE.mp hτ
    by_cases hμτ : μ ≤ τ
    · have hge : μ.size ≤ τ.size := Finset.card_le_card hμτ
      rcases lt_or_eq_of_le hge with hlt | heq
      · have hsz : τ.size = μ.size + 1 := by omega
        have hnotv : τ ∉ vStrips μ 1 := fun hm => hnot (Finset.mem_insert_of_mem hm)
        rw [htop τ hsz]
        simp only [hnotv, ↓reduceIte, zero_mul]
      · exfalso
        apply hnot
        have hτμ : μ = τ := YoungDiagram.ext (Finset.eq_of_subset_of_card_le hμτ heq.symm.le)
        subst hτμ
        exact Finset.mem_insert_self _ _
    · rw [shiftedLR_eq_zero_of_not_le hJs hdLR hμτ, zero_mul]
  rw [hsum, map_smul, smul_eq_mul, hdiag] at he
  apply mul_left_cancel₀ h1t
  have hrhs : (1 - macT) * ∑ τ ∈ vStrips μ 1,
      (macC macQ macT μ * vPieriCoeff μ τ / macC macQ macT τ) * shiftedEval κ (Js τ) =
      ∑ τ ∈ vStrips μ 1, shiftedEval κ (dLR μ oneBox τ • Js τ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    have hsz : τ.size = μ.size + 1 := ((SchurFacts.mem_vStrips_iff μ τ 1).mp hτ).1
    rw [map_smul, smul_eq_mul, htop τ hsz]
    simp only [hτ, ↓reduceIte]
    ring
  rw [hrhs]
  linear_combination he

/-! ### Integral elements of `L = ℚ(α)((ε))` and their residues -/

/-- The scaling factor `((-1)^d α^d ε^{2d})⁻¹` in `L = ℚ(α)((ε))`. -/
private def scaleL (d : ℕ) : L := (((-1 : L) ^ d * alphaL ^ d * eps ^ (2 * d)))⁻¹

/-- The element `α` of `L` is nonzero. -/
private theorem alphaL_ne_zero : alphaL ≠ 0 := by
  intro h
  have := congrArg res h
  rw [res_alphaL, res_zero] at this
  exact RatFunc.X_ne_zero this

/-- The inverse of `t` is integral, with residue one. -/
private theorem isInt_iota_macT_inv : IsInt (ι macT)⁻¹ ∧ res (ι macT)⁻¹ = 1 := by
  have h := isInt_ι_macT.inv (by rw [res_ι_macT]; exact one_ne_zero)
  simpa [res_ι_macT] using h

/-- Every integer power of `t` is integral, with residue one. -/
private theorem isInt_iota_macT_zpow (n : ℤ) : IsInt (ι macT ^ n) ∧ res (ι macT ^ n) = 1 := by
  cases n with
  | ofNat k =>
    change IsInt (ι macT ^ (k : ℤ)) ∧ res (ι macT ^ (k : ℤ)) = 1
    rw [zpow_natCast]
    exact ⟨isInt_ι_macT.pow k, by rw [res_pow isInt_ι_macT, res_ι_macT, one_pow]⟩
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow]
    exact ⟨isInt_iota_macT_inv.1.pow _, by
      rw [res_pow isInt_iota_macT_inv.1, isInt_iota_macT_inv.2, one_pow]⟩

/-- The quotient of the Macdonald product `c_μ(q,t)` by `(-ε)^{|μ|}` is integral, with residue the Jack
product `c_μ(α)` of lower hooks. -/
private theorem macC_div_neg_eps_limit (μ : YoungDiagram) :
    IsInt (ι (macC macQ macT μ) / (-eps) ^ μ.size) ∧
      res (ι (macC macQ macT μ) / (-eps) ^ μ.size) = jackC α μ := by
  have heq : ι (macC macQ macT μ) / (-eps) ^ μ.size =
      ∏ c ∈ μ.cells, (ι (macLower macQ macT μ c) / (-eps)) := by
    rw [macC, map_prod, Finset.prod_div_distrib, Finset.prod_const, YoungDiagram.size]
  rw [heq]
  refine isInt_prod_res μ.cells _ (fun c => jackLower α μ c) fun c _ => ?_
  obtain ⟨y, hy, hry, hey⟩ := iota_one_sub (μ.arm c) (μ.leg c + 1)
  rw [macLower, hey, show eps * y / (-eps) = -y by
    have hε := eps_ne_zero; field_simp]
  refine ⟨hy.neg, ?_⟩
  rw [res_neg, hry, neg_neg, jackLower]
  push_cast
  ring

/-- The quotient of the Macdonald norm `j_μ(q,t)` by `ε^{2|μ|}` is integral, with residue the Jack norm
`j_μ(α)`. -/
private theorem macNorm_div_eps_limit (μ : YoungDiagram) :
    IsInt (ι (macNorm macQ macT μ) / eps ^ (2 * μ.size)) ∧
      res (ι (macNorm macQ macT μ) / eps ^ (2 * μ.size)) = jackNorm α μ := by
  have heq : ι (macNorm macQ macT μ) / eps ^ (2 * μ.size) =
      ∏ c ∈ μ.cells, ((ι (macUpper macQ macT μ c) / (-eps)) *
        (ι (macLower macQ macT μ c) / (-eps))) := by
    have hnum : ι (macNorm macQ macT μ) =
        ∏ c ∈ μ.cells, (ι (macUpper macQ macT μ c) * ι (macLower macQ macT μ c)) := by
      rw [macNorm, map_prod]
      exact Finset.prod_congr rfl fun c _ => map_mul ι _ _
    have hden : eps ^ (2 * μ.size) = ∏ _c ∈ μ.cells, ((-eps) * (-eps)) := by
      rw [Finset.prod_const, YoungDiagram.size, pow_mul, show (-eps) * (-eps) = eps ^ 2 by ring]
    rw [hnum, hden, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun c _ => by ring
  rw [heq]
  refine isInt_prod_res μ.cells _ (fun c => jackUpper α μ c * jackLower α μ c) fun c _ => ?_
  obtain ⟨y1, hy1, hry1, hey1⟩ := iota_one_sub (μ.arm c + 1) (μ.leg c)
  obtain ⟨y2, hy2, hry2, hey2⟩ := iota_one_sub (μ.arm c) (μ.leg c + 1)
  rw [macUpper, macLower, hey1, hey2,
    show eps * y1 / (-eps) = -y1 by have hε := eps_ne_zero; field_simp,
    show eps * y2 / (-eps) = -y2 by have hε := eps_ne_zero; field_simp]
  refine ⟨hy1.neg.mul hy2.neg, ?_⟩
  rw [res_mul hy1.neg hy2.neg, res_neg, res_neg, hry1, hry2, neg_neg, neg_neg,
    jackUpper, jackLower]
  push_cast
  ring

/-- The value `J#_μ(q^μ) = u_μ j_μ`, multiplied by `s_{|μ|}`, is integral with residue
`j_μ(α) / α^{|μ|}`. -/
private theorem diag_limit (μ : YoungDiagram) :
    IsInt (scaleL μ.size * ι (uFactor μ * macNorm macQ macT μ)) ∧
      res (scaleL μ.size * ι (uFactor μ * macNorm macQ macT μ)) =
        jackNorm α μ / α ^ μ.size := by
  have heq : scaleL μ.size * ι (uFactor μ * macNorm macQ macT μ) =
      (ι macQ ^ nPart μ.transpose * ι macT ^ (-2 * (nPart μ : ℤ))) *
        ((ι (macNorm macQ macT μ) / eps ^ (2 * μ.size)) / alphaL ^ μ.size) := by
    rw [scaleL, uFactor, map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow,
      map_zpow₀]
    have h1 : (-1 : L) ^ μ.size ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have h2 : alphaL ^ μ.size ≠ 0 := pow_ne_zero _ alphaL_ne_zero
    have h3 : eps ^ (2 * μ.size) ≠ 0 := pow_ne_zero _ eps_ne_zero
    field_simp
  rw [heq]
  have hQ : IsInt (ι macQ ^ nPart μ.transpose) ∧ res (ι macQ ^ nPart μ.transpose) = 1 :=
    ⟨isInt_ι_macQ.pow _, by rw [res_pow isInt_ι_macQ, res_ι_macQ, one_pow]⟩
  have hT := isInt_iota_macT_zpow (-2 * (nPart μ : ℤ))
  have hN := macNorm_div_eps_limit μ
  have hA : IsInt (alphaL ^ μ.size) ∧ res (alphaL ^ μ.size) = α ^ μ.size :=
    ⟨isInt_alphaL.pow _, by rw [res_pow isInt_alphaL, res_alphaL]⟩
  have hdiv := isInt_div hN.1 hA.1 (by rw [hA.2]; exact pow_ne_zero _ RatFunc.X_ne_zero)
  refine ⟨(hQ.1.mul hT.1).mul hdiv.1, ?_⟩
  rw [res_mul (hQ.1.mul hT.1) hdiv.1, res_mul hQ.1 hT.1, hQ.2, hT.2, one_mul, one_mul,
    hdiv.2, hN.2, hA.2]

/-- The quotient of `p°₁(q^κ)` by `α ε` is integral, with residue `|κ|`. -/
private theorem shiftedPowerSumAt_one_limit (κ : YoungDiagram) :
    IsInt (ι (shiftedPowerSumAt κ 1) / (alphaL * eps)) ∧
      res (ι (shiftedPowerSumAt κ 1) / (alphaL * eps)) = (κ.size : K) := by
  have heq : ι (shiftedPowerSumAt κ 1) / (alphaL * eps) =
      ∑ i ∈ Finset.range κ.length,
        ι macT ^ (-(i : ℤ)) * (ι (macQ ^ κ.rowLen i - 1) / (alphaL * eps)) := by
    rw [shiftedPowerSumAt, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PNat.val_ofNat, one_mul, map_mul, map_zpow₀, Nat.cast_one]
    ring
  rw [heq]
  have hsum := isInt_sum_res (Finset.range κ.length)
    (fun i => ι macT ^ (-(i : ℤ)) * (ι (macQ ^ κ.rowLen i - 1) / (alphaL * eps)))
    (fun i => (κ.rowLen i : K)) fun i _ => by
    obtain ⟨y, hy, hry, hey⟩ := iota_one_sub (κ.rowLen i) 0
    have hq : ι (macQ ^ κ.rowLen i - 1) / (alphaL * eps) = -y / alphaL := by
      have h1 : ι (macQ ^ κ.rowLen i - 1) = -(eps * y) := by
        rw [← hey, pow_zero, mul_one, map_sub, map_sub, map_one]
        ring
      rw [h1]
      have hε := eps_ne_zero
      have hα := alphaL_ne_zero
      field_simp
    rw [hq]
    have hT := isInt_iota_macT_zpow (-(i : ℤ))
    have hdiv := isInt_div hy.neg isInt_alphaL (by rw [res_alphaL]; exact RatFunc.X_ne_zero)
    refine ⟨hT.1.mul hdiv.1, ?_⟩
    rw [res_mul hT.1 hdiv.1, hT.2, one_mul, hdiv.2, res_neg, hry, res_alphaL]
    simp only [Nat.cast_zero, add_zero, neg_neg]
    exact mul_div_cancel_right₀ _ RatFunc.X_ne_zero
  refine ⟨hsum.1, hsum.2.trans ?_⟩
  rw [YoungDiagram.size_eq_sum_rowLen, Nat.cast_sum]

/-- If `τ` is obtained from `μ` by adding one box, then `-ε c_μ ψ'_{τ/μ} / c_τ` is integral, and its
residue is the Jack coefficient `c_μ(α) ψ'_{τ/μ}(α) / c_τ(α)`. -/
private theorem oneBox_pieri_coeff_limit {μ τ : YoungDiagram} (hτ : τ ∈ vStrips μ 1) :
    IsInt ((-eps) * ι (macC macQ macT μ * vPieriCoeff μ τ / macC macQ macT τ)) ∧
      res ((-eps) * ι (macC macQ macT μ * vPieriCoeff μ τ / macC macQ macT τ)) =
        jackC α μ * jackVPieriCoeff α μ τ / jackC α τ := by
  obtain ⟨hsz, hle, hv⟩ := (SchurFacts.mem_vStrips_iff μ τ 1).mp hτ
  have heq : (-eps) * ι (macC macQ macT μ * vPieriCoeff μ τ / macC macQ macT τ) =
      ((ι (macC macQ macT μ) / (-eps) ^ μ.size) * ι (vPieriCoeff μ τ)) /
        (ι (macC macQ macT τ) / (-eps) ^ τ.size) := by
    rw [map_div₀, map_mul, hsz, pow_succ]
    have hε : (-eps) ≠ 0 := neg_ne_zero.mpr eps_ne_zero
    have hεμ : (-eps) ^ μ.size ≠ 0 := pow_ne_zero _ hε
    field_simp
  rw [heq]
  have hμ := macC_div_neg_eps_limit μ
  have hτc := macC_div_neg_eps_limit τ
  have hvp := vPieriCoeff_limit hle hv
  have hden : res (ι (macC macQ macT τ) / (-eps) ^ τ.size) ≠ 0 := by
    rw [hτc.2]
    exact jackC_alpha_ne_zero τ
  have hdiv := isInt_div (hμ.1.mul hvp.1) hτc.1 hden
  refine ⟨hdiv.1, ?_⟩
  rw [hdiv.2, res_mul hμ.1 hvp.1, hμ.2, hτc.2, hvp.2, jackVPieriCoeff613_eq hle hv]

/-- **The values of the shifted Macdonald functions in the Jack limit.** For all partitions `μ`
and `κ`, the element `s_{|μ|} J#_μ(q^κ)` of `ℚ(α)((ε))` is integral, and its residue is the value
`shiftedJ P μ κ` of the integral shifted Jack function.

The proof is by induction on `|κ| - |μ|`. If `|κ| ≤ |μ|`, both sides are known from the vanishing
and the normalization. Otherwise divide `shiftedMacJ_oneBox_recurrence` by `α ε`. The factor on the
left has the nonzero residue `|κ| - |μ|`, and the right side is known by induction. -/
theorem shiftedMacJ_eval_limit {Q Js : YoungDiagram → SymFun QQt}
    (hQ : IsMacdonaldP macQ macT Q) (hJs : IsShiftedMacJ Js)
    {P : YoungDiagram → SymFun K} (hP : IsJackP α P) (μ κ : YoungDiagram) :
    IsInt (scaleL μ.size * ι (shiftedEval κ (Js μ))) ∧
      res (scaleL μ.size * ι (shiftedEval κ (Js μ))) = shiftedJ P μ κ := by
  obtain ⟨dLR, hdLR⟩ := exists_isShiftedLR hJs
  generalize hm : κ.size - μ.size = m
  induction m generalizing μ with
  | zero =>
    rcases lt_or_eq_of_le (show κ.size ≤ μ.size by omega) with hlt | heq
    · have hne : κ ≠ μ := fun e => by subst e; omega
      have hJhom : SymFun.IsHomogeneous (jackJ α P μ) μ.size :=
        isHomogeneous_smul (hP.homogeneous μ) (jackC α μ)
      rw [hJs.vanish μ κ hne hlt.le, map_zero, mul_zero, shiftedJ, shift_below P hJhom hlt]
      exact isInt_zero_res
    · by_cases hκμ : κ = μ
      · subst hκμ
        rw [hJs.diag, shiftedJ_on_size hP rfl]
        simp only [↓reduceIte]
        exact diag_limit κ
      · have hμκ : μ ≠ κ := fun e => hκμ e.symm
        rw [hJs.vanish μ κ hκμ heq.le, map_zero, mul_zero, shiftedJ_on_size hP heq]
        simp only [hμκ, ↓reduceIte]
        exact isInt_zero_res
  | succ m ih =>
    have hrec := congrArg ι (shiftedMacJ_oneBox_recurrence hQ hJs hdLR μ κ)
    rw [map_mul, map_sub, map_sum] at hrec
    have hident :
        ((ι (shiftedPowerSumAt κ 1) / (alphaL * eps) - ι (shiftedPowerSumAt μ 1) / (alphaL * eps)) *
          (scaleL μ.size * ι (shiftedEval κ (Js μ)))) =
        ∑ τ ∈ vStrips μ 1,
          ((-eps) * ι (macC macQ macT μ * vPieriCoeff μ τ / macC macQ macT τ)) *
            (scaleL τ.size * ι (shiftedEval κ (Js τ))) := by
      have hscale : ∀ τ ∈ vStrips μ 1,
          (-eps) * ι (macC macQ macT μ * vPieriCoeff μ τ / macC macQ macT τ) *
            (scaleL τ.size * ι (shiftedEval κ (Js τ))) =
          (scaleL μ.size / (alphaL * eps)) *
            (ι (macC macQ macT μ * vPieriCoeff μ τ / macC macQ macT τ) *
              ι (shiftedEval κ (Js τ))) := by
        intro τ hτ
        have hsz : τ.size = μ.size + 1 := ((SchurFacts.mem_vStrips_iff μ τ 1).mp hτ).1
        rw [hsz, scaleL, scaleL]
        have h1 : (-1 : L) ^ μ.size ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
        have h2 : alphaL ≠ 0 := alphaL_ne_zero
        have h3 : eps ≠ 0 := eps_ne_zero
        rw [pow_succ, pow_succ, show 2 * (μ.size + 1) = 2 * μ.size + 2 by omega, pow_add, pow_two]
        field_simp
      rw [Finset.sum_congr rfl hscale, ← Finset.mul_sum]
      have hrec' : (ι (shiftedPowerSumAt κ 1) - ι (shiftedPowerSumAt μ 1)) *
          ι (shiftedEval κ (Js μ)) =
          ∑ τ ∈ vStrips μ 1, ι (macC macQ macT μ * vPieriCoeff μ τ / macC macQ macT τ) *
            ι (shiftedEval κ (Js τ)) := by
        simpa only [map_mul] using hrec
      rw [← hrec']
      ring
    have hDκ := shiftedPowerSumAt_one_limit κ
    have hDμ := shiftedPowerSumAt_one_limit μ
    have hD : IsInt (ι (shiftedPowerSumAt κ 1) / (alphaL * eps) -
        ι (shiftedPowerSumAt μ 1) / (alphaL * eps)) ∧
        res (ι (shiftedPowerSumAt κ 1) / (alphaL * eps) -
          ι (shiftedPowerSumAt μ 1) / (alphaL * eps)) = ((m + 1 : ℕ) : K) := by
      refine ⟨hDκ.1.sub hDμ.1, ?_⟩
      rw [res_sub, hDκ.2, hDμ.2]
      have hsub : κ.size = μ.size + (m + 1) := by omega
      rw [hsub, Nat.cast_add]
      ring
    have hR := isInt_sum_res (vStrips μ 1) _
      (fun τ => (jackC α μ * jackVPieriCoeff α μ τ / jackC α τ) * shiftedJ P τ κ) fun τ hτ => by
      have hsz : τ.size = μ.size + 1 := ((SchurFacts.mem_vStrips_iff μ τ 1).mp hτ).1
      have hc := oneBox_pieri_coeff_limit hτ
      have hih := ih τ (by omega)
      refine ⟨hc.1.mul hih.1, ?_⟩
      rw [res_mul hc.1 hih.1, hc.2, hih.2]
    have hDne : res (ι (shiftedPowerSumAt κ 1) / (alphaL * eps) -
        ι (shiftedPowerSumAt μ 1) / (alphaL * eps)) ≠ 0 := by
      rw [hD.2]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hD0 : ι (shiftedPowerSumAt κ 1) / (alphaL * eps) -
        ι (shiftedPowerSumAt μ 1) / (alphaL * eps) ≠ 0 :=
      fun h => hDne (by rw [h, res_zero])
    have hval : scaleL μ.size * ι (shiftedEval κ (Js μ)) =
        (∑ τ ∈ vStrips μ 1,
          ((-eps) * ι (macC macQ macT μ * vPieriCoeff μ τ / macC macQ macT τ)) *
            (scaleL τ.size * ι (shiftedEval κ (Js τ)))) /
          (ι (shiftedPowerSumAt κ 1) / (alphaL * eps) -
            ι (shiftedPowerSumAt μ 1) / (alphaL * eps)) := by
      rw [← hident, mul_div_cancel_left₀ _ hD0]
    rw [hval]
    have hdiv := isInt_div hR.1 hD.1 hDne
    refine ⟨hdiv.1, ?_⟩
    rw [hdiv.2, hR.2, hD.2]
    have hjack : ((m + 1 : ℕ) : K) * shiftedJ P μ κ =
        ∑ τ ∈ vStrips μ 1,
          (jackC α μ * jackVPieriCoeff α μ τ / jackC α τ) * shiftedJ P τ κ := by
      have hJhom : SymFun.IsHomogeneous (jackJ α P μ) μ.size :=
        isHomogeneous_smul (hP.homogeneous μ) (jackC α μ)
      have h1 := shift_mul_p_one P hJhom κ
      rw [hm] at h1
      rw [shiftedJ, ← h1, ← eFun_one_eq_p_one, jackJ, smul_mul_assoc,
        knop_sahi1996_thm_6_3_jack_vertical_pieri_holds P hP μ 1 le_rfl,
        Finset.smul_sum, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [smul_smul, map_smul, Pi.smul_apply, smul_eq_mul, shiftedJ, jackJ, map_smul,
        Pi.smul_apply, smul_eq_mul]
      have hcτ : jackC α τ ≠ 0 := jackC_alpha_ne_zero τ
      field_simp
    rw [← hjack, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]

/-! ## The interpolating polynomial in the limit -/

/-- The rescaled Macdonald node `(q^{κ_i} t^{N - 1 - i} - 1) / (α ε)` in `L = ℚ(α)((ε))`. Its residue
is `node N κ`. -/
private def macNode (N : ℕ) (κ : YoungDiagram) (i : Fin N) : L :=
  (ι (macQ ^ κ.rowLen i * macT ^ (N - 1 - i.val)) - 1) / (alphaL * eps)

/-- The coordinates of the Macdonald node are integral, with residues those of `node N κ`. -/
private theorem macNode_limit (N : ℕ) (κ : YoungDiagram) (i : Fin N) :
    IsInt (macNode N κ i) ∧ res (macNode N κ i) = node N κ i := by
  obtain ⟨y, hy, hry, hey⟩ := iota_one_sub (κ.rowLen i) (N - 1 - i.val)
  have heq : macNode N κ i = -y / alphaL := by
    unfold macNode
    have h1 : ι (macQ ^ κ.rowLen i * macT ^ (N - 1 - i.val)) - 1 = -(eps * y) := by
      rw [← hey, map_sub, map_one]
      ring
    rw [h1]
    have hε := eps_ne_zero
    have hα := alphaL_ne_zero
    field_simp
  rw [heq]
  have hdiv := isInt_div hy.neg isInt_alphaL (by rw [res_alphaL]; exact RatFunc.X_ne_zero)
  refine ⟨hdiv.1, ?_⟩
  rw [hdiv.2, res_neg, hry, res_alphaL, node]
  have hα : α ≠ 0 := RatFunc.X_ne_zero
  field_simp

/-- The substitution `y ↦ t^{1-N}(1 + α ε y)` takes `macNode N κ` to the point
`knopPoint N κ`, whose coordinates are `q^{κ_i} t^{-i}`. -/
private theorem macNode_to_knopPoint {N : ℕ} (hN : 0 < N) (κ : YoungDiagram) (i : Fin N) :
    ι macT ^ (1 - (N : ℤ)) * alphaL * eps * macNode N κ i + ι macT ^ (1 - (N : ℤ)) =
      ι (MacCongruence.knopPoint N κ i) := by
  unfold macNode MacCongruence.knopPoint
  have hα : alphaL ≠ 0 := alphaL_ne_zero
  have hε : eps ≠ 0 := eps_ne_zero
  have hT : ι macT ≠ 0 := by
    intro h; have := congrArg res h; rw [res_ι_macT, res_zero] at this; exact one_ne_zero this
  have h1 : ι macT ^ (1 - (N : ℤ)) * alphaL * eps *
      ((ι (macQ ^ κ.rowLen i * macT ^ (N - 1 - i.val)) - 1) / (alphaL * eps)) +
      ι macT ^ (1 - (N : ℤ)) =
      ι macT ^ (1 - (N : ℤ)) * ι (macQ ^ κ.rowLen i * macT ^ (N - 1 - i.val)) := by
    field_simp
    ring
  rw [h1, map_mul, map_mul, map_pow, map_pow, map_zpow₀, ← zpow_natCast (ι macT)]
  have hexp : (1 - (N : ℤ)) + ((N - 1 - i.val : ℕ) : ℤ) = -(i.val : ℤ) := by
    have hi : i.val ≤ N - 1 := by omega
    rw [Nat.cast_sub hi, Nat.cast_sub hN]
    push_cast
    ring
  rw [mul_left_comm, ← zpow_add₀ hT, hexp]

/-- The value of `c p` at a point is `c` times the value of `p`. -/
private theorem eval_smul_eq {F : Type*} [Field F] {N : ℕ} (x : Fin N → F) (c : F)
    (p : MvPolynomial (Fin N) F) : eval x (c • p) = c * eval x p := by
  rw [smul_eq_C_mul, map_mul, eval_C]

/-- Mapping the coefficients of a polynomial does not increase its total degree. -/
private theorem totalDegree_map_le' {R S : Type*} [CommSemiring R] [CommSemiring S] {σ : Type*}
    (φ : R →+* S) (p : MvPolynomial σ R) : (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  have hm' : m ∈ p.support := by
    rw [mem_support_iff, coeff_map] at hm
    rw [mem_support_iff]
    intro h0; rw [h0, map_zero] at hm; exact hm rfl
  exact Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hm'

/-- A finite sum of symmetric polynomials is symmetric. -/
private theorem isSymmetric_finsetSum {F : Type*} [CommSemiring F] {N : ℕ} {ι' : Type*}
    (s : Finset ι') (f : ι' → MvPolynomial (Fin N) F)
    (hf : ∀ i ∈ s, (f i).IsSymmetric) : (∑ i ∈ s, f i).IsSymmetric := by
  intro σ
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi => hf i hi σ

/-- The polynomial over `ℚ(α)` whose coefficients are the residues of those of `G`. -/
private def resPoly {N : ℕ} (G : MvPolynomial (Fin N) L) : NodePoly N :=
  ∑ m ∈ G.support, monomial m (res (coeff m G))

/-- The coefficients of `resPoly G` are the residues of the coefficients of `G`. -/
private theorem coeff_resPoly {N : ℕ} (G : MvPolynomial (Fin N) L) (m : Fin N →₀ ℕ) :
    coeff m (resPoly G) = res (coeff m G) := by
  rw [resPoly, coeff_sum]
  by_cases hm : m ∈ G.support
  · rw [Finset.sum_eq_single m]
    · simp [coeff_monomial]
    · intro k _ hkm; simp [coeff_monomial, hkm]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero, notMem_support_iff.mp hm, res_zero]
    intro k hk
    have hkm : k ≠ m := fun e => hm (e ▸ hk)
    simp [coeff_monomial, hkm]

/-- The residue of a symmetric polynomial is symmetric. -/
private theorem resPoly_isSymmetric {N : ℕ} {G : MvPolynomial (Fin N) L} (hG : G.IsSymmetric) :
    (resPoly G).IsSymmetric := by
  intro σ
  ext m
  have hm : m = Finsupp.mapDomain σ (Finsupp.mapDomain σ.symm m) := by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  conv_lhs => rw [hm]
  rw [coeff_rename_mapDomain _ σ.injective, coeff_resPoly, coeff_resPoly]
  have h1 := congrArg (coeff m) (hG σ)
  conv_lhs at h1 => rw [hm]
  rw [coeff_rename_mapDomain _ σ.injective] at h1
  rw [h1]

/-- Taking residues of the coefficients does not increase the total degree. -/
private theorem totalDegree_resPoly_le {N : ℕ} (G : MvPolynomial (Fin N) L) :
    (resPoly G).totalDegree ≤ G.totalDegree := by
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  have hm' : m ∈ G.support := by
    rw [mem_support_iff, coeff_resPoly] at hm
    rw [mem_support_iff]
    intro h0
    rw [h0, res_zero] at hm
    exact hm rfl
  exact Finset.le_sup (f := fun s : Fin N →₀ ℕ => s.sum fun _ e => e) hm'

/-- Taking residues of the coefficients commutes with taking the part of degree `d`. -/
private theorem homogeneousComponent_resPoly {N : ℕ} (d : ℕ) (G : MvPolynomial (Fin N) L) :
    homogeneousComponent d (resPoly G) = resPoly (homogeneousComponent d G) := by
  ext m
  rw [coeff_homogeneousComponent, coeff_resPoly, coeff_resPoly, coeff_homogeneousComponent]
  split_ifs
  · rfl
  · exact res_zero.symm

/-- If the coefficients of `G` and the coordinates of `x` are integral, then the value of `G` at
`x` is integral. Its residue is the value of `resPoly G` at the residues of `x`. -/
private theorem eval_resPoly {N : ℕ} {G : MvPolynomial (Fin N) L}
    (hG : ∀ m, IsInt (coeff m G)) {x : Fin N → L} {y : Fin N → K}
    (hx : ∀ i, IsInt (x i) ∧ res (x i) = y i) :
    IsInt (eval x G) ∧ res (eval x G) = eval y (resPoly G) := by
  rw [eval_eq, eval_eq]
  have hterm : ∀ m ∈ G.support,
      IsInt (coeff m G * ∏ i ∈ m.support, x i ^ m i) ∧
        res (coeff m G * ∏ i ∈ m.support, x i ^ m i) =
          coeff m (resPoly G) * ∏ i ∈ m.support, y i ^ m i := by
    intro m _
    have hp := isInt_prod_res m.support (fun i => x i ^ m i) (fun i => y i ^ m i) fun i _ =>
      ⟨(hx i).1.pow _, by rw [res_pow (hx i).1, (hx i).2]⟩
    refine ⟨(hG m).mul hp.1, ?_⟩
    rw [res_mul (hG m) hp.1, hp.2, coeff_resPoly]
  have hs := isInt_sum_res G.support _ _ hterm
  refine ⟨hs.1, hs.2.trans ?_⟩
  symm
  refine Finset.sum_subset (fun m hm => ?_) fun m _ hm => ?_
  · rw [mem_support_iff, coeff_resPoly] at hm
    rw [mem_support_iff]
    intro h0; rw [h0, res_zero] at hm; exact hm rfl
  · rw [notMem_support_iff.mp hm, zero_mul]

/-- A product of power sums in `N` variables has rational coefficients. So its coefficients in `L` are
integral, and its residue is the same product over `ℚ(α)`. -/
private theorem toPoly_pMon_isInt {N : ℕ} (ρ : PowType) :
    (∀ m, IsInt (coeff m (toPoly N (pMon ρ : SymFun L)))) ∧
      resPoly (toPoly N (pMon ρ : SymFun L)) = toPoly N (pMon ρ : SymFun K) := by
  have hmapL : toPoly N (pMon ρ : SymFun L) =
      MvPolynomial.map (algebraMap ℚ L) (toPoly N (pMon ρ : SymFun ℚ)) := by
    rw [pMon, pMon, toPoly, toPoly, aeval_monomial, aeval_monomial, map_one, map_one, one_mul,
      one_mul, map_finsuppProd]
    refine Finsupp.prod_congr fun k _ => ?_
    rw [map_pow, psum, psum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, map_X]
  have hmapK : toPoly N (pMon ρ : SymFun K) =
      MvPolynomial.map (algebraMap ℚ K) (toPoly N (pMon ρ : SymFun ℚ)) := by
    rw [pMon, pMon, toPoly, toPoly, aeval_monomial, aeval_monomial, map_one, map_one, one_mul,
      one_mul, map_finsuppProd]
    refine Finsupp.prod_congr fun k _ => ?_
    rw [map_pow, psum, psum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, map_X]
  constructor
  · intro m
    rw [hmapL, coeff_map, algebraMap_rat_L]
    exact isInt_C _
  · ext m
    rw [coeff_resPoly, hmapL, hmapK, coeff_map, coeff_map, algebraMap_rat_L, res_C]

/-- If `p` and `q` have degrees at most `a` and `b`, then the part of degree `a + b` of `p q` is the
product of the parts of degrees `a` and `b`. -/
private theorem homogeneousComponent_mul_of_le {F : Type*} [Field F] {N a b : ℕ}
    {p q : MvPolynomial (Fin N) F} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) :
    homogeneousComponent (a + b) (p * q) =
      homogeneousComponent a p * homogeneousComponent b q := by
  ext r
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hr
  · refine Finset.sum_congr rfl fun ab hab => ?_
    have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hdegsum : ab.1.degree + ab.2.degree = a + b := by
      rw [← map_add, hadd]; exact hr
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases hc1 : coeff ab.1 p = 0
    · simp [hc1]
    · by_cases hc2 : coeff ab.2 q = 0
      · simp [hc2]
      · have hd1 : ab.1.degree ≤ a := (le_totalDegree (mem_support_iff.mpr hc1)).trans hp
        have hd2 : ab.2.degree ≤ b := (le_totalDegree (mem_support_iff.mpr hc2)).trans hq
        simp only [show ab.1.degree = a by omega, show ab.2.degree = b by omega, ↓reduceIte]
  · symm
    refine Finset.sum_eq_zero fun ab hab => ?_
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exfalso; apply hr
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hab, map_add, h1, h2]
    · simp
    · simp
    · simp

/-- If `p` has total degree at most `d`, then the substitution `x_i ↦ u x_i + v` multiplies its part
of degree `d` by `u^d`. -/
private theorem homogeneousComponent_affineSubst {F : Type*} [Field F] {N d : ℕ}
    (u v : F) {p : MvPolynomial (Fin N) F} (hp : p.totalDegree ≤ d) :
    homogeneousComponent d (ShiftedInterp.affineSubst N u v p) =
      u ^ d • homogeneousComponent d p := by
  have hmon : ∀ m : Fin N →₀ ℕ, m.degree ≤ d →
      homogeneousComponent d (ShiftedInterp.affineSubst N u v (monomial m (1 : F))) =
        if m.degree = d then u ^ d • monomial m (1 : F) else 0 := by
    intro m hm
    have hprod : ShiftedInterp.affineSubst N u v (monomial m (1 : F)) =
        ∏ i ∈ m.support, (C u * X i + C v) ^ m i := by
      rw [ShiftedInterp.affineSubst, aeval_monomial, map_one, one_mul, Finsupp.prod]
    rw [hprod]
    by_cases hmd : m.degree = d
    · simp only [hmd, ↓reduceIte]
      have hfac : ∀ i : Fin N,
          ((C u * X i + C v : MvPolynomial (Fin N) F) ^ m i).totalDegree ≤ m i ∧
          homogeneousComponent (m i) ((C u * X i + C v : MvPolynomial (Fin N) F) ^ m i) =
            (C u * X i) ^ m i := by
        intro i
        have h1 : (C u * X i + C v : MvPolynomial (Fin N) F).totalDegree ≤ 1 :=
          ShiftedInterp.totalDegree_affine_le u v i
        have hdeg : ((C u * X i + C v : MvPolynomial (Fin N) F) ^ m i).totalDegree ≤ m i :=
          (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) h1)
        refine ⟨hdeg, ?_⟩
        induction m i with
        | zero =>
          simp only [pow_zero]
          ext r
          rw [coeff_homogeneousComponent, coeff_one]
          split_ifs with h1' h2' h2'
          · rfl
          · rfl
          · exfalso; subst h2'; exact h1' (by simp)
          · rfl
        | succ k ih =>
          rw [pow_succ, pow_succ]
          have hk : ((C u * X i + C v : MvPolynomial (Fin N) F) ^ k).totalDegree ≤ k :=
            (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left k h1)
          have htop1 : homogeneousComponent 1 (C u * X i + C v : MvPolynomial (Fin N) F) = C u * X i := by
            have hCX : (C u * X i : MvPolynomial (Fin N) F).IsHomogeneous 1 := by
              simpa using (isHomogeneous_C (Fin N) u).mul (isHomogeneous_X F i)
            rw [map_add, homogeneousComponent_of_mem hCX,
              homogeneousComponent_of_mem (isHomogeneous_C (Fin N) v)]
            simp
          rw [homogeneousComponent_mul_of_le hk h1, ih, htop1]
      have hprod_top : ∀ s : Finset (Fin N),
          (∏ i ∈ s, (C u * X i + C v : MvPolynomial (Fin N) F) ^ m i).totalDegree ≤ ∑ i ∈ s, m i ∧
          homogeneousComponent (∑ i ∈ s, m i)
            (∏ i ∈ s, (C u * X i + C v : MvPolynomial (Fin N) F) ^ m i) =
            ∏ i ∈ s, (C u * X i) ^ m i := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty, Finset.sum_empty, totalDegree_one, le_rfl, true_and]
          ext r
          rw [coeff_homogeneousComponent, coeff_one]
          split_ifs with h1' h2' h2'
          · rfl
          · rfl
          · exfalso; subst h2'; exact h1' (by simp)
          · rfl
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
          refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add (hfac a).1 ih.1), ?_⟩
          rw [homogeneousComponent_mul_of_le (hfac a).1 ih.1, (hfac a).2, ih.2]
      have hsum_deg : ∑ i ∈ m.support, m i = d := hmd
      rw [← hsum_deg, (hprod_top m.support).2, hsum_deg]
      have hmul_pow : ∏ i ∈ m.support, (C u * X i : MvPolynomial (Fin N) F) ^ m i =
          C (u ^ d) * monomial m 1 := by
        simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
          Finset.prod_pow_eq_pow_sum, hsum_deg]
        congr 1
        rw [monomial_eq, C_1, one_mul, Finsupp.prod]
      rw [hmul_pow, smul_eq_C_mul]
    · simp only [hmd, ↓reduceIte]
      have hlt : (∏ i ∈ m.support, (C u * X i + C v : MvPolynomial (Fin N) F) ^ m i).totalDegree < d := by
        refine lt_of_le_of_lt ((totalDegree_finsetProd _ _).trans ?_) (lt_of_le_of_ne hm hmd)
        calc ∑ i ∈ m.support, ((C u * X i + C v : MvPolynomial (Fin N) F) ^ m i).totalDegree
            ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ =>
              (totalDegree_pow _ _).trans (by
                simpa using Nat.mul_le_mul_left (m i) (ShiftedInterp.totalDegree_affine_le u v i))
          _ = m.degree := rfl
      exact homogeneousComponent_eq_zero d _ hlt
  have hsum : p = ∑ m ∈ p.support, coeff m p • monomial m (1 : F) := by
    conv_lhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hsum, map_sum, map_sum]
  conv_rhs => rw [hsum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_smul, map_smul, map_smul, hmon m ((le_totalDegree hm).trans hp)]
  have hcm : homogeneousComponent d (monomial m (1 : F)) =
      if m.degree = d then monomial m (1 : F) else 0 := by
    ext r
    rw [coeff_homogeneousComponent]
    by_cases hmd : m.degree = d
    · simp only [hmd, ↓reduceIte]
      by_cases hr : r.degree = d
      · simp only [hr, ↓reduceIte]
      · simp only [hr, ↓reduceIte, coeff_monomial]
        have hne : m ≠ r := fun e => hr (e ▸ hmd)
        simp only [hne, ↓reduceIte]
    · simp only [hmd, ↓reduceIte, coeff_zero]
      split_ifs with hr
      · rw [coeff_monomial]
        have hne : m ≠ r := fun e => hmd (e.symm ▸ hr)
        simp only [hne, ↓reduceIte]
      · rfl
  rw [hcm]
  split_ifs
  · rw [smul_comm]
  · simp

/-- Over a field of characteristic zero, a symmetric function of degree at most `d ≤ N` that is zero
in `N` variables is zero. -/
private theorem toPoly_injective_of_degLE {F : Type*} [Field F] [CharZero F] {N d : ℕ}
    (hdN : d ≤ N) {f : SymFun F} (hf : ∀ ρ : PowType, coeff ρ f ≠ 0 → ρ.size ≤ d)
    (h0 : toPoly N f = 0) : f = 0 := by
  ext ρ
  rw [coeff_zero]
  by_contra hne
  have hρle : PowType.size ρ ≤ d := hf ρ hne
  have hcomp : toPoly N (weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) (PowType.size ρ) f) = 0 := by
    have h1 := SymFun.toPoly_weightedHomogeneousComponent (F := F) N (PowType.size ρ) f
    rw [h1, h0, map_zero]
  have hf0 := toPoly_injective_of_homogeneous (hρle.trans hdN)
    (weightedHomogeneousComponent_isWeightedHomogeneous (PowType.size ρ) f)
    (isWeightedHomogeneous_zero _ _ _) (by rw [hcomp, map_zero])
  have hc := congrArg (coeff ρ) hf0
  have hw : Finsupp.weight (fun k : ℕ+ => (k : ℕ)) ρ = PowType.size ρ := by
    simp [Finsupp.weight_apply, PowType.size, Finsupp.sum, mul_comm]
  rw [coeff_weightedHomogeneousComponent, coeff_zero] at hc
  simp only [hw, ↓reduceIte] at hc
  exact hne hc

/-- Every symmetric polynomial in `N` variables of total degree at most `d` over a
characteristic-zero field is a linear combination of the products of power sums `p_λ` in `N`
variables, for the partitions `λ` with `|λ| ≤ d`. -/
private theorem exists_expand_toPoly_ydSet {F : Type*} [Field F] [CharZero F] {N d : ℕ}
    {G : MvPolynomial (Fin N) F} (hGsym : G.IsSymmetric) (hGdeg : G.totalDegree ≤ d) :
    letI : Fintype (ShiftedInterp.ydSet d) := Fintype.ofFinite _
    ∃ c : ShiftedInterp.ydSet d → F,
      G = ∑ lam : ShiftedInterp.ydSet d,
        c lam • toPoly N (pMon (ShiftedInterp.powOfYD lam.1) : SymFun F) := by
  let : Fintype (ShiftedInterp.ydSet d) := Fintype.ofFinite _
  let : Fintype (ShiftedInterp.powSet d) := Fintype.ofFinite _
  have hdecomp : ∀ k ≤ d, ∃ fk : SymFun F, SymFun.IsHomogeneous fk k ∧
      toPoly N fk = homogeneousComponent k G := fun k _ => by
    obtain ⟨fk, hfk, he⟩ := exists_homogeneous_toPoly_eq
      (KnopTopPart.isSymmetric_homogeneousComponent hGsym k)
      (homogeneousComponent_isHomogeneous k G)
    exact ⟨fk, hfk, he⟩
  choose fk hfk hek using hdecomp
  let h : SymFun F := ∑ k ∈ Finset.range (d + 1),
    if hk : k ≤ d then fk k hk else 0
  have htoPoly : toPoly N h = G := by
    rw [map_sum]
    have hsumG : ∑ k ∈ Finset.range (d + 1), homogeneousComponent k G = G := by
      conv_rhs => rw [← sum_homogeneousComponent G]
      exact (Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hGdeg))
        fun k _ hk => homogeneousComponent_eq_zero k G (by
          rw [Finset.mem_range] at hk; omega)).symm
    rw [← hsumG]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [hk', ↓reduceDIte]
    exact hek k hk'
  have hsupp : ∀ ρ ∈ h.support, PowType.size ρ ≤ d := by
    intro ρ hρ
    rw [mem_support_iff, coeff_sum] at hρ
    obtain ⟨k, hk, hck⟩ := Finset.exists_ne_zero_of_sum_ne_zero hρ
    have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [hk', ↓reduceDIte] at hck
    have hsz := hfk k hk' hck
    rw [Finsupp.weight_apply] at hsz
    have : PowType.size ρ = k := by simpa [PowType.size, Finsupp.sum, mul_comm] using hsz
    omega
  have hcard : Fintype.card (ShiftedInterp.ydSet d) = Fintype.card (ShiftedInterp.powSet d) := by
    have h1 := ShiftedInterp.finrank_degSub d
    have h2 : Module.finrank QQt (ShiftedInterp.degSub d) =
        Nat.card (ShiftedInterp.powSet d) :=
      Module.finrank_eq_nat_card_basis (basisRestrictSupport QQt (ShiftedInterp.powSet d))
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    omega
  have hbij : Function.Bijective (ShiftedInterp.ydToPow d) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨ShiftedInterp.ydToPow_injective d, hcard⟩
  let e : ShiftedInterp.ydSet d ≃ ShiftedInterp.powSet d := Equiv.ofBijective _ hbij
  refine ⟨fun lam => coeff (ShiftedInterp.powOfYD lam.1) h, ?_⟩
  rw [← htoPoly]
  have hsumh : h = ∑ lam : ShiftedInterp.ydSet d,
      coeff (ShiftedInterp.powOfYD lam.1) h • (pMon (ShiftedInterp.powOfYD lam.1) : SymFun F) := by
    conv_lhs => rw [h.as_sum]
    have hsub : h.support ⊆ Finset.univ.image (fun lam : ShiftedInterp.ydSet d =>
        ShiftedInterp.powOfYD lam.1) := by
      intro ρ hρ
      rw [Finset.mem_image]
      refine ⟨e.symm ⟨ρ, hsupp ρ hρ⟩, Finset.mem_univ _, ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨ρ, hsupp ρ hρ⟩)
    rw [Finset.sum_subset hsub (fun ρ _ hρ => by rw [notMem_support_iff.mp hρ, monomial_zero]),
      Finset.sum_image (fun a _ b _ hab => Subtype.ext (ShiftedInterp.powOfYD_injective hab))]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [pMon, ← map_smul, smul_eq_mul, mul_one]
  conv_lhs => rw [hsumh, map_sum]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [map_smul]

/-- The Macdonald polynomial `Q μ` in `N` variables has integral coefficients in `L`. Its residue is
`resSym (Q μ)` in `N` variables, the Jack polynomial obtained in the limit. -/
private theorem map_iota_toPoly_macP {Q : YoungDiagram → SymFun QQt}
    (hQ : IsMacdonaldP macQ macT Q) (N : ℕ) (μ : YoungDiagram) :
    (∀ m, IsInt (coeff m (MvPolynomial.map ι (toPoly N (Q μ))))) ∧
      resPoly (MvPolynomial.map ι (toPoly N (Q μ))) = toPoly N (resSym (Q μ)) := by
  have heq : MvPolynomial.map ι (toPoly N (Q μ)) =
      ∑ ρ ∈ (Q μ).support, ι (coeff ρ (Q μ)) • toPoly N (pMon ρ : SymFun L) := by
    conv_lhs => rw [(Q μ).as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hmon : monomial ρ (coeff ρ (Q μ)) = coeff ρ (Q μ) • (pMon ρ : SymFun QQt) := by
      rw [pMon, ← map_smul, smul_eq_mul, mul_one]
    rw [hmon, map_smul, smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
    congr 1
    rw [pMon, pMon, toPoly, toPoly, aeval_monomial, aeval_monomial, map_one, map_one, one_mul,
      one_mul, map_finsuppProd]
    refine Finsupp.prod_congr fun k _ => ?_
    rw [map_pow, psum, psum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, map_X]
  rw [heq]
  constructor
  · intro m
    rw [coeff_sum]
    exact isInt_sum _ fun ρ _ => by
      rw [coeff_smul, smul_eq_mul]
      exact (int_macP hQ μ ρ).mul ((toPoly_pMon_isInt ρ).1 m)
  · ext m
    rw [coeff_resPoly, coeff_sum, res_sum]
    have hres_sum : resSym (Q μ) =
        ∑ ρ ∈ (Q μ).support, res (ι (coeff ρ (Q μ))) • (pMon ρ : SymFun K) := by
      ext ρ
      rw [coeff_resSym, coeff_sum]
      by_cases hρ : ρ ∈ (Q μ).support
      · rw [Finset.sum_eq_single ρ]
        · simp [pMon, coeff_monomial]
        · intro σ _ hσ; simp [pMon, coeff_monomial, hσ]
        · intro h; exact absurd hρ h
      · rw [Finset.sum_eq_zero, notMem_support_iff.mp hρ, map_zero, res_zero]
        intro σ hσ
        have hne : σ ≠ ρ := fun e => hρ (e ▸ hσ)
        simp [pMon, coeff_monomial, hne]
    rw [hres_sum, map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [coeff_smul, map_smul, coeff_smul, smul_eq_mul, smul_eq_mul,
      res_mul (int_macP hQ μ ρ) ((toPoly_pMon_isInt ρ).1 m),
      ← coeff_resPoly, (toPoly_pMon_isInt ρ).2]

/-- **The interpolating polynomial for an integral Jack polynomial.** For `N ≥ |μ|` with `N > 0`
there is a symmetric polynomial over `ℚ(α)` in `N` variables, of degree at most `|μ|`, with top
part `J_μ` and with value `shiftedJ P μ κ` at `node N κ` for every partition `κ` with at most `N`
rows. It is the limit at `ε = 0` of the rescaled polynomial of `J#_μ`. Cramer's rule at the
interpolation nodes shows that the limit exists. -/
theorem exists_shiftPoly_jackJ {P : YoungDiagram → SymFun K} (hP : IsJackP α P)
    {N : ℕ} (hN : 0 < N) {μ : YoungDiagram} (hμN : μ.size ≤ N) :
    ∃ g : NodePoly N, g.IsSymmetric ∧ g.totalDegree ≤ μ.size ∧
      homogeneousComponent μ.size g = toPoly N (jackJ α P μ) ∧
      ∀ κ : YoungDiagram, κ.length ≤ N → eval (node N κ) g = shiftedJ P μ κ := by
  obtain ⟨Q, hQ⟩ := SymFun.macdonald1995_vi_eq_4_7_existence
  have hPQ : P = fun lam => resSym (Q lam) := jackP_unique hP (isJackP_limit hQ)
  obtain ⟨Js, hJs⟩ := exists_isShiftedMacJ
  let d := μ.size
  -- Define `F_μ ∈ ℚ(q,t)[Y₀, …, Y_{N-1}]` and its rescaled embedding `G_μ ∈ L[y₀, …, y_{N-1}]`
  let Fμ : MvPolynomial (Fin N) QQt := toPoly N (constShift (rhoPowerSum N) (Js μ))
  have hFdeg_sf : DegLE (constShift (rhoPowerSum N) (Js μ)) d :=
    degLE_constShift (rhoPowerSum N) (hJs.deg μ)
  have hFsym : Fμ.IsSymmetric := toPoly_isSymmetric N _
  have hFdeg : Fμ.totalDegree ≤ d := ShiftedInterp.totalDegree_toPoly_le hFdeg_sf
  have hFtop : homogeneousComponent d Fμ = toPoly N (macJ macQ macT Q μ) := by
    rw [← SymFun.toPoly_weightedHomogeneousComponent,
      weightedHomogeneousComponent_constShift _ (hJs.deg μ),
      KnopTopPart.shiftedMacJ_top_holds hQ hJs μ]
  let u : L := ι macT ^ (1 - (N : ℤ)) * alphaL * eps
  let v : L := ι macT ^ (1 - (N : ℤ))
  let Gμ : MvPolynomial (Fin N) L :=
    scaleL d • ShiftedInterp.affineSubst N u v (MvPolynomial.map ι Fμ)
  have hGsym : Gμ.IsSymmetric :=
    (ShiftedInterp.isSymmetric_affineSubst N u v (hFsym.map ι)).smul _
  have hGdeg : Gμ.totalDegree ≤ d :=
    (totalDegree_smul_le _ _).trans
      ((ShiftedInterp.totalDegree_affineSubst_le N u v _).trans
        ((totalDegree_map_le' _ _).trans hFdeg))
  -- Evaluation of `Gμ` at `macNode N κ` equals `scaleL d * ι(shiftedEval κ (Js μ))`
  have hGeval : ∀ κ : YoungDiagram, κ.length ≤ N →
      eval (macNode N κ) Gμ = scaleL d * ι (shiftedEval κ (Js μ)) := by
    intro κ hκ
    rw [eval_smul_eq, ShiftedInterp.eval_affineSubst, eval_map]
    have hpt : (fun i => u * macNode N κ i + v) = fun i => ι (MacCongruence.knopPoint N κ i) :=
      funext fun i => macNode_to_knopPoint hN κ i
    rw [hpt]
    have hcomp : eval₂ ι (fun i => ι (MacCongruence.knopPoint N κ i)) Fμ =
        ι (eval (MacCongruence.knopPoint N κ) Fμ) := by
      rw [← coe_eval₂Hom, ← RingHom.comp_apply]
      have : eval₂Hom ι (fun i => ι (MacCongruence.knopPoint N κ i)) =
          ι.comp (eval (MacCongruence.knopPoint N κ)) := by
        apply MvPolynomial.ringHom_ext <;> simp
      rw [this]
    rw [hcomp, eval_knopPoint hκ (Js μ)]
  -- Integrality of all coefficients of `Gμ` via Cramer's rule on `ydSet d`
  let : Fintype (ShiftedInterp.ydSet d) := Fintype.ofFinite _
  have : CharZero K := algebraRat.charZero _
  have : CharZero L := charZero_of_injective_algebraMap (by
    have h1 : (algebraMap ℚ L : ℚ → L) = (HahnSeries.C : K → L) ∘ (algebraMap ℚ K : ℚ → K) :=
      funext algebraMap_rat_L
    rw [h1]
    exact HahnSeries.C_injective.comp (algebraMap ℚ K).injective)
  obtain ⟨c, hcG⟩ := exists_expand_toPoly_ydSet (F := L) hGsym hGdeg
  let M : Matrix (ShiftedInterp.ydSet d) (ShiftedInterp.ydSet d) L :=
    fun κ lam => eval (macNode N κ.1) (toPoly N (pMon (ShiftedInterp.powOfYD lam.1) : SymFun L))
  have hMint : ∀ κ lam, IsInt (M κ lam) ∧
      res (M κ lam) = eval (node N κ.1) (toPoly N (pMon (ShiftedInterp.powOfYD lam.1) : SymFun K)) := by
    intro κ lam
    have htp := toPoly_pMon_isInt (N := N) (ShiftedInterp.powOfYD lam.1)
    have hev := eval_resPoly htp.1 (macNode_limit N κ.1)
    rw [htp.2] at hev
    exact hev
  -- Residue matrix `M.map res` has nonzero determinant by `eq_zero_of_eval_node`
  have hMdet : (M.map res).det ≠ 0 := by
    intro hdet0
    obtain ⟨w, hwne, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let fK : SymFun K := ∑ lam : ShiftedInterp.ydSet d,
      w lam • (pMon (ShiftedInterp.powOfYD lam.1) : SymFun K)
    have hfKdeg : ∀ ρ : PowType, coeff ρ fK ≠ 0 → ρ.size ≤ d := by
      intro ρ hρ
      rw [coeff_sum] at hρ
      obtain ⟨lam, _, hlam⟩ := Finset.exists_ne_zero_of_sum_ne_zero hρ
      rw [coeff_smul, smul_eq_mul, pMon, coeff_monomial] at hlam
      split_ifs at hlam with heq
      · rw [← heq, ShiftedInterp.size_powOfYD]; exact lam.2
      · simp at hlam
    have hGK0 : toPoly N fK = 0 := by
      refine eq_zero_of_eval_node (d := d) (toPoly_isSymmetric N fK) ?_ fun κ hκ => ?_
      · rw [map_sum]
        refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun lam _ => ?_)
        rw [map_smul]
        refine (totalDegree_smul_le _ _).trans ?_
        have hhom := isHomogeneous_toPoly N (f := (pMon (ShiftedInterp.powOfYD lam.1) : SymFun K))
          (n := lam.1.size) (by
            rw [← ShiftedInterp.size_powOfYD lam.1, pMon]
            exact isWeightedHomogeneous_monomial _ _ _ (by
              simp [Finsupp.weight_apply, PowType.size, Finsupp.sum, mul_comm]))
        exact hhom.totalDegree_le.trans lam.2
      · have hrow := congrFun hMw ⟨κ, hκ⟩
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
        rw [map_sum, map_sum, ← hrow]
        refine Finset.sum_congr rfl fun lam _ => ?_
        rw [map_smul, eval_smul_eq, Matrix.map_apply, (hMint ⟨κ, hκ⟩ lam).2, mul_comm]
    have hfK0 : fK = 0 := toPoly_injective_of_degLE hμN hfKdeg hGK0
    apply hwne
    funext lam
    have hcl := congrArg (coeff (ShiftedInterp.powOfYD lam.1)) hfK0
    rw [coeff_sum, coeff_zero, Finset.sum_eq_single lam] at hcl
    · simpa [pMon, coeff_monomial] using hcl
    · intro lam' _ hne
      have hpne : ShiftedInterp.powOfYD lam'.1 ≠ ShiftedInterp.powOfYD lam.1 :=
        fun e => hne (Subtype.ext (ShiftedInterp.powOfYD_injective e))
      simp [pMon, coeff_monomial, hpne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Apply Cramer's rule to `M.mulVec c = rhs`
  let rhs : ShiftedInterp.ydSet d → L := fun κ => eval (macNode N κ.1) Gμ
  have hMc : M.mulVec c = rhs := by
    funext κ
    simp only [rhs, hcG, map_sum, Matrix.mulVec, dotProduct, M]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [eval_smul_eq, mul_comm]
  have hrhs_int : ∀ κ : ShiftedInterp.ydSet d, IsInt (rhs κ) := by
    intro κ
    have hκlen : κ.1.length ≤ N := κ.1.length_le_size.trans (κ.2.trans hμN)
    rw [show rhs κ = scaleL d * ι (shiftedEval κ.1 (Js μ)) from hGeval κ.1 hκlen]
    exact (shiftedMacJ_eval_limit hQ hJs hP μ κ.1).1
  have hc_int : ∀ lam : ShiftedInterp.ydSet d, IsInt (c lam) :=
    isInt_of_mulVec_eq M (fun κ lam => (hMint κ lam).1) hMdet hrhs_int hMc
  have hG_int : ∀ m, IsInt (coeff m Gμ) := by
    intro m
    rw [hcG, coeff_sum]
    exact isInt_sum _ fun lam _ => by
      rw [coeff_smul, smul_eq_mul]
      exact (hc_int lam).mul ((toPoly_pMon_isInt _).1 m)
  -- Take `g := resPoly Gμ` and check the four properties
  refine ⟨resPoly Gμ, resPoly_isSymmetric hGsym,
    (totalDegree_resPoly_le Gμ).trans hGdeg, ?_, ?_⟩
  · -- Top homogeneous component equals `toPoly N (jackJ α P μ)`
    rw [homogeneousComponent_resPoly]
    have hGtop : homogeneousComponent d Gμ =
        (ι macT ^ ((1 - (N : ℤ)) * d) * (ι (macC macQ macT μ) / (-eps) ^ d)) •
          MvPolynomial.map ι (toPoly N (Q μ)) := by
      have hmapdeg : (MvPolynomial.map ι Fμ).totalDegree ≤ d :=
        (totalDegree_map_le' _ _).trans hFdeg
      have hmap_smul : ∀ (a : QQt) (p : MvPolynomial (Fin N) QQt),
          MvPolynomial.map ι (a • p) = ι a • MvPolynomial.map ι p := fun a p => by
        rw [smul_eq_C_mul, map_mul, map_C, smul_eq_C_mul]
      rw [map_smul, homogeneousComponent_affineSubst u v hmapdeg,
        show homogeneousComponent d (MvPolynomial.map ι Fμ) =
            MvPolynomial.map ι (homogeneousComponent d Fμ) from by
          ext m; simp [coeff_homogeneousComponent, coeff_map]; split_ifs <;> simp,
        hFtop, macJ, map_smul, hmap_smul, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul,
        smul_eq_C_mul, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      congr 2
      dsimp only [u, scaleL]
      rw [mul_pow, mul_pow, ← zpow_natCast (ι macT ^ (1 - (N : ℤ))), ← zpow_mul,
        show (-eps) ^ d = (-1 : L) ^ d * eps ^ d by rw [← mul_pow]; congr 1; ring]
      have h1 : (-1 : L) ^ d ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      have h2 : alphaL ^ d ≠ 0 := pow_ne_zero _ alphaL_ne_zero
      have h3 : eps ^ d ≠ 0 := pow_ne_zero _ eps_ne_zero
      rw [show 2 * d = d + d by omega, pow_add]
      field_simp
    rw [hGtop]
    have hT := isInt_iota_macT_zpow ((1 - (N : ℤ)) * d)
    have hC := macC_div_neg_eps_limit μ
    have hQpoly := map_iota_toPoly_macP hQ N μ
    ext m
    rw [coeff_resPoly, coeff_smul, smul_eq_mul, res_mul (hT.1.mul hC.1) (hQpoly.1 m),
      res_mul hT.1 hC.1, hT.2, one_mul, hC.2, ← coeff_resPoly, hQpoly.2,
      jackJ, hPQ, map_smul, coeff_smul, smul_eq_mul]
  · -- Evaluation at `node N κ` equals `shiftedJ P μ κ`
    intro κ hκ
    have hev := eval_resPoly hG_int (macNode_limit N κ)
    rw [← hev.2, hGeval κ hκ]
    exact (shiftedMacJ_eval_limit hQ hJs hP μ κ).2

/-- **Lassalle's shift theorem in finitely many variables.** For the Jack family `P` over `ℚ(α)`,
the shift of a homogeneous symmetric function `f` of degree `d ≤ N` is given on partitions with at
most `N` rows by a symmetric polynomial in the variables of `node`, of degree at most `d` and with
top part `f`. By linearity this follows from `exists_shiftPoly_jackJ`. The comparison with
Lassalle's statement is at `ShiftedJack.lassalle_math_0703487v2_sec_3_shift_top_part`. -/
theorem hasShiftPolynomial_holds {P : YoungDiagram → SymFun K} (hP : IsJackP α P) :
    HasShiftPolynomial P := by
  intro N d hN hdN f hf
  have hbasis : ∀ μ ∈ sizeEq d,
      ∃ g : NodePoly N, g.IsSymmetric ∧ g.totalDegree ≤ d ∧
        homogeneousComponent d g = toPoly N (jackJ α P μ) ∧
        ∀ κ : YoungDiagram, κ.length ≤ N → eval (node N κ) g = shiftedJ P μ κ := by
    intro μ hμ
    have hsz : μ.size = d := mem_sizeEq.mp hμ
    simpa [hsz] using exists_shiftPoly_jackJ hP hN (hsz.le.trans hdN)
  choose g hg_sym hg_deg hg_top hg_val using hbasis
  let c : YoungDiagram → K := fun μ => jackForm α f (jackJ α P μ) / jackNorm α μ
  let G : NodePoly N := ∑ μ ∈ sizeEq d, if hμ : μ ∈ sizeEq d then c μ • g μ hμ else 0
  have hf_eq : f = ∑ μ ∈ sizeEq d, c μ • jackJ α P μ := UnionCorr.GrojProofs.eq_sum_J hP hf
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · refine isSymmetric_finsetSum _ _ fun μ hμ => ?_
    simp only [hμ, ↓reduceDIte]
    exact (hg_sym μ hμ).smul _
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun μ hμ => ?_)
    simp only [hμ, ↓reduceDIte]
    exact (totalDegree_smul_le _ _).trans (hg_deg μ hμ)
  · rw [hf_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    simp only [hμ, ↓reduceDIte]
    rw [map_smul, map_smul, hg_top μ hμ]
  · intro κ hκ
    rw [hf_eq, map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    simp only [hμ, ↓reduceDIte]
    rw [eval_smul_eq, map_smul, Pi.smul_apply, smul_eq_mul,
      hg_val μ hμ κ hκ, shiftedJ]

end LassalleProof
end ShiftedJack
