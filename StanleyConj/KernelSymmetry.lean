import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination

/-!
# Symmetry of the kernel sum for Macdonald's operator `D_n^1`

For a field `K`, `t ∈ K` and `x, y : Fin n → K`, put
`A_i(x; t) = Π_{j ≠ i} (t x_i - x_j) / (x_i - x_j)` (Macdonald VI (3.5)) and
`S(x, y) = Σ_i A_i(x; t) Π_j (1 - x_i y_j) / (1 - t x_i y_j)`.
This file proves the symmetry `S(x, y) = S(y, x)` (`kernelSum_symm`) by Lagrange interpolation.
It is used in `KernelIdentity.lean` for the proof of the kernel identity Macdonald VI (3.12) for
`r = 1`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995),
VI (3.5) for `A_i(x; t)` (p. 315).

* `Lagrange.sum_div_prod_sub_eq_coeff`: for distinct nodes `a_l`, `l ∈ s`, and a polynomial `f`
  of degree `< #s`, `Σ_l f(a_l) / Π_{l' ≠ l} (a_l - a_l')` is the coefficient of `X^(#s - 1)`
  in `f`.
* `kernelSum_symm`: `S(x, y) = S(y, x)` when `t ≠ 0`, `x` and `y` are injective, all `x_i` and
  `y_j` are nonzero, and all `1 - t x_i y_j` are nonzero.

Proof for `t ≠ 1`. Apply `Lagrange.sum_div_prod_sub_eq_coeff` to the monic polynomial
`f(z) = Π_k (z - x_k / t) Π_j (z - 1 / y_j)` of degree `2n` and the `2n + 1` distinct nodes
`0`, `x_i`, `1 / (t y_j)`. The term of the node `0` is `1`, the term of `x_i` is
`(t - 1) A_i(x; t) Π_j (1 - x_i y_j) / (1 - t x_i y_j)`, and the term of `1 / (t y_j)` is
`(1 - t) A_j(y; t) Π_i (1 - y_j x_i) / (1 - t y_j x_i)`. Hence
`1 + (t - 1) S(x, y) + (1 - t) S(y, x) = 1`. For `t = 1` every `A_i` and every factor of the
products is `1`, so both sides equal `n`.
-/

open Finset Polynomial

namespace Lagrange

variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → F}

/-- The coefficient of `X^(#s - 1)` in `Lagrange.basis s v i` is
`nodalWeight s v i = Π_{j ∈ s, j ≠ i} (v i - v j)⁻¹`. -/
theorem coeff_basis_card_sub_one {i : ι} (hi : i ∈ s) :
    (Lagrange.basis s v i).coeff (s.card - 1) = nodalWeight s v i := by
  rw [basis_eq_prod_sub_inv_mul_nodal_div hi, ← nodal_erase_eq_nodal_div hi, coeff_C_mul,
    ← card_erase_of_mem hi, ← natDegree_nodal (s := s.erase i) (v := v),
    nodal_monic.coeff_natDegree, mul_one]

/-- For `v` injective on `s` and a polynomial `f` of degree `< #s`,
`Σ_{l ∈ s} f(v l) / Π_{l' ∈ s, l' ≠ l} (v l - v l')` is the coefficient of `X^(#s - 1)`
in `f`. -/
theorem sum_div_prod_sub_eq_coeff (hvs : Set.InjOn v s) {f : F[X]} (hf : f.degree < s.card) :
    ∑ i ∈ s, f.eval (v i) / ∏ j ∈ s.erase i, (v i - v j) = f.coeff (s.card - 1) := by
  conv_rhs => rw [eq_interpolate hvs hf]
  rw [interpolate_apply, finsetSum_coeff]
  refine sum_congr rfl fun i hi => ?_
  rw [coeff_C_mul, coeff_basis_card_sub_one hi, nodalWeight, prod_inv_distrib, div_eq_mul_inv]

/-- For `v` injective on `s`, a finset `r` with `#r + 1 = #s` and `w : κ → F`,
`Σ_{l ∈ s} Π_{k ∈ r} (v l - w k) / Π_{l' ∈ s, l' ≠ l} (v l - v l') = 1`. -/
theorem sum_prod_sub_div_prod_sub_eq_one {κ : Type*} (hvs : Set.InjOn v s) (r : Finset κ)
    (w : κ → F) (hr : r.card + 1 = s.card) :
    ∑ i ∈ s, (∏ k ∈ r, (v i - w k)) / ∏ j ∈ s.erase i, (v i - v j) = 1 := by
  have h := sum_div_prod_sub_eq_coeff hvs (f := nodal r w)
    (by rw [degree_nodal, ← hr]; exact_mod_cast Nat.lt_succ_self _)
  simp only [eval_nodal] at h
  rw [h, ← hr, Nat.add_sub_cancel, ← natDegree_nodal (s := r) (v := w)]
  exact nodal_monic.coeff_natDegree

end Lagrange

namespace Finset

/-- `Π_{b ≠ a} g b = Π_b (if b = a then 1 else g b)`. -/
theorem prod_univ_erase_eq_prod_ite {α M : Type*} [Fintype α] [DecidableEq α] [CommMonoid M]
    (g : α → M) (a : α) : ∏ b ∈ univ.erase a, g b = ∏ b, if b = a then 1 else g b := by
  rw [← prod_erase univ (f := fun b => if b = a then 1 else g b) (a := a) (if_pos rfl)]
  exact prod_congr rfl fun b hb => (if_neg (ne_of_mem_erase hb)).symm

variable {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [CommMonoid M]

/-- The product over `Option (α ⊕ β)` without `none`. -/
theorem prod_univ_erase_none (g : Option (α ⊕ β) → M) :
    ∏ b ∈ univ.erase none, g b = (∏ a, g (some (Sum.inl a))) * ∏ b, g (some (Sum.inr b)) := by
  rw [prod_univ_erase_eq_prod_ite, Fintype.prod_option, Fintype.prod_sum_type]
  simp

/-- The product over `Option (α ⊕ β)` without `some (inl i)`. -/
theorem prod_univ_erase_some_inl (g : Option (α ⊕ β) → M) (i : α) :
    ∏ b ∈ univ.erase (some (Sum.inl i)), g b =
      g none * ((∏ a ∈ univ.erase i, g (some (Sum.inl a))) * ∏ b, g (some (Sum.inr b))) := by
  rw [prod_univ_erase_eq_prod_ite, Fintype.prod_option, Fintype.prod_sum_type,
    prod_univ_erase_eq_prod_ite]
  simp

/-- The product over `Option (α ⊕ β)` without `some (inr j)`. -/
theorem prod_univ_erase_some_inr (g : Option (α ⊕ β) → M) (j : β) :
    ∏ b ∈ univ.erase (some (Sum.inr j)), g b =
      g none * ((∏ a, g (some (Sum.inl a))) * ∏ b ∈ univ.erase j, g (some (Sum.inr b))) := by
  rw [prod_univ_erase_eq_prod_ite, Fintype.prod_option, Fintype.prod_sum_type,
    prod_univ_erase_eq_prod_ite]
  simp

end Finset

section Kernel

variable {K : Type*} [Field K] {n : ℕ}

/-- Macdonald VI (3.5) for `r = 1`: `A_i(x; t) = Π_{j ≠ i} (t x_i - x_j) / (x_i - x_j)`. -/
def kernelCoeff (t : K) (x : Fin n → K) (i : Fin n) : K :=
  ∏ j ∈ univ.erase i, (t * x i - x j) / (x i - x j)

/-- `S(x, y) = Σ_i A_i(x; t) Π_j (1 - x_i y_j) / (1 - t x_i y_j)`, with `A_i(x; t)` the
coefficient `kernelCoeff t x i` of Macdonald VI (3.5). -/
def kernelSum (t : K) (x y : Fin n → K) : K :=
  ∑ i, kernelCoeff t x i * ∏ j, (1 - x i * y j) / (1 - t * x i * y j)

/-- The `2n + 1` nodes `0`, `x_i`, `1 / (t y_j)`. -/
def kernelNode (t : K) (x y : Fin n → K) : Option (Fin n ⊕ Fin n) → K
  | none => 0
  | some (Sum.inl i) => x i
  | some (Sum.inr j) => (t * y j)⁻¹

/-- The `2n` roots `x_k / t`, `1 / y_j` of the monic polynomial
`Π_k (z - x_k / t) Π_j (z - 1 / y_j)`. -/
def kernelRoot (t : K) (x y : Fin n → K) : Fin n ⊕ Fin n → K
  | Sum.inl k => x k / t
  | Sum.inr j => (y j)⁻¹

variable {t : K} {x y : Fin n → K}

/-- The nodes `0`, `x_i`, `1 / (t y_j)` are distinct. -/
theorem kernelNode_injective (ht : t ≠ 0) (hx : Function.Injective x)
    (hy : Function.Injective y) (hx0 : ∀ i, x i ≠ 0) (hy0 : ∀ j, y j ≠ 0)
    (hxy : ∀ i j, 1 - t * x i * y j ≠ 0) : Function.Injective (kernelNode t x y) := by
  rintro (_ | i | j) (_ | i' | j') h <;> simp only [kernelNode] at h
  · rfl
  · exact absurd h.symm (hx0 i')
  · exact absurd h.symm (inv_ne_zero (mul_ne_zero ht (hy0 j')))
  · exact absurd h (hx0 i)
  · rw [hx h]
  · refine absurd ?_ (hxy i j')
    rw [h, mul_right_comm t, mul_inv_cancel₀ (mul_ne_zero ht (hy0 j')), sub_self]
  · exact absurd h (inv_ne_zero (mul_ne_zero ht (hy0 j)))
  · refine absurd ?_ (hxy i' j)
    rw [← h, mul_right_comm t, mul_inv_cancel₀ (mul_ne_zero ht (hy0 j)), sub_self]
  · rw [inv_inj, mul_right_inj' ht] at h
    rw [hy h]

/-- The term of the node `0` is `1`. -/
theorem kernelNode_term_none (ht : t ≠ 0) (hx0 : ∀ i, x i ≠ 0) (hy0 : ∀ j, y j ≠ 0) :
    (∏ k, (kernelNode t x y none - kernelRoot t x y k)) /
      ∏ l ∈ univ.erase none, (kernelNode t x y none - kernelNode t x y l) = 1 := by
  rw [prod_univ_erase_none, Fintype.prod_sum_type]
  simp only [kernelNode, kernelRoot]
  have e1 : ∏ k, (0 - x k / t) = (∏ k, (0 - x k)) * t⁻¹ ^ n := by
    rw [← Fin.prod_const n t⁻¹, ← prod_mul_distrib]
    exact prod_congr rfl fun k _ => by ring
  have e2 : ∏ j, (0 - (t * y j)⁻¹) = (∏ j, (0 - (y j)⁻¹)) * t⁻¹ ^ n := by
    rw [← Fin.prod_const n t⁻¹, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by ring
  have hX : ∏ k, (0 - x k) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ => by rw [zero_sub, neg_ne_zero]; exact hx0 k
  have hY : ∏ j, (0 - (y j)⁻¹) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => by rw [zero_sub, neg_ne_zero]; exact inv_ne_zero (hy0 j)
  rw [e1, e2, div_eq_one_iff_eq (mul_ne_zero hX (mul_ne_zero hY (pow_ne_zero _ (inv_ne_zero ht))))]
  ring

/-- The term of the node `x_i` is `(t - 1) A_i(x; t) Π_j (1 - x_i y_j) / (1 - t x_i y_j)`. -/
theorem kernelNode_term_inl (ht : t ≠ 0) (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (hy0 : ∀ j, y j ≠ 0) (hxy : ∀ i j, 1 - t * x i * y j ≠ 0) (i : Fin n) :
    (∏ k, (kernelNode t x y (some (Sum.inl i)) - kernelRoot t x y k)) /
      ∏ l ∈ univ.erase (some (Sum.inl i)),
        (kernelNode t x y (some (Sum.inl i)) - kernelNode t x y l) =
      (t - 1) * (kernelCoeff t x i * ∏ j, (1 - x i * y j) / (1 - t * x i * y j)) := by
  rw [prod_univ_erase_some_inl, Fintype.prod_sum_type]
  simp only [kernelNode, kernelRoot, kernelCoeff]
  have hne : ∀ k ∈ univ.erase i, x i - x k ≠ 0 := fun k hk =>
    sub_ne_zero.mpr fun h => ne_of_mem_erase hk (hx h).symm
  have hne' : ∀ j, x i - (t * y j)⁻¹ ≠ 0 := fun j => sub_ne_zero.mpr fun h => hxy i j (by
    rw [h, mul_right_comm t, mul_inv_cancel₀ (mul_ne_zero ht (hy0 j)), sub_self])
  have hcard : (univ.erase i).card + 1 = n := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    have := i.pos
    omega
  have e1 : ∏ k, (x i - x k / t) = x i * (t - 1) * t⁻¹ *
      ((∏ k ∈ univ.erase i, (x i - x k)) * (∏ k ∈ univ.erase i, (t * x i - x k) / (x i - x k)) *
        t⁻¹ ^ (univ.erase i).card) := by
    rw [← mul_prod_erase univ (fun k => x i - x k / t) (mem_univ i), ← prod_const,
      ← prod_mul_distrib, ← prod_mul_distrib]
    congr 1
    · field_simp
    · exact prod_congr rfl fun k hk => by
        field_simp [hne k hk]
  have e2 : ∏ j, (x i - (y j)⁻¹) = (∏ j, (x i - (t * y j)⁻¹)) *
      (∏ j, (1 - x i * y j) / (1 - t * x i * y j)) * t ^ n := by
    rw [← Fin.prod_const n t, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by
      have hd : 1 - x i * y j * t ≠ 0 := by
        rw [mul_comm (x i * y j), ← mul_assoc]
        exact hxy i j
      field_simp [hd, hy0 j]
      ring
  have key : t⁻¹ * t⁻¹ ^ (univ.erase i).card * t ^ n = 1 := by
    have htn : t ^ n = t ^ (univ.erase i).card * t := by rw [← pow_succ, hcard]
    rw [htn, inv_pow, ← mul_inv, mul_comm t, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ ht) ht)]
  rw [e1, e2, sub_zero, div_eq_iff (mul_ne_zero (hx0 i)
    (mul_ne_zero (prod_ne_zero_iff.mpr hne) (prod_ne_zero_iff.mpr fun j _ => hne' j)))]
  linear_combination (x i * (t - 1) * (∏ k ∈ univ.erase i, (x i - x k)) *
    (∏ k ∈ univ.erase i, (t * x i - x k) / (x i - x k)) * (∏ j, (x i - (t * y j)⁻¹)) *
    ∏ j, (1 - x i * y j) / (1 - t * x i * y j)) * key

/-- The term of the node `1 / (t y_j)` is
`(1 - t) A_j(y; t) Π_i (1 - y_j x_i) / (1 - t y_j x_i)`. -/
theorem kernelNode_term_inr (ht : t ≠ 0) (hy : Function.Injective y) (hy0 : ∀ j, y j ≠ 0)
    (hxy : ∀ i j, 1 - t * x i * y j ≠ 0) (j : Fin n) :
    (∏ k, (kernelNode t x y (some (Sum.inr j)) - kernelRoot t x y k)) /
      ∏ l ∈ univ.erase (some (Sum.inr j)),
        (kernelNode t x y (some (Sum.inr j)) - kernelNode t x y l) =
      (1 - t) * (kernelCoeff t y j * ∏ i, (1 - y j * x i) / (1 - t * y j * x i)) := by
  rw [prod_univ_erase_some_inr, Fintype.prod_sum_type]
  simp only [kernelNode, kernelRoot, kernelCoeff]
  have hne : ∀ j' ∈ univ.erase j, y j - y j' ≠ 0 := fun j' hj' =>
    sub_ne_zero.mpr fun h => ne_of_mem_erase hj' (hy h).symm
  have hxy' : ∀ k, 1 - t * y j * x k ≠ 0 := fun k => by
    rw [mul_right_comm]
    exact hxy k j
  have hyj : y j ≠ 0 := hy0 j
  have hb : (t * y j)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero ht hyj)
  have hne1 : ∀ k, (t * y j)⁻¹ - x k ≠ 0 := fun k => sub_ne_zero.mpr fun h => hxy k j (by
    rw [← h, mul_right_comm t, mul_inv_cancel₀ (mul_ne_zero ht (hy0 j)), sub_self])
  have hne2 : ∀ j' ∈ univ.erase j, (t * y j)⁻¹ - (t * y j')⁻¹ ≠ 0 := fun j' hj' =>
    sub_ne_zero.mpr fun h => ne_of_mem_erase hj' (hy (mul_left_cancel₀ ht (inv_inj.mp h))).symm
  have e1 : ∏ k, ((t * y j)⁻¹ - x k / t) =
      (∏ k, ((t * y j)⁻¹ - x k)) * ∏ k, (1 - y j * x k) / (1 - t * y j * x k) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun k _ => by
      field_simp [hxy' k]
  have e2 : ∏ j', ((t * y j)⁻¹ - (y j')⁻¹) = (t * y j)⁻¹ * (1 - t) *
      ((∏ j' ∈ univ.erase j, ((t * y j)⁻¹ - (t * y j')⁻¹)) *
        ∏ j' ∈ univ.erase j, (t * y j - y j') / (y j - y j')) := by
    rw [← mul_prod_erase univ (fun j' => (t * y j)⁻¹ - (y j')⁻¹) (mem_univ j),
      ← prod_mul_distrib]
    congr 1
    · field_simp
    · exact prod_congr rfl fun j' hj' => by
        have hj0 : y j' ≠ 0 := hy0 j'
        field_simp [hne j' hj', hj0]
        ring
  rw [e1, e2, sub_zero, div_eq_iff (mul_ne_zero hb
    (mul_ne_zero (prod_ne_zero_iff.mpr fun k _ => hne1 k) (prod_ne_zero_iff.mpr hne2)))]
  ring

/-- `1 + ((t - 1) S(x, y) + (1 - t) S(y, x)) = 1`: the sum of the terms of all `2n + 1`
nodes. -/
theorem kernelSum_node_identity (ht : t ≠ 0) (hx : Function.Injective x)
    (hy : Function.Injective y) (hx0 : ∀ i, x i ≠ 0) (hy0 : ∀ j, y j ≠ 0)
    (hxy : ∀ i j, 1 - t * x i * y j ≠ 0) :
    1 + ((t - 1) * kernelSum t x y + (1 - t) * kernelSum t y x) = 1 := by
  have h := Lagrange.sum_prod_sub_div_prod_sub_eq_one
    (kernelNode_injective ht hx hy hx0 hy0 hxy).injOn univ (kernelRoot t x y)
    (by rw [card_univ, card_univ, Fintype.card_option])
  rw [Fintype.sum_option, Fintype.sum_sum_type, kernelNode_term_none ht hx0 hy0] at h
  simp only [kernelNode_term_inl ht hx hx0 hy0 hxy, kernelNode_term_inr ht hy hy0 hxy,
    ← mul_sum] at h
  exact h

/-- For `t = 1` and `x` injective with `1 - x_i y_j ≠ 0`, `S(x, y) = n`. -/
theorem kernelSum_one (hx : Function.Injective x) (hxy : ∀ i j, 1 - x i * y j ≠ 0) :
    kernelSum 1 x y = n := by
  have hA : ∀ i, kernelCoeff 1 x i = 1 := fun i => prod_eq_one fun j hj => by
    rw [one_mul]
    exact div_self (sub_ne_zero.mpr fun h => ne_of_mem_erase hj (hx h).symm)
  have hP : ∀ i, ∏ j, (1 - x i * y j) / (1 - 1 * x i * y j) = 1 := fun i =>
    prod_eq_one fun j _ => by
      rw [one_mul]
      exact div_self (hxy i j)
  simp only [kernelSum, hA, hP, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `S(x, y) = S(y, x)` when `t ≠ 0`, `x` and `y` are injective, all `x_i` and `y_j` are nonzero,
and all `1 - t x_i y_j` are nonzero. It is used in the kernel identity Macdonald VI (3.12) for
`r = 1`. -/
theorem kernelSum_symm (ht : t ≠ 0) (hx : Function.Injective x) (hy : Function.Injective y)
    (hx0 : ∀ i, x i ≠ 0) (hy0 : ∀ j, y j ≠ 0) (hxy : ∀ i j, 1 - t * x i * y j ≠ 0) :
    kernelSum t x y = kernelSum t y x := by
  rcases eq_or_ne t 1 with rfl | h1
  · rw [kernelSum_one hx fun i j => by simpa only [one_mul] using hxy i j,
      kernelSum_one hy fun j i => by
        rw [mul_comm]
        simpa only [one_mul] using hxy i j]
  · have h' : (t - 1) * (kernelSum t x y - kernelSum t y x) = 0 := by
      linear_combination kernelSum_node_identity ht hx hy hx0 hy0 hxy
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr h1))

end Kernel
