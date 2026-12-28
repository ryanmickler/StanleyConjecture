import StanleyConj.ShiftedTableau
import StanleyConj.SchurFacts
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Double Schur polynomials and their structure coefficients

This is the first of two modules proving `ShiftedJack.Molev.molev_0704_0065v3_thm_2_1_double_lr`,
the part of Molev's double Littlewood–Richardson rule that the library uses. The combinatorial part
is in `ShiftedMolevRule.lean`. Neither module uses an admitted result.

For a sequence `b` and a diagram `ρ` with at most `n` rows let `s_ρ(x‖b)` be the double Schur
polynomial in `n` variables, `facSchurTab b n ρ`. For two sequences `a` and `b` the coefficients
`c^λ_{μν}(a, b)`, `doubleLRCoeff n μ ν hμ hν a b`, are defined by
`s_μ(x‖b) s_ν(x‖a) = Σ_λ c^λ_{μν}(a, b) s_λ(x‖a)`.
This module proves the two properties that determine them when `a` consists of independent
variables: their values for `λ = ν` and a recurrence in `|λ| - |ν|`.

**Sources.** A. I. Molev, *Littlewood–Richardson polynomials*, J. Algebra 321 (2009),
[arXiv:0704.0065v3](https://arxiv.org/pdf/0704.0065v3#page=8), §2, pp. 8–9, and A. I. Molev and
B. E. Sagan, *A Littlewood–Richardson rule for factorial Schur functions*, Trans. Amer. Math. Soc.
351 (1999), [arXiv:q-alg/9707028v1](https://arxiv.org/pdf/q-alg/9707028v1#page=4), §§2–3. We cite
the page numbers printed in these versions. Our `μ`, `ν` and `λ` are Molev's `λ`, `μ` and `ν`. Rows,
columns and tableau entries are numbered from zero, and the indices of `a` and `b` are Molev's.

## Contents

1. **Two formulas for `s_ρ(x‖b)` (`vandermonde_mul_facSchurTab`).** We define `s_ρ(x‖b)` as the sum
   (1.9) of Molev over reverse tableaux of shape `ρ`. Its product with the Vandermonde polynomial is
   the alternant `facSchurDet b n ρ`. The proof is by induction on `n`. Both sides satisfy the same
   branching rule, a sum over the diagrams `θ` for which `ρ / θ` is a horizontal strip.
2. **Vanishing (`facSchurTab_eval_zero_of_not_le`, `facSchurTab_eval_self_ne_zero`).** Let `a_ρ` be
   the point with coordinates `a_{i-ρ_i}` for `i = 1, …, n`. Then `s_μ(a_ρ‖a) = 0` unless `μ ⊆ ρ`,
   and `s_ρ(a_ρ‖a) ≠ 0`. The sequence `a` is assumed injective.
3. **Expansion (`exists_facSchur_expansion`, `facSchur_expansion_unique`).** Every symmetric
   polynomial in `n` variables is a linear combination of the polynomials `s_ρ(x‖a)`. The
   coefficients are unique if `a` is injective. This defines `doubleLRCoeff`.
4. **Adding one box (`facSchurTab_pieri`).** For `|a_μ| = Σ_i a_{i-μ_i}`,
   `(Σ_i x_i - |a_μ|) s_μ(x‖a) = Σ_{μ⁺} s_{μ⁺}(x‖a)`, where `μ⁺` runs over the diagrams with at most
   `n` rows obtained from `μ` by adding a box.
5. **Initial values and recurrence (`doubleLRCoeff_self`, `doubleLRCoeff_rec`).** The first is
   `c^ν_{μν}(a, b) = s_μ(a_ν‖b)`. The second is Molev's (2.5):
   `(|a_λ| - |a_ν|) c^λ_{μν} = Σ_{ν⁺} c^λ_{μν⁺} - Σ_{λ⁻} c^{λ⁻}_{μν}`,
   where `ν⁺` runs over the diagrams obtained from `ν` by adding a box and `λ⁻` over those obtained
   from `λ` by removing a box. For the sequence `genA` of independent variables, `|a_λ| ≠ |a_ν|` for
   `λ ≠ ν` (`nodeSum_genA_ne_of_ne`).
-/

noncomputable section

open YoungDiagram Finset MvPolynomial
open scoped Classical

namespace ShiftedJack.Molev.Proof

/-! ### Generic parameters and interpolation nodes -/

/-- The polynomial ring over `ℚ` in two sequences of variables indexed by `ℤ`. The first sequence is
used for the generic parameters `a`. -/
abbrev ParamR := MvPolynomial (ℤ ⊕ ℤ) ℚ

/-- The fraction field of `ParamR`. We work over it to divide by the differences `|a_λ| - |a_ν|`. -/
abbrev ParamF := FractionRing ParamR

/-- The generic parameter sequence `a`, given by the first sequence of variables of `ParamR`. -/
def genA (k : ℤ) : ParamF :=
  algebraMap ParamR ParamF (MvPolynomial.X (Sum.inl k))

/-- The sequence `genA` is injective. -/
theorem genA_injective : Function.Injective genA := by
  intro k m h
  have hR : (MvPolynomial.X (Sum.inl k) : ParamR) = MvPolynomial.X (Sum.inl m) :=
    IsFractionRing.injective ParamR ParamF h
  have hc := congrArg (MvPolynomial.coeff (Finsupp.single (Sum.inl k) 1)) hR
  simp only [MvPolynomial.coeff_X] at hc
  by_contra hne
  have hne' : (Finsupp.single (Sum.inl m) 1 : (ℤ ⊕ ℤ) →₀ ℕ) ≠ Finsupp.single (Sum.inl k) 1 := by
    intro heq
    have := congrArg (fun f : (ℤ ⊕ ℤ) →₀ ℕ => f (Sum.inl k)) heq
    simp [hne] at this
  simp [hne'] at hc

/-- The interpolation node `a_ρ`, with coordinates `a_{i + 1 - ρ_i}` for `i = 0, …, n - 1`. -/
def nodeA {K : Type*} [CommRing K] (a : ℤ → K) (n : ℕ) (ρ : YoungDiagram) : Fin n → K :=
  fun i => a ((i.val : ℤ) + 1 - (ρ.rowLen i.val : ℤ))

/-- The sum `|a_ρ|` of the coordinates of the node `a_ρ`. -/
def nodeSum {K : Type*} [CommRing K] (a : ℤ → K) (n : ℕ) (ρ : YoungDiagram) : K :=
  ∑ i : Fin n, nodeA a n ρ i

/-- The indices `i + 1 - ρ_i` are strictly increasing in `i`. -/
theorem nodeIndex_strictMono (ρ : YoungDiagram) :
    StrictMono (fun i : ℕ => (i : ℤ) + 1 - (ρ.rowLen i : ℤ)) := by
  intro i j hij
  dsimp only
  have hanti : ρ.rowLen j ≤ ρ.rowLen i := ρ.rowLen_anti i j hij.le
  omega

/-- For the generic sequence `a`, distinct diagrams with at most `n` rows have distinct node sums
`|a_ρ|`. -/
theorem nodeSum_genA_ne_of_ne {n : ℕ} {ρ σ : YoungDiagram}
    (hρ : ρ.length ≤ n) (hσ : σ.length ≤ n) (hne : ρ ≠ σ) :
    nodeSum genA n ρ ≠ nodeSum genA n σ := by
  intro heq
  have hR : (∑ i : Fin n, (MvPolynomial.X (Sum.inl ((i.val : ℤ) + 1 - ρ.rowLen i.val)) : ParamR)) =
      ∑ i : Fin n, (MvPolynomial.X (Sum.inl ((i.val : ℤ) + 1 - σ.rowLen i.val)) : ParamR) := by
    apply IsFractionRing.injective ParamR ParamF
    simpa only [map_sum, nodeSum, nodeA, genA] using heq
  have hidx_eq : ∀ m : ℤ,
      (∃ i : Fin n, (i.val : ℤ) + 1 - ρ.rowLen i.val = m) ↔
      (∃ i : Fin n, (i.val : ℤ) + 1 - σ.rowLen i.val = m) := by
    intro m
    have hc := congrArg (MvPolynomial.coeff (Finsupp.single (Sum.inl m) 1)) hR
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_X] at hc
    have hcard (τ : YoungDiagram) :
        (∑ i : Fin n,
          if (Finsupp.single (Sum.inl ((i.val : ℤ) + 1 - τ.rowLen i.val)) 1 : (ℤ ⊕ ℤ) →₀ ℕ) =
            Finsupp.single (Sum.inl m) 1 then (1 : ℚ) else 0) =
          if ∃ i : Fin n, (i.val : ℤ) + 1 - τ.rowLen i.val = m then 1 else 0 := by
      split_ifs with hex
      · obtain ⟨i₀, hi₀⟩ := hex
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀]
        · intro j _ hji
          have hne_idx : (j.val : ℤ) + 1 - τ.rowLen j.val ≠ m := by
            rw [← hi₀]
            exact (nodeIndex_strictMono τ).injective.ne (Fin.val_ne_of_ne hji)
          have hne_f : (Finsupp.single (Sum.inl ((j.val : ℤ) + 1 - τ.rowLen j.val)) 1 :
              (ℤ ⊕ ℤ) →₀ ℕ) ≠ Finsupp.single (Sum.inl m) 1 := by
            intro hf
            have := congrArg (fun f : (ℤ ⊕ ℤ) →₀ ℕ => f (Sum.inl m)) hf
            simp [hne_idx] at this
          simp [hne_f]
        · intro hmem; exact (hmem (mem_univ i₀)).elim
      · apply Finset.sum_eq_zero
        intro j _
        have hne_idx : (j.val : ℤ) + 1 - τ.rowLen j.val ≠ m := fun h => hex ⟨j, h⟩
        have hne_f : (Finsupp.single (Sum.inl ((j.val : ℤ) + 1 - τ.rowLen j.val)) 1 :
            (ℤ ⊕ ℤ) →₀ ℕ) ≠ Finsupp.single (Sum.inl m) 1 := by
          intro hf
          have := congrArg (fun f : (ℤ ⊕ ℤ) →₀ ℕ => f (Sum.inl m)) hf
          simp [hne_idx] at this
        simp [hne_f]
    rw [hcard ρ, hcard σ] at hc
    split_ifs at hc with h1 h2 h2
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · norm_num at hc
    · norm_num at hc
    · exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
  have hrow : ∀ i : Fin n, ρ.rowLen i.val = σ.rowLen i.val := by
    have hfun : (fun i : Fin n => (i.val : ℤ) + 1 - ρ.rowLen i.val) =
        (fun i : Fin n => (i.val : ℤ) + 1 - σ.rowLen i.val) := by
      have h1 : StrictMono (fun i : Fin n => (i.val : ℤ) + 1 - ρ.rowLen i.val) :=
        fun a b hab => nodeIndex_strictMono ρ hab
      have h2 : StrictMono (fun i : Fin n => (i.val : ℤ) + 1 - σ.rowLen i.val) :=
        fun a b hab => nodeIndex_strictMono σ hab
      have hrange : Set.range (fun i : Fin n => (i.val : ℤ) + 1 - ρ.rowLen i.val) =
          Set.range (fun i : Fin n => (i.val : ℤ) + 1 - σ.rowLen i.val) := by
        ext m; exact hidx_eq m
      funext i
      have hlt_eq : ∀ k : ℕ, (hk : k < n) →
          (k : ℤ) + 1 - ρ.rowLen k = (k : ℤ) + 1 - σ.rowLen k := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro hk
          let fk : Fin n := ⟨k, hk⟩
          have hmem1 : (k : ℤ) + 1 - ρ.rowLen k ∈
              Set.range (fun i : Fin n => (i.val : ℤ) + 1 - σ.rowLen i.val) :=
            hrange ▸ ⟨fk, rfl⟩
          have hmem2 : (k : ℤ) + 1 - σ.rowLen k ∈
              Set.range (fun i : Fin n => (i.val : ℤ) + 1 - ρ.rowLen i.val) :=
            hrange.symm ▸ ⟨fk, rfl⟩
          obtain ⟨j1, hj1⟩ := hmem1
          obtain ⟨j2, hj2⟩ := hmem2
          have hj1_ge : k ≤ j1.val := by
            by_contra hlt
            push Not at hlt
            have he := ih j1.val hlt j1.isLt
            have : (j1.val : ℤ) + 1 - ρ.rowLen j1.val = (k : ℤ) + 1 - ρ.rowLen k :=
              he.trans hj1
            exact (ne_of_lt hlt) ((nodeIndex_strictMono ρ).injective this)
          have hj2_ge : k ≤ j2.val := by
            by_contra hlt
            push Not at hlt
            have he := ih j2.val hlt j2.isLt
            have : (j2.val : ℤ) + 1 - σ.rowLen j2.val = (k : ℤ) + 1 - σ.rowLen k :=
              he.symm.trans hj2
            exact (ne_of_lt hlt) ((nodeIndex_strictMono σ).injective this)
          have hle1 : (k : ℤ) + 1 - σ.rowLen k ≤ (k : ℤ) + 1 - ρ.rowLen k := by
            rw [← hj1]; exact h2.monotone (show fk ≤ j1 from hj1_ge)
          have hle2 : (k : ℤ) + 1 - ρ.rowLen k ≤ (k : ℤ) + 1 - σ.rowLen k := by
            rw [← hj2]; exact h1.monotone (show fk ≤ j2 from hj2_ge)
          exact le_antisymm hle2 hle1
      exact hlt_eq i.val i.isLt
    intro i
    have := congrFun hfun i
    omega
  apply hne
  apply YoungDiagram.ext
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, mem_iff_lt_rowLen]
  by_cases hi : i < n
  · rw [hrow ⟨i, hi⟩]
  · have hρ0 : ρ.rowLen i = 0 := by
      by_contra hpos
      have hmem : (i, 0) ∈ ρ := mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hpos)
      have hlt : i < ρ.colLen 0 := mem_iff_lt_colLen.mp hmem
      have : ρ.length = ρ.colLen 0 := rfl
      omega
    have hσ0 : σ.rowLen i = 0 := by
      by_contra hpos
      have hmem : (i, 0) ∈ σ := mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hpos)
      have hlt : i < σ.colLen 0 := mem_iff_lt_colLen.mp hmem
      have : σ.length = σ.colLen 0 := rfl
      omega
    rw [hρ0, hσ0]

/-! ### Double Schur polynomials -/

/-- The factorial power `∏_{r < m} (x - b_{n - r})`. -/
def facPow {K : Type*} [CommRing K] (b : ℤ → K) (n : ℕ) (x : K) (m : ℕ) : K :=
  ∏ r ∈ Finset.range m, (x - b ((n : ℤ) - (r : ℤ)))

/-- The factorial power with `m = 0` is 1. -/
theorem facPow_zero {K : Type*} [CommRing K] (b : ℤ → K) (n : ℕ) (x : K) :
    facPow b n x 0 = 1 := by
  simp [facPow]

/-- The factorial power for `m + 1` is the one for `m` times `x - b_{n - m}`. -/
theorem facPow_succ {K : Type*} [CommRing K] (b : ℤ → K) (n : ℕ) (x : K) (m : ℕ) :
    facPow b n x (m + 1) = facPow b n x m * (x - b ((n : ℤ) - (m : ℤ))) := by
  simp [facPow, Finset.prod_range_succ]

/-- Replacing `b_k` by `b_{k + 1}` in the factorial power is the same as replacing `n` by `n + 1`.
-/
theorem facPow_shift {K : Type*} [CommRing K] (b : ℤ → K) (n : ℕ) (x : K) (m : ℕ) :
    facPow (fun k => b (k + 1)) n x m = facPow b (n + 1) x m := by
  refine Finset.prod_congr rfl fun r _ => ?_
  dsimp only
  have h : (n : ℤ) - (r : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) - (r : ℤ) := by push_cast; ring
  rw [h]

/-- For `p ≤ m` the factorial power for `m` is the one for `p` times the factors with `p ≤ r < m`.
-/
theorem facPow_split {K : Type*} [CommRing K] (b : ℤ → K) (n : ℕ) (x : K) {p m : ℕ}
    (hpm : p ≤ m) :
    facPow b n x m = facPow b n x p * ∏ r ∈ Finset.Ico p m, (x - b ((n : ℤ) - (r : ℤ))) := by
  unfold facPow
  rw [← Finset.prod_union (Finset.disjoint_left.mpr fun r hr1 hr2 => by
    simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2; omega)]
  congr 1
  ext r
  simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
  omega

/-- The telescoping identity for the difference of `∏_r (u - c_r)` and `∏_r (v - c_r)` over
`p ≤ r < m`. -/
theorem prod_sub_prod_eq_sub_mul_sum {K : Type*} [CommRing K] (u v : K) (c : ℕ → K)
    (p m : ℕ) :
    (∏ r ∈ Finset.Ico p m, (u - c r)) - (∏ r ∈ Finset.Ico p m, (v - c r)) =
      (u - v) * ∑ t ∈ Finset.Ico p m,
        (∏ r ∈ Finset.Ico p t, (u - c r)) * (∏ r ∈ Finset.Ico (t + 1) m, (v - c r)) := by
  by_cases hpm : p ≤ m
  · induction m, hpm using Nat.le_induction with
    | base => simp
    | succ m hpm ih =>
      have hIco : Finset.Ico p (m + 1) = insert m (Finset.Ico p m) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hm_not : m ∉ Finset.Ico p m := by simp
      rw [hIco, Finset.prod_insert hm_not, Finset.prod_insert hm_not, Finset.sum_insert hm_not]
      have hsplit : (u - c m) * (∏ r ∈ Finset.Ico p m, (u - c r)) -
          (v - c m) * (∏ r ∈ Finset.Ico p m, (v - c r)) =
          (u - v) * (∏ r ∈ Finset.Ico p m, (u - c r)) +
          (v - c m) * ((∏ r ∈ Finset.Ico p m, (u - c r)) - (∏ r ∈ Finset.Ico p m, (v - c r))) := by
        ring
      rw [hsplit, ih]
      have hsum_eq : ∑ t ∈ Finset.Ico p m,
          (∏ r ∈ Finset.Ico p t, (u - c r)) * (∏ r ∈ Finset.Ico (t + 1) (m + 1), (v - c r)) =
          (v - c m) * ∑ t ∈ Finset.Ico p m,
          (∏ r ∈ Finset.Ico p t, (u - c r)) * (∏ r ∈ Finset.Ico (t + 1) m, (v - c r)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htm : t + 1 ≤ m := by simp only [Finset.mem_Ico] at ht; omega
        have hI : Finset.Ico (t + 1) (m + 1) = insert m (Finset.Ico (t + 1) m) := by
          ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hI, Finset.prod_insert (by simp)]
        ring
      rw [hsum_eq, show Finset.Ico (m + 1) (m + 1) = ∅ by simp, Finset.prod_empty, mul_one]
      ring
  · have h1 : Finset.Ico p m = ∅ := Finset.Ico_eq_empty (by omega)
    simp [h1]

/-- The Vandermonde polynomial `∏_{i < j} (x_i - x_j)` in `n` variables. -/
def vandermondePoly {K : Type*} [CommRing K] (n : ℕ) : MvPolynomial (Fin n) K :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (X i - X j)

/-- The alternant `det (∏_{r < m_j} (x_i - b_{n - r}))` with `m_j = ρ_j + n - 1 - j`. -/
def facSchurDet {K : Type*} [CommRing K] (b : ℤ → K) (n : ℕ) (ρ : YoungDiagram) :
    MvPolynomial (Fin n) K :=
  Matrix.det (Matrix.of fun i j : Fin n =>
    facPow (fun k => C (b k)) n (X i) (ρ.rowLen j.val + n - 1 - j.val))

/-- A reverse tableau of shape `ρ` with entries in `{0, …, n - 1}`. The entry in row `a` and column
`j` is `e a j`. Entries weakly decrease along rows and strictly decrease up columns. Outside the
shape `e` is zero. -/
structure RevTab (n : ℕ) (ρ : YoungDiagram) where
  e : ℕ → ℕ → ℕ
  empty : ∀ a j, (a, j) ∉ ρ → e a j = 0
  rows : ∀ a j k, j ≤ k → (a, k) ∈ ρ → e a k ≤ e a j
  cols : ∀ a b j, a < b → (b, j) ∈ ρ → e b j < e a j
  lt_n : ∀ a j, (a, j) ∈ ρ → e a j < n

/-- A reverse tableau is determined by its entries. -/
@[ext]
theorem RevTab.ext {n : ℕ} {ρ : YoungDiagram} {E₁ E₂ : RevTab n ρ}
    (h : E₁.e = E₂.e) : E₁ = E₂ := by
  cases E₁; cases E₂; cases h; rfl

/-- There are finitely many reverse tableaux of shape `ρ` with entries less than `n`. -/
theorem RevTab.finite (n : ℕ) (ρ : YoungDiagram) : Finite (RevTab n ρ) := by
  let code : RevTab n ρ → (ρ.cells → Fin n) :=
    fun E c => ⟨E.e c.1.1 c.1.2, E.lt_n _ _ c.2⟩
  refine Finite.of_injective code fun E₁ E₂ h => RevTab.ext ?_
  funext a j
  by_cases hm : (a, j) ∈ ρ
  · exact congrArg Fin.val (congrFun h ⟨(a, j), hm⟩)
  · rw [E₁.empty _ _ hm, E₂.empty _ _ hm]

/-- The type of reverse tableaux of shape `ρ` with entries less than `n` is finite. -/
instance RevTab.instFinite (n : ℕ) (ρ : YoungDiagram) : Finite (RevTab n ρ) :=
  RevTab.finite n ρ

/-- The finite set of all reverse tableaux of shape `ρ` with entries less than `n`. -/
def revTabs (n : ℕ) (ρ : YoungDiagram) : Finset (RevTab n ρ) :=
  (Set.finite_univ (α := RevTab n ρ)).toFinset

/-- Every reverse tableau is in `revTabs n ρ`. -/
theorem mem_revTabs {n : ℕ} {ρ : YoungDiagram} (E : RevTab n ρ) :
    E ∈ revTabs n ρ :=
  (Set.Finite.mem_toFinset _).mpr (Set.mem_univ E)

/-- The double Schur polynomial
`s_ρ(x‖b) = ∑_E ∏_{(a, j) ∈ ρ} (x_{E(a, j)} - b_{E(a, j) + 1 - j + a})` in `n` variables, where `E`
runs over the reverse tableaux of shape `ρ` with entries in `{0, …, n - 1}`. This is Molev's (1.9),
p. 4. -/
def facSchurTab {K : Type*} [CommRing K] (b : ℤ → K) (n : ℕ) (ρ : YoungDiagram) :
    MvPolynomial (Fin n) K :=
  ∑ E ∈ revTabs n ρ,
    ∏ c ∈ ρ.cells.attach,
      (X ⟨E.e c.1.1 c.1.2, E.lt_n _ _ c.2⟩ -
        C (b ((E.e c.1.1 c.1.2 : ℤ) + 1 - (c.1.2 : ℤ) + (c.1.1 : ℤ))))

/-- The diagram `θ` is contained in `ρ` and `ρ / θ` is a horizontal strip: `ρ_{j + 1} ≤ θ_j` for all
`j`. -/
def IsHStrip (θ ρ : YoungDiagram) : Prop :=
  θ ≤ ρ ∧ ∀ j, ρ.rowLen (j + 1) ≤ θ.rowLen j

/-- The set of diagrams `θ` with at most `n` rows for which `ρ / θ` is a horizontal strip. -/
def hStrips (n : ℕ) (ρ : YoungDiagram) : Finset YoungDiagram :=
  (Finset.powerset ρ.cells).image (fun (s : Finset (ℕ × ℕ)) =>
    if h : IsLowerSet (s : Set (ℕ × ℕ)) then ⟨s, h⟩ else ⊥)
    |>.filter (fun θ => IsHStrip θ ρ ∧ θ.length ≤ n)

/-- The defining property of the elements of `hStrips n ρ`. -/
theorem mem_hStrips {n : ℕ} {θ ρ : YoungDiagram} :
    θ ∈ hStrips n ρ ↔ IsHStrip θ ρ ∧ θ.length ≤ n := by
  simp only [hStrips, Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hhs, hlen⟩
    refine ⟨⟨θ.cells, fun c hc => hhs.1 hc, ?_⟩, hhs, hlen⟩
    simp [θ.isLowerSet]

/-- The product of the factors `x_0 - b_{1 - j + a}` over the boxes `(a, j)` of `ρ / θ`. -/
def hStripFactor {K : Type*} [CommRing K] (b : ℤ → K) (n : ℕ) (θ ρ : YoungDiagram) :
    MvPolynomial (Fin (n + 1)) K :=
  ∏ c ∈ ρ.cells \ θ.cells, (X 0 - C (b (1 - (c.2 : ℤ) + (c.1 : ℤ))))

/-- The embedding of polynomials in `n` variables into polynomials in `n + 1` variables given by
`x_i ↦ x_{i + 1}`. -/
def shiftVars {K : Type*} [CommRing K] (n : ℕ) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  MvPolynomial.rename Fin.succ

/-- **Branching rule for double Schur polynomials.** The boxes of a reverse tableau with entry 0
form a horizontal strip `ρ / θ`. Hence `s_ρ(x‖b)` in `n + 1` variables is the sum over `θ` of the
factors of this strip times `s_θ` in the variables `x_1, …, x_n` with `b` shifted by one. -/
theorem facSchurTab_branch {K : Type*} [CommRing K] (b : ℤ → K) (n : ℕ)
    (ρ : YoungDiagram) (_hρ : ρ.length ≤ n + 1) :
    facSchurTab b (n + 1) ρ =
      ∑ θ ∈ hStrips n ρ,
        hStripFactor b n θ ρ *
          shiftVars n (facSchurTab (fun k => b (k + 1)) n θ) := by
  -- Bijection between `RevTab (n + 1) ρ` and `Σ θ ∈ hStrips n ρ, RevTab n θ`
  let innerOf (E : RevTab (n + 1) ρ) : YoungDiagram :=
    ⟨ρ.cells.filter (fun c => 0 < E.e c.1 c.2), by
      intro x y hle hx
      simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
      have hy : y ∈ ρ := ρ.isLowerSet hle hx.1
      refine ⟨hy, ?_⟩
      have h1 : E.e x.1 x.2 ≤ E.e x.1 y.2 := E.rows x.1 y.2 x.2 hle.2 hx.1
      have h2 : E.e x.1 y.2 ≤ E.e y.1 y.2 := by
        rcases eq_or_lt_of_le hle.1 with heq | hlt
        · rw [heq]
        · exact (E.cols y.1 x.1 y.2 hlt (ρ.up_left_mem le_rfl hle.2 hx.1)).le
      omega⟩
  have hinner_mem (E : RevTab (n + 1) ρ) : innerOf E ∈ hStrips n ρ := by
    rw [mem_hStrips]
    refine ⟨⟨fun c hc => (Finset.mem_filter.mp hc).1, ?_⟩, ?_⟩
    · intro j
      by_contra hlt
      push Not at hlt
      have hmem : (j + 1, (innerOf E).rowLen j) ∈ ρ := mem_iff_lt_rowLen.mpr hlt
      have hmem_above : (j, (innerOf E).rowLen j) ∈ ρ :=
        ρ.up_left_mem (Nat.le_succ j) le_rfl hmem
      have hcol := E.cols j (j + 1) ((innerOf E).rowLen j) (Nat.lt_succ_self j) hmem
      have hpos : 0 < E.e j ((innerOf E).rowLen j) := by omega
      have hin : (j, (innerOf E).rowLen j) ∈ innerOf E :=
        Finset.mem_filter.mpr ⟨hmem_above, hpos⟩
      exact lt_irrefl _ (mem_iff_lt_rowLen.mp hin)
    · by_contra hlt
      push Not at hlt
      have hmem : (n, 0) ∈ innerOf E := mem_iff_lt_colLen.mpr hlt
      have hpos : 0 < E.e n 0 := (Finset.mem_filter.mp hmem).2
      have hchain : ∀ k ≤ n, E.e n 0 + k ≤ E.e (n - k) 0 := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have hmem' : (n - k, 0) ∈ ρ :=
            ρ.up_left_mem (by omega) le_rfl (Finset.mem_filter.mp hmem).1
          have h2 := E.cols (n - (k + 1)) (n - k) 0 (by omega) hmem'
          omega
      have htop := hchain n le_rfl
      rw [Nat.sub_self] at htop
      have h0mem : (0, 0) ∈ ρ := ρ.up_left_mem (Nat.zero_le n) le_rfl (Finset.mem_filter.mp hmem).1
      have hlt_top := E.lt_n 0 0 h0mem
      omega
  let restrictTab (E : RevTab (n + 1) ρ) : RevTab n (innerOf E) :=
    { e := fun a j => if (a, j) ∈ innerOf E then E.e a j - 1 else 0
      empty := fun a j h => by simp [h]
      rows := fun a j k hjk hk => by
        have hj : (a, j) ∈ innerOf E := (innerOf E).up_left_mem le_rfl hjk hk
        simp only [hk, hj, ↓reduceIte]
        have := E.rows a j k hjk (Finset.mem_filter.mp hk).1
        omega
      cols := fun a b j hab hb => by
        have ha : (a, j) ∈ innerOf E := (innerOf E).up_left_mem hab.le le_rfl hb
        simp only [hb, ha, ↓reduceIte]
        have h1 := E.cols a b j hab (Finset.mem_filter.mp hb).1
        have h2 : 0 < E.e b j := (Finset.mem_filter.mp hb).2
        omega
      lt_n := fun a j ha => by
        simp only [ha, ↓reduceIte]
        have h1 := E.lt_n a j (Finset.mem_filter.mp ha).1
        have h2 : 0 < E.e a j := (Finset.mem_filter.mp ha).2
        omega }
  let liftTab {θ : YoungDiagram} (hθ : θ ∈ hStrips n ρ) (F : RevTab n θ) : RevTab (n + 1) ρ :=
    { e := fun a j => if (a, j) ∈ θ then F.e a j + 1 else 0
      empty := fun a j h => by
        have hnt : (a, j) ∉ θ := fun hm => h ((mem_hStrips.mp hθ).1.1 hm)
        simp [hnt]
      rows := fun a j k hjk hk => by
        split_ifs with h1 h2 h2
        · exact Nat.add_le_add_right (F.rows a j k hjk h1) 1
        · exact (h2 (θ.up_left_mem le_rfl hjk h1)).elim
        · omega
        · omega
      cols := fun a b j hab hb => by
        split_ifs with h1 h2 h2
        · exact Nat.add_lt_add_right (F.cols a b j hab h1) 1
        · exact (h2 (θ.up_left_mem hab.le le_rfl h1)).elim
        · omega
        · exfalso
          have hhs := (mem_hStrips.mp hθ).1.2 a
          have hb_mem : (a + 1, j) ∈ ρ := ρ.up_left_mem (by omega) le_rfl hb
          have hj_lt : j < ρ.rowLen (a + 1) := mem_iff_lt_rowLen.mp hb_mem
          exact h2 (mem_iff_lt_rowLen.mpr (hj_lt.trans_le hhs))
      lt_n := fun a j ha => by
        split_ifs with h1
        · exact Nat.add_lt_add_right (F.lt_n a j h1) 1
        · omega }
  have hrhs : ∑ θ ∈ hStrips n ρ,
      hStripFactor b n θ ρ * shiftVars n (facSchurTab (fun k => b (k + 1)) n θ) =
      ∑ p ∈ (hStrips n ρ).sigma (fun θ => revTabs n θ),
        hStripFactor b n p.1 ρ *
          ∏ c ∈ p.1.cells.attach,
            (X (Fin.succ ⟨p.2.e c.1.1 c.1.2, p.2.lt_n _ _ c.2⟩) -
              C (b ((p.2.e c.1.1 c.1.2 : ℤ) + 1 + 1 - (c.1.2 : ℤ) + (c.1.1 : ℤ)))) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [facSchurTab, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    congr 1
    rw [map_prod]
    refine Finset.prod_congr rfl fun c _ => ?_
    simp only [map_sub, shiftVars, MvPolynomial.rename_X, MvPolynomial.rename_C]
    have harg : (F.e c.1.1 c.1.2 : ℤ) + 1 - (c.1.2 : ℤ) + (c.1.1 : ℤ) + 1 =
        (F.e c.1.1 c.1.2 : ℤ) + 1 + 1 - (c.1.2 : ℤ) + (c.1.1 : ℤ) := by ring
    rw [harg]
  rw [hrhs, facSchurTab]
  refine Finset.sum_bij (fun E _ => ⟨innerOf E, restrictTab E⟩) ?_ ?_ ?_ ?_
  · intro E _
    exact Finset.mem_sigma.mpr ⟨hinner_mem E, mem_revTabs _⟩
  · intro E₁ _ E₂ _ heq
    have hθ : innerOf E₁ = innerOf E₂ := congrArg Sigma.fst heq
    have hfe_of : ∀ {θ₁ θ₂ : YoungDiagram} {F₁ : RevTab n θ₁} {F₂ : RevTab n θ₂},
        (⟨θ₁, F₁⟩ : Σ θ, RevTab n θ) = ⟨θ₂, F₂⟩ → ∀ a j, F₁.e a j = F₂.e a j := by
      intro θ₁ θ₂ F₁ F₂ h
      cases h
      intro _ _; rfl
    have hfe_all := hfe_of heq
    apply RevTab.ext; funext a j
    by_cases hm : (a, j) ∈ innerOf E₁
    · have hm2 : (a, j) ∈ innerOf E₂ := hθ ▸ hm
      have hpos1 : 0 < E₁.e a j := (Finset.mem_filter.mp hm).2
      have hpos2 : 0 < E₂.e a j := (Finset.mem_filter.mp hm2).2
      have hfe := hfe_all a j
      simp only [restrictTab, hm, hm2, ↓reduceIte] at hfe
      omega
    · have hm2 : (a, j) ∉ innerOf E₂ := hθ ▸ hm
      by_cases hr : (a, j) ∈ ρ
      · have h01 : E₁.e a j = 0 := by
          by_contra hne
          exact hm (Finset.mem_filter.mpr ⟨hr, Nat.pos_of_ne_zero hne⟩)
        have h02 : E₂.e a j = 0 := by
          by_contra hne
          exact hm2 (Finset.mem_filter.mpr ⟨hr, Nat.pos_of_ne_zero hne⟩)
        rw [h01, h02]
      · rw [E₁.empty _ _ hr, E₂.empty _ _ hr]
  · rintro ⟨θ, F⟩ hp
    obtain ⟨hθ, _⟩ := Finset.mem_sigma.mp hp
    refine ⟨liftTab hθ F, mem_revTabs _, ?_⟩
    have hsub : innerOf (liftTab hθ F) = θ := by
      ext c
      simp only [innerOf, YoungDiagram.mem_cells, Finset.mem_filter, liftTab]
      constructor
      · rintro ⟨_, hpos⟩
        by_contra hn; simp [hn] at hpos
      · intro hc
        exact ⟨(mem_hStrips.mp hθ).1.1 hc, by simp [hc]⟩
    refine Sigma.ext hsub ?_
    have hEq : hsub ▸ restrictTab (liftTab hθ F) = F := by
      apply RevTab.ext; funext a j
      have hrec : ∀ {θ' : YoungDiagram} (heq : θ' = θ) (G : RevTab n θ'),
          (heq ▸ G : RevTab n θ).e a j = G.e a j := by
        rintro _ rfl _; rfl
      rw [hrec hsub]
      by_cases hm : (a, j) ∈ θ
      · have hm' : (a, j) ∈ innerOf (liftTab hθ F) := hsub.symm ▸ hm
        simp [restrictTab, liftTab, hm', hm]
      · have hm' : (a, j) ∉ innerOf (liftTab hθ F) := hsub.symm ▸ hm
        simp [restrictTab, hm', F.empty _ _ hm]
    exact eqRec_heq hsub (restrictTab (liftTab hθ F)) |>.symm.trans (heq_of_eq hEq)
  · intro E _
    have hsub : (innerOf E).cells ⊆ ρ.cells := fun c hc => (Finset.mem_filter.mp hc).1
    let f : ℕ × ℕ → MvPolynomial (Fin (n + 1)) K := fun c =>
      if hc : c ∈ ρ then
        X ⟨E.e c.1 c.2, E.lt_n _ _ hc⟩ - C (b ((E.e c.1 c.2 : ℤ) + 1 - (c.2 : ℤ) + (c.1 : ℤ)))
      else 1
    have hL : (∏ c ∈ ρ.cells.attach,
        (X ⟨E.e c.1.1 c.1.2, E.lt_n _ _ c.2⟩ -
          C (b ((E.e c.1.1 c.1.2 : ℤ) + 1 - (c.1.2 : ℤ) + (c.1.1 : ℤ))))) =
        ∏ c ∈ ρ.cells, f c := by
      rw [← Finset.prod_attach ρ.cells f]
      refine Finset.prod_congr rfl fun c _ => ?_
      simp [f]
    rw [hL, ← Finset.prod_sdiff hsub, hStripFactor]
    congr 1
    · refine Finset.prod_congr rfl fun c hc => ?_
      have hcr : c ∈ ρ := (Finset.mem_sdiff.mp hc).1
      have hcn : c ∉ innerOf E := (Finset.mem_sdiff.mp hc).2
      have h0 : E.e c.1 c.2 = 0 := by
        by_contra hne
        exact hcn (Finset.mem_filter.mpr ⟨hcr, Nat.pos_of_ne_zero hne⟩)
      simp only [f, hcr, ↓reduceDIte, h0, Nat.cast_zero, zero_add]
      rfl
    · rw [← Finset.prod_attach (innerOf E).cells f]
      refine Finset.prod_congr rfl fun c _ => ?_
      have hcm : c.1 ∈ innerOf E := c.2
      have hcr : c.1 ∈ ρ := hsub hcm
      have hpos : 0 < E.e c.1.1 c.1.2 := (Finset.mem_filter.mp hcm).2
      have h1 : (restrictTab E).e c.1.1 c.1.2 + 1 = E.e c.1.1 c.1.2 := by
        simp only [restrictTab, hcm, ↓reduceIte]; omega
      have hfin : Fin.succ ⟨(restrictTab E).e c.1.1 c.1.2, (restrictTab E).lt_n _ _ hcm⟩ =
          ⟨E.e c.1.1 c.1.2, E.lt_n _ _ hcr⟩ := Fin.ext h1
      simp only [f, hcr, ↓reduceDIte]
      rw [hfin]
      have h1z : ((restrictTab E).e c.1.1 c.1.2 : ℤ) + 1 = (E.e c.1.1 c.1.2 : ℤ) := by
        exact_mod_cast h1
      have harg : (E.e c.1.1 c.1.2 : ℤ) + 1 - (c.1.2 : ℤ) + (c.1.1 : ℤ) =
          ((restrictTab E).e c.1.1 c.1.2 : ℤ) + 1 + 1 - (c.1.2 : ℤ) + (c.1.1 : ℤ) := by
        linarith
      rw [harg]

/-- The Vandermonde polynomial in `n + 1` variables is `∏_{i ≥ 1} (x_0 - x_i)` times the one in
`x_1, …, x_n`. -/
theorem vandermondePoly_succ {K : Type*} [CommRing K] (n : ℕ) :
    vandermondePoly (K := K) (n + 1) =
      (∏ i : Fin n, (X (0 : Fin (n + 1)) - X i.succ)) *
        shiftVars n (vandermondePoly (K := K) n) := by
  rw [vandermondePoly, Fin.prod_univ_succ]
  congr 1
  · refine Finset.prod_bij (fun j _ => j.pred (by
        intro h0; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *; subst h0; exact lt_irrefl _ ‹_›))
      ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h
      have := congrArg Fin.succ h
      simpa using this
    · intro i _
      refine ⟨i.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos i⟩, ?_⟩
      simp
    · intro j hj
      simp
  · rw [vandermondePoly, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_bij (fun j hj => j.pred (by
        have hlt : i.succ < j := (Finset.mem_filter.mp hj).2
        intro h0; subst h0; exact not_lt_of_ge (Fin.zero_le _) hlt)) ?_ ?_ ?_ ?_
    · intro j hj
      have hlt : i.succ < j := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← Fin.succ_lt_succ_iff]
      simpa using hlt
    · intro j₁ _ j₂ _ h
      have := congrArg Fin.succ h
      simpa using this
    · intro j hj
      have hlt : i < j := (Finset.mem_filter.mp hj).2
      refine ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mpr hlt⟩, ?_⟩
      simp
    · intro j hj
      simp [shiftVars]

/-- Expansion of a determinant whose columns are finite sums, by linearity in every column. -/
theorem det_sum_cols {K : Type*} [CommRing K] {n : ℕ} {ι : Fin n → Type*}
    (s : ∀ j, Finset (ι j)) (v : ∀ j, ι j → Fin n → K) :
    Matrix.det (Matrix.of fun i j => ∑ k ∈ s j, v j k i) =
      ∑ f ∈ Fintype.piFinset s, Matrix.det (Matrix.of fun i j => v j (f j) i) := by
  rw [Matrix.det_apply]
  have hprod (σ : Equiv.Perm (Fin n)) :
      (∏ i : Fin n, (Matrix.of fun r j => ∑ k ∈ s j, v j k r) (σ i) i) =
        ∑ f ∈ Fintype.piFinset s, ∏ i : Fin n, v i (f i) (σ i) := by
    simp only [Matrix.of_apply]
    exact Finset.prod_univ_sum s (fun i k => v i k (σ i))
  simp_rw [hprod, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.det_apply]
  rfl

/-- **Branching rule for the alternant.** It has the form of `facSchurTab_branch`, with the
additional factor `∏_{i ≥ 1} (x_0 - x_i)`. The proof subtracts a multiple of each column from the
preceding one, so that the row of `x_0` has a single nonzero entry. -/
theorem facSchurDet_branch {K : Type*} [CommRing K] (b : ℤ → K) (n : ℕ)
    (ρ : YoungDiagram) (hρ : ρ.length ≤ n + 1) :
    facSchurDet b (n + 1) ρ =
      (∏ i : Fin n, (X (0 : Fin (n + 1)) - X i.succ)) *
        ∑ θ ∈ hStrips n ρ,
          hStripFactor b n θ ρ *
            shiftVars n (facSchurDet (fun k => b (k + 1)) n θ) := by
  let P := MvPolynomial (Fin (n + 1)) K
  let bC : ℤ → P := fun k => C (b k)
  let d : Fin (n + 1) → ℕ := fun j => ρ.rowLen j.val + n - j.val
  have hd_strict : ∀ j : Fin n, d j.succ < d j.castSucc := by
    intro j
    have hanti := ρ.rowLen_anti j.val (j.val + 1) (Nat.le_succ _)
    have hj := j.isLt
    dsimp [d]; omega
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) P :=
    Matrix.of fun i j => facPow bC (n + 1) (X i) (d j)
  have hdetA : facSchurDet b (n + 1) ρ = A.det := rfl
  -- The unipotent lower triangular matrix `U` of the column operations:
  -- `(A * U)` subtracts `q j` times column `j + 1` from column `j` for `j < n`.
  let q : Fin n → P := fun j =>
    ∏ r ∈ Finset.Ico (d j.succ) (d j.castSucc), (X 0 - bC ((n + 1 : ℤ) - (r : ℤ)))
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) P :=
    Matrix.of fun r j =>
      if r = j then 1
      else if h : r.val = j.val + 1 then -q ⟨j.val, by omega⟩
      else 0
  have hdetU : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [U]
    · intro r j hlt
      have h1 : r ≠ j := ne_of_lt hlt
      have h2 : ¬ r.val = j.val + 1 := by
        have : r.val < j.val := hlt; omega
      simp [U, h1, h2]
  have hAU_last (i : Fin (n + 1)) : (A * U) i (Fin.last n) = A i (Fin.last n) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
    · simp [U]
    · intro r _ hr
      have h2 : ¬ r.val = n + 1 := by have := r.isLt; omega
      simp [U, hr, h2]
    · intro h; exact (h (mem_univ _)).elim
  have hAU_cast (i : Fin (n + 1)) (j : Fin n) :
      (A * U) i j.castSucc = A i j.castSucc - q j * A i j.succ := by
    rw [Matrix.mul_apply]
    have hsum : ∑ r : Fin (n + 1), A i r * U r j.castSucc =
        A i j.castSucc * U j.castSucc j.castSucc + A i j.succ * U j.succ j.castSucc := by
      rw [← Finset.sum_subset (s₁ := {j.castSucc, j.succ}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have h2 : ¬ r.val = j.val + 1 := fun h => hr.2 (Fin.ext h)
        simp [U, hr.1, h2]
    rw [hsum]
    have hne : j.succ ≠ j.castSucc := fun h => by
      have := congrArg Fin.val h; simp at this
    have hval : j.succ.val = j.castSucc.val + 1 := by simp
    have hU1 : U j.castSucc j.castSucc = 1 := by simp [U]
    have hU2 : U j.succ j.castSucc = -q j := by
      simp only [U, Matrix.of_apply, hne, ↓reduceIte, hval, ↓reduceDIte]
      rfl
    rw [hU1, hU2]
    ring
  have hAU_row0_cast (j : Fin n) : (A * U) 0 j.castSucc = 0 := by
    rw [hAU_cast]
    simp only [A, Matrix.of_apply]
    rw [facPow_split bC (n + 1) (X 0) (hd_strict j).le]
    have hq_eq : (∏ r ∈ Finset.Ico (d j.succ) (d j.castSucc),
        (X 0 - bC (((n + 1 : ℕ) : ℤ) - (r : ℤ)))) = q j := by
      refine Finset.prod_congr rfl fun r _ => ?_; push_cast; rfl
    rw [hq_eq]
    ring
  -- Expand `(A * U).det` along row `0`, whose only nonzero entry is in column `Fin.last n`.
  have hdet_AU : (A * U).det =
      ((-1 : P) ^ n) * A 0 (Fin.last n) *
        Matrix.det (Matrix.of fun i j : Fin n => (A * U) i.succ j.castSucc) := by
    rw [Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single (Fin.last n)]
    · rw [hAU_last]
      simp only [Fin.val_last, Fin.succAbove_last]
      have hsub : (A * U).submatrix Fin.succ Fin.castSucc =
          Matrix.of (fun i j : Fin n => (A * U) i.succ j.castSucc) := rfl
      rw [hsub, mul_assoc]
    · intro j _ hj
      have hj' : ∃ j₀ : Fin n, j = j₀.castSucc := by
        refine ⟨⟨j.val, by
          have := j.isLt
          have hne : j.val ≠ n := fun h => hj (Fin.ext h)
          omega⟩, Fin.ext rfl⟩
      obtain ⟨j₀, rfl⟩ := hj'
      rw [hAU_row0_cast, mul_zero, zero_mul]
    · intro h; exact (h (mem_univ _)).elim
  -- Rewrite `(A * U) i.succ j.castSucc` via telescoping identity
  have hAU_succ_cast (i j : Fin n) :
      (A * U) i.succ j.castSucc =
        (X i.succ - X 0) *
          ∑ t ∈ Finset.Ico (d j.succ) (d j.castSucc),
            (∏ r ∈ Finset.Ico (t + 1) (d j.castSucc), (X 0 - bC ((n + 1 : ℤ) - (r : ℤ)))) *
              facPow bC (n + 1) (X i.succ) t := by
    rw [hAU_cast]
    simp only [A, Matrix.of_apply]
    rw [facPow_split bC (n + 1) (X i.succ) (hd_strict j).le]
    have hcast : ∀ s : Finset ℕ, (∏ r ∈ s, (X i.succ - bC (((n + 1 : ℕ) : ℤ) - (r : ℤ)))) =
        ∏ r ∈ s, (X i.succ - bC ((n + 1 : ℤ) - (r : ℤ))) := by
      intro s; refine Finset.prod_congr rfl fun r _ => ?_; push_cast; rfl
    rw [hcast]
    have hfact : facPow bC (n + 1) (X i.succ) (d j.succ) *
        (∏ r ∈ Finset.Ico (d j.succ) (d j.castSucc), (X i.succ - bC ((n + 1 : ℤ) - (r : ℤ)))) -
        q j * facPow bC (n + 1) (X i.succ) (d j.succ) =
        facPow bC (n + 1) (X i.succ) (d j.succ) *
          ((∏ r ∈ Finset.Ico (d j.succ) (d j.castSucc), (X i.succ - bC ((n + 1 : ℤ) - (r : ℤ)))) -
           (∏ r ∈ Finset.Ico (d j.succ) (d j.castSucc), (X 0 - bC ((n + 1 : ℤ) - (r : ℤ))))) := by
      dsimp [q]; ring
    rw [hfact, prod_sub_prod_eq_sub_mul_sum]
    have hrearr : facPow bC (n + 1) (X i.succ) (d j.succ) *
        ((X i.succ - X 0) * ∑ t ∈ Finset.Ico (d j.succ) (d j.castSucc),
          (∏ r ∈ Finset.Ico (d j.succ) t, (X i.succ - bC ((n + 1 : ℤ) - (r : ℤ)))) *
            (∏ r ∈ Finset.Ico (t + 1) (d j.castSucc), (X 0 - bC ((n + 1 : ℤ) - (r : ℤ))))) =
        (X i.succ - X 0) * ∑ t ∈ Finset.Ico (d j.succ) (d j.castSucc),
          (∏ r ∈ Finset.Ico (t + 1) (d j.castSucc), (X 0 - bC ((n + 1 : ℤ) - (r : ℤ)))) *
            (facPow bC (n + 1) (X i.succ) (d j.succ) *
              ∏ r ∈ Finset.Ico (d j.succ) t, (X i.succ - bC ((n + 1 : ℤ) - (r : ℤ)))) := by
      rw [mul_left_comm, Finset.mul_sum]
      exact congrArg ((X i.succ - X 0) * ·) (Finset.sum_congr rfl fun t _ => by ring)
    rw [hrearr]
    exact congrArg ((X i.succ - X 0) * ·) (Finset.sum_congr rfl fun t ht => by
      have ht_ge : d j.succ ≤ t := (Finset.mem_Ico.mp ht).1
      rw [← hcast, ← facPow_split bC (n + 1) (X i.succ) ht_ge])
  -- Factor `(X i.succ - X 0)` out of each row `i` of the `n × n` determinant
  let M : Matrix (Fin n) (Fin n) P := Matrix.of fun i j =>
    ∑ t ∈ Finset.Ico (d j.succ) (d j.castSucc),
      (∏ r ∈ Finset.Ico (t + 1) (d j.castSucc), (X 0 - bC ((n + 1 : ℤ) - (r : ℤ)))) *
        facPow bC (n + 1) (X i.succ) t
  have hsub_eq : Matrix.of (fun i j : Fin n => (A * U) i.succ j.castSucc) =
      Matrix.diagonal (fun i : Fin n => X i.succ - X 0) * M := by
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_mul, hAU_succ_cast, M]
  have hsign_prod : ((-1 : P) ^ n) * (∏ i : Fin n, (X i.succ - X 0)) =
      ∏ i : Fin n, (X (0 : Fin (n + 1)) - X i.succ) := by
    have hpow : (-1 : P) ^ n = ∏ _i : Fin n, (-1 : P) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  -- Combine `hdetA`, `hdetU`, `hdet_AU`, `hsub_eq`, `hsign_prod`
  have hmain : facSchurDet b (n + 1) ρ =
      (∏ i : Fin n, (X (0 : Fin (n + 1)) - X i.succ)) * (A 0 (Fin.last n) * M.det) := by
    rw [hdetA, ← mul_one A.det, ← hdetU, ← Matrix.det_mul, hdet_AU, hsub_eq,
      Matrix.det_mul, Matrix.det_diagonal]
    rw [← hsign_prod]
    ring
  rw [hmain]
  congr 1
  -- Expand `M.det` by multilinearity in columns and match with `hStrips n ρ`
  rw [show M.det = ∑ f ∈ Fintype.piFinset (fun j : Fin n => Finset.Ico (d j.succ) (d j.castSucc)),
      Matrix.det (Matrix.of fun i j =>
        (∏ r ∈ Finset.Ico (f j + 1) (d j.castSucc), (X 0 - bC ((n + 1 : ℤ) - (r : ℤ)))) *
          facPow bC (n + 1) (X i.succ) (f j)) from
    det_sum_cols (fun j : Fin n => Finset.Ico (d j.succ) (d j.castSucc))
      (fun j t i => (∏ r ∈ Finset.Ico (t + 1) (d j.castSucc),
        (X 0 - bC ((n + 1 : ℤ) - (r : ℤ)))) * facPow bC (n + 1) (X i.succ) t)]
  rw [Finset.mul_sum]
  -- Bijection between `f ∈ piFinset` and `θ ∈ hStrips n ρ` via `θ.rowLen j = f j - (n - 1 - j)`
  let toDiag (f : Fin n → ℕ) (hf : f ∈ Fintype.piFinset (fun j : Fin n =>
      Finset.Ico (d j.succ) (d j.castSucc))) : YoungDiagram :=
    YoungDiagram.ofRowLens (List.ofFn (fun j : Fin n => f j - (n - 1 - j.val))) (by
      rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
      intro i₁ i₂ h₁ h₂ hlt
      simp only [List.length_ofFn] at h₁ h₂
      simp only [List.getElem_ofFn]
      have hf1 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hf ⟨i₁, h₁⟩)
      have hf2 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hf ⟨i₂, h₂⟩)
      have hanti := ρ.rowLen_anti (i₁ + 1) i₂ (by omega)
      dsimp [d] at hf1 hf2
      omega)
  have htoDiag_rowLen (f : Fin n → ℕ) (hf) (j : ℕ) :
      (toDiag f hf).rowLen j =
        if hj : j < n then f ⟨j, hj⟩ - (n - 1 - j) else 0 := by
    split_ifs with hj
    · have hlen : j < (List.ofFn (fun j : Fin n => f j - (n - 1 - j.val))).length := by
        simp [hj]
      have h := YoungDiagram.rowLen_ofRowLens (i := ⟨j, hlen⟩)
        (w := List.ofFn (fun j : Fin n => f j - (n - 1 - j.val)))
        (hw := by
          rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
          intro i₁ i₂ h₁ h₂ hlt
          simp only [List.length_ofFn] at h₁ h₂
          simp only [List.getElem_ofFn]
          have hf1 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hf ⟨i₁, h₁⟩)
          have hf2 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hf ⟨i₂, h₂⟩)
          have hanti := ρ.rowLen_anti (i₁ + 1) i₂ (by omega)
          dsimp [d] at hf1 hf2
          omega)
      simpa [toDiag] using h
    · by_contra hne
      have hm : (j, 0) ∈ toDiag f hf := mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
      have hlt : j < (List.ofFn (fun j : Fin n => f j - (n - 1 - j.val))).length :=
        (YoungDiagram.mem_ofRowLens.mp hm).choose
      simp only [List.length_ofFn] at hlt
      exact hj hlt
  have htoDiag_mem (f : Fin n → ℕ) (hf) : toDiag f hf ∈ hStrips n ρ := by
    rw [mem_hStrips]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨a, c⟩ hac
      rw [mem_iff_lt_rowLen] at hac ⊢
      rw [htoDiag_rowLen f hf] at hac
      split_ifs at hac with ha
      · have hfa := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hf ⟨a, ha⟩)
        dsimp [d] at hfa
        omega
      · omega
    · intro j
      rw [htoDiag_rowLen f hf]
      split_ifs with hj
      · have hfj := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hf ⟨j, hj⟩)
        dsimp [d] at hfj
        omega
      · by_contra hpos
        push Not at hpos
        have hmem : (j + 1, 0) ∈ ρ := mem_iff_lt_rowLen.mpr hpos
        have hlt : j + 1 < ρ.colLen 0 := mem_iff_lt_colLen.mp hmem
        have : ρ.length = ρ.colLen 0 := rfl
        omega
    · by_contra hgt
      push Not at hgt
      have hmem : (n, 0) ∈ toDiag f hf := mem_iff_lt_colLen.mpr hgt
      have hpos : 0 < (toDiag f hf).rowLen n := mem_iff_lt_rowLen.mp hmem
      rw [htoDiag_rowLen f hf] at hpos
      simp at hpos
  refine Finset.sum_bij (fun f hf => toDiag f hf) ?_ ?_ ?_ ?_
  · intro f hf; exact htoDiag_mem f hf
  · intro f₁ hf₁ f₂ hf₂ heq
    funext j
    have hr := congrArg (fun θ : YoungDiagram => θ.rowLen j.val) heq
    rw [htoDiag_rowLen f₁ hf₁, htoDiag_rowLen f₂ hf₂] at hr
    simp only [j.isLt, ↓reduceDIte, Fin.eta] at hr
    have h1 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hf₁ j)
    have h2 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hf₂ j)
    dsimp [d] at h1 h2
    have hj := j.isLt
    omega
  · intro θ hθ
    obtain ⟨⟨hle, hhs⟩, hlen⟩ := mem_hStrips.mp hθ
    let f : Fin n → ℕ := fun j => θ.rowLen j.val + n - 1 - j.val
    have hf : f ∈ Fintype.piFinset (fun j : Fin n => Finset.Ico (d j.succ) (d j.castSucc)) := by
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Ico]
      have hrow_le : θ.rowLen j.val ≤ ρ.rowLen j.val := by
        by_contra hgt; push Not at hgt
        have hmem_θ : (j.val, ρ.rowLen j.val) ∈ θ := mem_iff_lt_rowLen.mpr hgt
        exact lt_irrefl _ (mem_iff_lt_rowLen.mp (hle hmem_θ))
      have hrow_ge : ρ.rowLen (j.val + 1) ≤ θ.rowLen j.val := hhs j.val
      have hj := j.isLt
      dsimp [f, d]
      omega
    refine ⟨f, hf, ?_⟩
    apply YoungDiagram.ext
    ext ⟨a, c⟩
    simp only [YoungDiagram.mem_cells, mem_iff_lt_rowLen, htoDiag_rowLen f hf]
    split_ifs with ha
    · dsimp [f]; omega
    · have hθ0 : θ.rowLen a = 0 := by
        by_contra hpos
        have hmem : (a, 0) ∈ θ := mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hpos)
        have hlt : a < θ.colLen 0 := mem_iff_lt_colLen.mp hmem
        have : θ.length = θ.colLen 0 := rfl
        omega
      rw [hθ0]
  · intro f hf
    let θ := toDiag f hf
    have hθ_row (j : Fin n) : θ.rowLen j.val + n - 1 - j.val = f j := by
      rw [htoDiag_rowLen f hf]
      simp only [j.isLt, ↓reduceDIte, Fin.eta]
      have hfj := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hf j)
      have hj := j.isLt
      dsimp [d] at hfj
      omega
    have hdet_scale :
        Matrix.det (Matrix.of fun i j : Fin n =>
          (∏ r ∈ Finset.Ico (f j + 1) (d j.castSucc), (X 0 - bC ((n + 1 : ℤ) - (r : ℤ)))) *
            facPow bC (n + 1) (X i.succ) (f j)) =
        (∏ j : Fin n, ∏ r ∈ Finset.Ico (f j + 1) (d j.castSucc),
          (X 0 - bC ((n + 1 : ℤ) - (r : ℤ)))) *
        Matrix.det (Matrix.of fun i j : Fin n => facPow bC (n + 1) (X i.succ) (f j)) := by
      have hmat : Matrix.of (fun i j : Fin n =>
          (∏ r ∈ Finset.Ico (f j + 1) (d j.castSucc), (X 0 - bC ((n + 1 : ℤ) - (r : ℤ)))) *
            facPow bC (n + 1) (X i.succ) (f j)) =
          Matrix.of (fun i j : Fin n => facPow bC (n + 1) (X i.succ) (f j)) *
            Matrix.diagonal (fun j : Fin n =>
              ∏ r ∈ Finset.Ico (f j + 1) (d j.castSucc), (X 0 - bC ((n + 1 : ℤ) - (r : ℤ)))) := by
        ext i j; simp [Matrix.mul_diagonal, mul_comm]
      rw [hmat, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
    rw [hdet_scale, ← mul_assoc]
    congr 1
    · have hcells : ρ.cells \ θ.cells =
          Finset.univ.biUnion (fun a : Fin (n + 1) =>
            (Finset.Ico (θ.rowLen a.val) (ρ.rowLen a.val)).image (fun c => (a.val, c))) := by
        ext ⟨a, c⟩
        simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, mem_iff_lt_rowLen,
          Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Ico]
        constructor
        · rintro ⟨h1, h2⟩
          have ha : a < n + 1 := by
            have hlt : a < ρ.colLen 0 := mem_iff_lt_colLen.mp
              (ρ.up_left_mem le_rfl (Nat.zero_le c) (mem_iff_lt_rowLen.mpr h1))
            have : ρ.length = ρ.colLen 0 := rfl
            omega
          exact ⟨⟨a, ha⟩, c, ⟨not_lt.mp h2, h1⟩, rfl⟩
        · rintro ⟨⟨a', ha'⟩, c', ⟨h1, h2⟩, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨h2, not_lt.mpr h1⟩
      rw [hStripFactor, hcells, Finset.prod_biUnion]
      · rw [Fin.prod_univ_castSucc, mul_comm (∏ _ : Fin n, _)]
        congr 1
        · have hθn : θ.rowLen n = 0 := by rw [htoDiag_rowLen f hf]; simp
          rw [Finset.prod_image (fun c₁ _ c₂ _ h => (Prod.mk.inj h).2), Fin.val_last, hθn]
          simp only [A, Matrix.of_apply, d, Fin.val_last, Nat.add_sub_cancel, facPow]
          rw [show Finset.Ico 0 (ρ.rowLen n) = Finset.range (ρ.rowLen n) from Nat.Ico_zero_eq_range _]
          refine Finset.prod_congr rfl fun r _ => ?_
          dsimp [bC]
          have harg : (n : ℤ) + 1 - (r : ℤ) = 1 - (r : ℤ) + (n : ℤ) := by ring
          rw [harg]
        · refine Finset.prod_congr rfl fun j _ => ?_
          rw [Finset.prod_image (fun c₁ _ c₂ _ h => (Prod.mk.inj h).2)]
          refine Finset.prod_bij (fun r _ => r - (n - j.val)) ?_ ?_ ?_ ?_
          · intro r hr
            simp only [Finset.mem_Ico, Fin.val_castSucc] at hr ⊢
            have hfj := hθ_row j
            have hj := j.isLt
            dsimp [d] at hr
            omega
          · intro r₁ hr₁ r₂ hr₂ h
            simp only [Finset.mem_Ico] at hr₁ hr₂
            have hfj := hθ_row j
            have hj := j.isLt
            omega
          · intro c hc
            simp only [Finset.mem_Ico, Fin.val_castSucc] at hc
            have hfj := hθ_row j
            have hj := j.isLt
            refine ⟨c + (n - j.val), Finset.mem_Ico.mpr ?_, by omega⟩
            dsimp [d]; omega
          · intro r hr
            simp only [Finset.mem_Ico] at hr
            have hfj := hθ_row j
            have hj := j.isLt
            dsimp [bC]
            have harg : (n : ℤ) + 1 - (r : ℤ) =
                1 - ((r - (n - j.val) : ℕ) : ℤ) + (j.val : ℤ) := by omega
            simp only [harg]
      · intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
        exact hne (Fin.ext (Prod.mk.inj heq).1.symm)
    · rw [facSchurDet, AlgHom.map_det]
      congr 1; apply Matrix.ext; intro i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      rw [hθ_row j]
      have hsh : facPow (fun k => C (b (k + 1))) n (X i) (f j) =
          facPow (fun k => C (b k)) (n + 1) (X i) (f j) :=
        facPow_shift (fun k => C (b k)) n (X i) (f j)
      rw [hsh]
      unfold facPow
      rw [map_prod]
      refine Finset.prod_congr rfl fun r _ => ?_
      simp [shiftVars, bC]

/-- **Two formulas for double Schur polynomials.** For a diagram `ρ` with at most `n` rows the
product of the Vandermonde polynomial and `s_ρ(x‖b)` is the alternant `facSchurDet b n ρ`. For
Molev–Sagan's indexing of the parameters this is the equivalence of (3) and (4), p. 3, which they
attribute to Macdonald. -/
theorem vandermonde_mul_facSchurTab {K : Type*} [CommRing K] :
    ∀ (n : ℕ) (b : ℤ → K) (ρ : YoungDiagram), ρ.length ≤ n →
      vandermondePoly (K := K) n * facSchurTab b n ρ = facSchurDet b n ρ := by
  intro n
  induction n with
  | zero =>
    intro b ρ hρ
    have hbot : ρ = ⊥ := by
      apply YoungDiagram.ext
      ext ⟨a, c⟩
      simp only [YoungDiagram.cells_bot, Finset.notMem_empty, iff_false, YoungDiagram.mem_cells]
      intro hm
      have hlt : a < ρ.colLen 0 := mem_iff_lt_colLen.mp (ρ.up_left_mem le_rfl (Nat.zero_le c) hm)
      have : ρ.length = ρ.colLen 0 := rfl
      omega
    subst hbot
    have htab : facSchurTab b 0 ⊥ = 1 := by
      unfold facSchurTab
      have hcard : (revTabs 0 ⊥).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ _ _ h => (notMem_bot _ h).elim,
          fun _ _ _ _ h => (notMem_bot _ h).elim, fun _ _ h => (notMem_bot _ h).elim⟩, ?_⟩
        ext E
        simp only [mem_revTabs, Finset.mem_singleton, true_iff]
        apply RevTab.ext; funext a j; exact E.empty a j (notMem_bot _)
      obtain ⟨E₀, hE₀⟩ := Finset.card_eq_one.mp hcard
      rw [hE₀, Finset.sum_singleton]
      simp
    simp [vandermondePoly, facSchurDet, htab]
  | succ n ih =>
    intro b ρ hρ
    rw [vandermondePoly_succ, facSchurTab_branch b n ρ hρ, facSchurDet_branch b n ρ hρ,
      mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun θ hθ => ?_
    have hθ_len : θ.length ≤ n := (mem_hStrips.mp hθ).2
    rw [mul_left_comm, ← map_mul, ih (fun k => b (k + 1)) θ hθ_len]

/-- The Vandermonde polynomial over an integral domain is nonzero. -/
theorem vandermondePoly_ne_zero {K : Type*} [CommRing K] [IsDomain K] (n : ℕ) :
    vandermondePoly (K := K) n ≠ 0 := by
  unfold vandermondePoly
  rw [Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  have hlt : i < j := (Finset.mem_filter.mp hj).2
  intro hsub
  have hc := congrArg (MvPolynomial.coeff (Finsupp.single i 1)) hsub
  simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_zero] at hc
  have hne : (Finsupp.single j 1 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := by
    intro h; have := congrArg (fun f : Fin n →₀ ℕ => f i) h
    simp [ne_of_gt hlt] at this
  simp [hne] at hc

/-- A permutation of the variables multiplies the Vandermonde polynomial by its sign. -/
theorem rename_vandermondePoly {K : Type*} [CommRing K] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ (vandermondePoly (K := K) n) =
      ((Equiv.Perm.sign σ : ℤ) : K) • vandermondePoly (K := K) n := by
  have hV_eq : vandermondePoly (K := K) n = facSchurDet (fun _ => (0 : K)) n ⊥ := by
    have h1 := vandermonde_mul_facSchurTab (K := K) n (fun _ => 0) ⊥ (by
      change (⊥ : YoungDiagram).colLen 0 ≤ n
      have h0 : (⊥ : YoungDiagram).colLen 0 = 0 := by
        by_contra hne
        exact YoungDiagram.notMem_bot _ (mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne))
      omega)
    have hbot : facSchurTab (fun _ => (0 : K)) n ⊥ = 1 := by
      unfold facSchurTab
      have hcard : (revTabs n ⊥).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ _ _ h => (notMem_bot _ h).elim,
          fun _ _ _ _ h => (notMem_bot _ h).elim, fun _ _ h => (notMem_bot _ h).elim⟩, ?_⟩
        ext E
        simp only [mem_revTabs, Finset.mem_singleton, true_iff]
        apply RevTab.ext; funext a j; exact E.empty a j (notMem_bot _)
      obtain ⟨E₀, hE₀⟩ := Finset.card_eq_one.mp hcard
      rw [hE₀, Finset.sum_singleton]; simp
    rw [hbot, mul_one] at h1
    exact h1
  rw [hV_eq, facSchurDet, AlgHom.map_det]
  have hmat : ((MvPolynomial.rename σ).mapMatrix
      (Matrix.of fun i j : Fin n =>
        facPow (fun _ => C (0 : K)) n (X i) ((⊥ : YoungDiagram).rowLen j.val + n - 1 - j.val))) =
      (Matrix.of fun i j : Fin n =>
        facPow (fun _ => C (0 : K)) n (X i) ((⊥ : YoungDiagram).rowLen j.val + n - 1 - j.val)).submatrix
        σ id := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
      id_eq, facPow, map_prod, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_C]
  rw [hmat, Matrix.det_permute, MvPolynomial.smul_eq_C_mul, map_intCast]

/-- A permutation of the variables multiplies the alternant by its sign. -/
theorem rename_facSchurDet {K : Type*} [CommRing K] (b : ℤ → K) (n : ℕ)
    (ρ : YoungDiagram) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ (facSchurDet b n ρ) =
      ((Equiv.Perm.sign σ : ℤ) : K) • facSchurDet b n ρ := by
  rw [facSchurDet, AlgHom.map_det]
  have hmat : ((MvPolynomial.rename σ).mapMatrix
      (Matrix.of fun i j : Fin n =>
        facPow (fun k => C (b k)) n (X i) (ρ.rowLen j.val + n - 1 - j.val))) =
      (Matrix.of fun i j : Fin n =>
        facPow (fun k => C (b k)) n (X i) (ρ.rowLen j.val + n - 1 - j.val)).submatrix
        σ id := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
      id_eq, facPow, map_prod, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_C]
  rw [hmat, Matrix.det_permute, MvPolynomial.smul_eq_C_mul, map_intCast]

/-- The polynomial `s_ρ(x‖b)` is symmetric. -/
theorem facSchurTab_isSymmetric {K : Type*} [CommRing K] [IsDomain K] (b : ℤ → K)
    (n : ℕ) (ρ : YoungDiagram) (hρ : ρ.length ≤ n) :
    (facSchurTab b n ρ).IsSymmetric := by
  intro σ
  have h := congrArg (MvPolynomial.rename σ) (vandermonde_mul_facSchurTab n b ρ hρ)
  rw [map_mul, rename_vandermondePoly, rename_facSchurDet, smul_mul_assoc] at h
  have hsign : (((Equiv.Perm.sign σ : ℤ) : K) • (vandermondePoly (K := K) n *
      MvPolynomial.rename σ (facSchurTab b n ρ))) =
      ((Equiv.Perm.sign σ : ℤ) : K) • (vandermondePoly (K := K) n * facSchurTab b n ρ) := by
    rw [h, ← vandermonde_mul_facSchurTab n b ρ hρ]
  have hmul : vandermondePoly (K := K) n * MvPolynomial.rename σ (facSchurTab b n ρ) =
      vandermondePoly (K := K) n * facSchurTab b n ρ := by
    have h1 := congrArg (fun p : MvPolynomial (Fin n) K =>
      ((Equiv.Perm.sign σ : ℤ) : K) • p) hsign
    simp only [smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, Int.cast_one, one_smul] at h1
    exact h1
  exact mul_left_cancel₀ (vandermondePoly_ne_zero n) hmul

/-- For injective `a`, the factorial power with parameters `a` vanishes at coordinate `i` of `a_ρ`
if and only if `ρ_i + n - 1 - i < m`. -/
theorem facPow_nodeA_eq_zero_iff {K : Type*} [CommRing K] [IsDomain K] {a : ℤ → K}
    (ha : Function.Injective a) (n : ℕ) (ρ : YoungDiagram) (i : Fin n) (m : ℕ) :
    facPow a n (nodeA a n ρ i) m = 0 ↔ ρ.rowLen i.val + n - 1 - i.val < m := by
  unfold facPow nodeA
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨r, hr, hzero⟩
    rw [Finset.mem_range] at hr
    have heq := ha (sub_eq_zero.mp hzero)
    have hi := i.isLt
    omega
  · intro hlt
    refine ⟨ρ.rowLen i.val + n - 1 - i.val, Finset.mem_range.mpr hlt, ?_⟩
    have hi := i.isLt
    have heq : (i.val : ℤ) + 1 - (ρ.rowLen i.val : ℤ) =
        (n : ℤ) - ((ρ.rowLen i.val + n - 1 - i.val : ℕ) : ℤ) := by omega
    rw [heq, sub_self]

/-- For injective `a` the Vandermonde polynomial is nonzero at `a_ρ`. -/
theorem eval_nodeA_vandermondePoly_ne_zero {K : Type*} [CommRing K] [IsDomain K] {a : ℤ → K}
    (ha : Function.Injective a) (n : ℕ) (ρ : YoungDiagram) :
    MvPolynomial.eval (nodeA a n ρ) (vandermondePoly (K := K) n) ≠ 0 := by
  unfold vandermondePoly
  rw [map_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [map_prod, Finset.prod_ne_zero_iff]
  intro j hj
  have hlt : i < j := (Finset.mem_filter.mp hj).2
  simp only [map_sub, eval_X, sub_ne_zero]
  exact ha.ne ((nodeIndex_strictMono ρ hlt).ne)

/-- **Vanishing Theorem, first part** (Molev–Sagan Theorem 2.1, p. 4, and Molev, p. 9). For
injective `a`, `s_μ(a_ρ‖a) = 0` unless `μ` is contained in `ρ`. -/
theorem facSchurTab_eval_zero_of_not_le {K : Type*} [CommRing K] [IsDomain K] {a : ℤ → K}
    (ha : Function.Injective a) {n : ℕ} {μ ρ : YoungDiagram}
    (hμ : μ.length ≤ n) (hnot : ¬ μ ≤ ρ) :
    MvPolynomial.eval (nodeA a n ρ) (facSchurTab a n μ) = 0 := by
  have h := congrArg (MvPolynomial.eval (nodeA a n ρ)) (vandermonde_mul_facSchurTab n a μ hμ)
  rw [map_mul] at h
  suffices hdet : MvPolynomial.eval (nodeA a n ρ) (facSchurDet a n μ) = 0 by
    rw [hdet] at h
    exact (mul_eq_zero.mp h).resolve_left (eval_nodeA_vandermondePoly_ne_zero ha n ρ)
  have hex : ∃ k : Fin n, ρ.rowLen k.val < μ.rowLen k.val := by
    by_contra hall
    push Not at hall
    apply hnot
    rintro ⟨i, c⟩ hic
    rw [mem_iff_lt_rowLen] at hic ⊢
    by_cases hi : i < n
    · exact hic.trans_le (hall ⟨i, hi⟩)
    · exfalso
      have hlt : i < μ.colLen 0 := mem_iff_lt_colLen.mp
        (μ.up_left_mem le_rfl (Nat.zero_le c) (mem_iff_lt_rowLen.mpr hic))
      have : μ.length = μ.colLen 0 := rfl
      omega
  obtain ⟨k, hk⟩ := hex
  rw [facSchurDet, RingHom.map_det, Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  have hpig : ∃ j : Fin n, j ≤ k ∧ k ≤ σ j := by
    by_contra hall
    push Not at hall
    let S : Finset (Fin n) := Finset.univ.filter (fun j => j ≤ k)
    let T : Finset (Fin n) := Finset.univ.filter (fun i => i < k)
    have himg : S.image σ ⊆ T := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨mem_univ _, hall j (Finset.mem_filter.mp hj).2⟩
    have hcard_le := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ σ.injective] at hcard_le
    have hS : S.card = k.val + 1 := by
      have : S = Finset.Iic k := by ext j; simp [S]
      rw [this, Fin.card_Iic]
    have hT : T.card = k.val := by
      have : T = Finset.Iio k := by ext i; simp [T]
      rw [this, Fin.card_Iio]
    omega
  obtain ⟨j, hjk, hkj⟩ := hpig
  let M_ev : Matrix (Fin n) (Fin n) K :=
    (MvPolynomial.eval (nodeA a n ρ)).mapMatrix
      (Matrix.of fun i j : Fin n =>
        facPow (fun m => C (a m)) n (X i) (μ.rowLen j.val + n - 1 - j.val))
  have hzero : M_ev (σ j) j = 0 := by
    simp only [M_ev, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, facPow,
      map_prod, map_sub, eval_X, eval_C]
    change facPow a n (nodeA a n ρ (σ j)) (μ.rowLen j.val + n - 1 - j.val) = 0
    rw [facPow_nodeA_eq_zero_iff ha]
    have h1 := ρ.rowLen_anti k.val (σ j).val hkj
    have h2 := μ.rowLen_anti j.val k.val hjk
    have hj := j.isLt
    have hσ := (σ j).isLt
    have hklt := k.isLt
    omega
  have hprod0 : (∏ i : Fin n, M_ev (σ i) i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) hzero
  change Equiv.Perm.sign σ • (∏ i : Fin n, M_ev (σ i) i) = 0
  rw [hprod0, smul_zero]

/-- **Vanishing Theorem, second part** (Molev–Sagan Theorem 2.1, p. 4, and Molev, p. 9). For
injective `a`, `s_ρ(a_ρ‖a) ≠ 0`. The sources also give the value, which we do not need. -/
theorem facSchurTab_eval_self_ne_zero {K : Type*} [CommRing K] [IsDomain K] {a : ℤ → K}
    (ha : Function.Injective a) {n : ℕ} {ρ : YoungDiagram} (hρ : ρ.length ≤ n) :
    MvPolynomial.eval (nodeA a n ρ) (facSchurTab a n ρ) ≠ 0 := by
  have h := congrArg (MvPolynomial.eval (nodeA a n ρ)) (vandermonde_mul_facSchurTab n a ρ hρ)
  rw [map_mul] at h
  intro hzero
  rw [hzero, mul_zero] at h
  have hdet_ne : MvPolynomial.eval (nodeA a n ρ) (facSchurDet a n ρ) ≠ 0 := by
    rw [facSchurDet, RingHom.map_det]
    rw [Matrix.det_of_isUpperTriangular]
    · rw [Finset.prod_ne_zero_iff]
      intro i _
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, facPow,
        map_prod, map_sub, eval_X, eval_C]
      change facPow a n (nodeA a n ρ i) (ρ.rowLen i.val + n - 1 - i.val) ≠ 0
      rw [ne_eq, facPow_nodeA_eq_zero_iff ha]
      exact lt_irrefl _
    · intro i j hij
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, facPow,
        map_prod, map_sub, eval_X, eval_C]
      change facPow a n (nodeA a n ρ i) (ρ.rowLen j.val + n - 1 - j.val) = 0
      rw [facPow_nodeA_eq_zero_iff ha]
      have hij' : j.val < i.val := hij
      have hanti := ρ.rowLen_anti j.val i.val hij'.le
      have hi := i.isLt
      have hj := j.isLt
      omega
  exact hdet_ne h.symm

/-- The diagram obtained from `μ` by adding a box at the end of row `k`, which is allowed for
`k = 0` and for `μ_k < μ_{k-1}`. -/
def addRowBox (μ : YoungDiagram) (k : ℕ) (hk : k = 0 ∨ μ.rowLen k < μ.rowLen (k - 1)) :
    YoungDiagram :=
  ⟨insert (k, μ.rowLen k) μ.cells, by
    intro x y hle hx
    simp only [Finset.mem_coe, Finset.mem_insert] at hx ⊢
    rcases hx with rfl | hmem
    · rcases eq_or_lt_of_le hle.1 with h1 | h1
      · rcases eq_or_lt_of_le hle.2 with h2 | h2
        · left; exact Prod.ext h1 h2
        · right; exact mem_iff_lt_rowLen.mpr (by rw [h1]; exact h2)
      · right
        have hkm1 : y.1 ≤ k - 1 := by omega
        have hk_ne : k ≠ 0 := by omega
        have hstrict : μ.rowLen k < μ.rowLen (k - 1) := hk.resolve_left hk_ne
        have hanti := μ.rowLen_anti y.1 (k - 1) hkm1
        exact mem_iff_lt_rowLen.mpr (hle.2.trans_lt (hstrict.trans_le hanti))
    · right; exact μ.isLowerSet hle hmem⟩

/-- Adding a box in row `k` increases the length of row `k` by one and leaves the other rows
unchanged. -/
theorem addRowBox_rowLen (μ : YoungDiagram) (k : ℕ) (hk) (i : ℕ) :
    (addRowBox μ k hk).rowLen i = if i = k then μ.rowLen k + 1 else μ.rowLen i := by
  have hiff : ∀ c, (i, c) ∈ addRowBox μ k hk ↔ c < (if i = k then μ.rowLen k + 1 else μ.rowLen i) := by
    intro c
    change (i, c) ∈ insert (k, μ.rowLen k) μ.cells ↔ _
    rw [Finset.mem_insert, YoungDiagram.mem_cells, mem_iff_lt_rowLen, Prod.mk.injEq]
    split_ifs with hi
    · subst hi; omega
    · constructor
      · rintro (⟨h1, _⟩ | h2)
        · exact (hi h1).elim
        · exact h2
      · intro h2; exact Or.inr h2
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    have := (hiff _).mp (mem_iff_lt_rowLen.mpr hgt)
    omega
  · by_contra hgt; push Not at hgt
    have := mem_iff_lt_rowLen.mp ((hiff _).mpr hgt)
    omega

/-- Adding a box in a row `k < n` to a diagram with at most `n` rows gives a diagram with at most
`n` rows. -/
theorem addRowBox_length_le {n : ℕ} {μ : YoungDiagram} (hμ : μ.length ≤ n)
    (k : Fin n) (hk : k.val = 0 ∨ μ.rowLen k.val < μ.rowLen (k.val - 1)) :
    (addRowBox μ k.val hk).length ≤ n := by
  by_contra hgt; push Not at hgt
  have hmem : (n, 0) ∈ addRowBox μ k.val hk := mem_iff_lt_colLen.mpr hgt
  have hpos : 0 < (addRowBox μ k.val hk).rowLen n := mem_iff_lt_rowLen.mp hmem
  have hne : n ≠ k.val := ne_of_gt k.isLt
  rw [addRowBox_rowLen] at hpos
  simp only [hne, ↓reduceIte] at hpos
  have hlt : n < μ.colLen 0 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hpos)
  have : μ.length = μ.colLen 0 := rfl
  omega

/-- The set of diagrams obtained from `μ` by adding a box in one of the rows `0, …, n - 1`. -/
def addBoxSet (n : ℕ) (μ : YoungDiagram) : Finset YoungDiagram :=
  (Finset.univ.filter (fun k : Fin n => k.val = 0 ∨ μ.rowLen k.val < μ.rowLen (k.val - 1))).attach.image
    (fun k => addRowBox μ k.1.val (by exact (Finset.mem_filter.mp k.2).2))

/-- Multiply column `k` of a matrix entrywise by a vector `w` and take the determinant. The sum over
`k` is `∑_i w_i` times the determinant of the matrix. -/
theorem sum_det_updateColumn_mul {K : Type*} [CommRing K] {n : ℕ} (w : Fin n → K)
    (M : Matrix (Fin n) (Fin n) K) :
    (∑ k : Fin n, Matrix.det (Matrix.of fun i j => if j = k then w i * M i j else M i j)) =
      (∑ i : Fin n, w i) * M.det := by
  simp_rw [Matrix.det_apply]
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.smul_sum, mul_smul_comm]
  congr 1
  have hterm (k : Fin n) :
      (∏ j : Fin n, (Matrix.of fun i j => if j = k then w i * M i j else M i j) (σ j) j) =
        w (σ k) * ∏ j : Fin n, M (σ j) j := by
    let g : Fin n → K := fun j => M (σ j) j
    have hsplit : (∏ j : Fin n, (if j = k then w (σ j) * g j else g j)) =
        (w (σ k) * g k) * ∏ j ∈ Finset.univ.erase k, g j := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => if j = k then w (σ j) * g j else g j) (Finset.mem_univ k)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    simp only [Matrix.of_apply]
    change (∏ j : Fin n, (if j = k then w (σ j) * g j else g j)) = w (σ k) * ∏ j : Fin n, g j
    rw [hsplit, mul_assoc, Finset.mul_prod_erase Finset.univ g (Finset.mem_univ k)]
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  exact Equiv.sum_comp σ w

/-- **Adding one box.** `(∑_i x_i - |a_μ|) · s_μ(x‖a) = ∑_{μ⁺} s_{μ⁺}(x‖a)`, where `μ⁺` runs over
the diagrams with at most `n` rows obtained from `μ` by adding a box. This is the unnumbered formula
in the proof of Molev–Sagan Proposition 3.2, p. 7, where it is attributed to Okounkov and Olshanski.
-/
theorem facSchurTab_pieri {K : Type*} [CommRing K] [IsDomain K] (a : ℤ → K)
    {n : ℕ} {μ : YoungDiagram} (hμ : μ.length ≤ n) :
    ((∑ i : Fin n, X i) - C (nodeSum a n μ)) * facSchurTab a n μ =
      ∑ μ' ∈ addBoxSet n μ, facSchurTab a n μ' := by
  apply mul_left_cancel₀ (vandermondePoly_ne_zero (K := K) n)
  rw [mul_left_comm, vandermonde_mul_facSchurTab n a μ hμ, Finset.mul_sum]
  have hrhs : ∑ μ' ∈ addBoxSet n μ, vandermondePoly (K := K) n * facSchurTab a n μ' =
      ∑ μ' ∈ addBoxSet n μ, facSchurDet a n μ' := by
    refine Finset.sum_congr rfl fun μ' hμ' => ?_
    unfold addBoxSet at hμ'
    obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hμ'
    exact vandermonde_mul_facSchurTab n a _ (addRowBox_length_le hμ k (Finset.mem_filter.mp hk).2)
  rw [hrhs]
  let P := MvPolynomial (Fin n) K
  let aC : ℤ → P := fun k => C (a k)
  let M : Matrix (Fin n) (Fin n) P :=
    Matrix.of fun i j => facPow aC n (X i) (μ.rowLen j.val + n - 1 - j.val)
  have hM : facSchurDet a n μ = M.det := rfl
  rw [hM, sub_mul, ← sum_det_updateColumn_mul (fun i : Fin n => (X i : P)) M]
  have hnode : C (nodeSum a n μ) * M.det =
      ∑ k : Fin n, C (nodeA a n μ k) * M.det := by
    rw [← Finset.sum_mul, nodeSum, map_sum]
  rw [hnode, ← Finset.sum_sub_distrib]
  have hcol (k : Fin n) :
      Matrix.det (Matrix.of fun i j => if j = k then X i * M i j else M i j) -
        C (nodeA a n μ k) * M.det =
      Matrix.det (Matrix.of fun i j =>
        if j = k then facPow aC n (X i) (μ.rowLen j.val + n - 1 - j.val + 1) else M i j) := by
    have hscale : C (nodeA a n μ k) * M.det =
        Matrix.det (Matrix.of fun i j => if j = k then C (nodeA a n μ k) * M i j else M i j) := by
      have hmat : Matrix.of (fun i j => if j = k then C (nodeA a n μ k) * M i j else M i j) =
          M * Matrix.diagonal (fun j => if j = k then C (nodeA a n μ k) else 1) := by
        ext i j; simp only [Matrix.of_apply, Matrix.mul_diagonal]; split_ifs <;> simp [mul_comm]
      rw [hmat, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ k]
      simp [mul_comm]
    rw [hscale]
    have hdet_sub (u v : Fin n → P) :
        Matrix.det (Matrix.of fun i j => if j = k then u i else M i j) -
          Matrix.det (Matrix.of fun i j => if j = k then v i else M i j) =
        Matrix.det (Matrix.of fun i j => if j = k then u i - v i else M i j) := by
      simp_rw [Matrix.det_apply]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← smul_sub]
      congr 1
      have hexp (w : Fin n → P) :
          (∏ j : Fin n, (Matrix.of fun i j => if j = k then w i else M i j) (σ j) j) =
            w (σ k) * ∏ j ∈ Finset.univ.erase k, M (σ j) j := by
        rw [← Finset.mul_prod_erase Finset.univ
          (fun j => (Matrix.of fun i j => if j = k then w i else M i j) (σ j) j)
          (Finset.mem_univ k)]
        simp only [Matrix.of_apply, ↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hexp u, hexp v, hexp (fun i => u i - v i)]
      ring
    have h1 : Matrix.of (fun i j => if j = k then X i * M i j else M i j) =
        Matrix.of (fun i j => if j = k then X i * M i k else M i j) := by
      ext i j; simp only [Matrix.of_apply]; split_ifs with h <;> [subst h; skip] <;> rfl
    have h2 : Matrix.of (fun i j => if j = k then C (nodeA a n μ k) * M i j else M i j) =
        Matrix.of (fun i j => if j = k then C (nodeA a n μ k) * M i k else M i j) := by
      ext i j; simp only [Matrix.of_apply]; split_ifs with h <;> [subst h; skip] <;> rfl
    rw [h1, h2, hdet_sub]
    congr 1; apply Matrix.ext; intro i j
    simp only [Matrix.of_apply]
    split_ifs with hjk
    · subst hjk
      simp only [M, Matrix.of_apply, facPow_succ]
      have hk := j.isLt
      have hidx : (n : ℤ) - ((μ.rowLen j.val + n - 1 - j.val : ℕ) : ℤ) =
          (j.val : ℤ) + 1 - (μ.rowLen j.val : ℤ) := by omega
      simp only [nodeA, aC, hidx]
      ring
    · rfl
  simp_rw [hcol]
  let validK := Finset.univ.filter (fun k : Fin n => k.val = 0 ∨ μ.rowLen k.val < μ.rowLen (k.val - 1))
  rw [← Finset.sum_subset (s₁ := validK) (Finset.subset_univ _)]
  · rw [← Finset.sum_attach validK]
    unfold addBoxSet
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun k _ => ?_
      unfold facSchurDet
      congr 1; apply Matrix.ext; intro i j
      simp only [Matrix.of_apply, addRowBox_rowLen]
      split_ifs with h1 h2 h2
      · rw [h2]; congr 1; have := j.isLt; omega
      · exact (h2 (congrArg Fin.val h1)).elim
      · exact (h1 (Fin.ext h2)).elim
      · rfl
    · intro k₁ _ k₂ _ heq
      apply Subtype.ext; apply Fin.ext
      by_contra hne
      have hrow := congrArg (fun ρ : YoungDiagram => ρ.rowLen k₁.1.val) heq
      rw [addRowBox_rowLen, addRowBox_rowLen] at hrow
      simp only [↓reduceIte, hne] at hrow
      omega
  · intro k _ hk_not
    simp only [validK, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hk_not
    obtain ⟨hk0, hge⟩ := hk_not
    have hanti := μ.rowLen_anti (k.val - 1) k.val (by omega)
    have heq_row : μ.rowLen k.val = μ.rowLen (k.val - 1) := le_antisymm hanti hge
    let kprev : Fin n := ⟨k.val - 1, by omega⟩
    have hne : kprev ≠ k := fun h => by have := congrArg Fin.val h; dsimp [kprev] at this; omega
    apply Matrix.det_zero_of_column_eq hne
    intro i
    simp only [Matrix.of_apply, hne, ↓reduceIte, M]
    congr 1
    dsimp [kprev]; have := k.isLt; omega

/-- The coefficient of a monomial in a product `∏_{i ∈ s} p_i`, where `p_i` involves only the
variable `x_i`, is the product of the corresponding coefficients of the `p_i`. -/
theorem coeff_prod_single_var {K : Type*} [CommRing K] {n : ℕ}
    (s : Finset (Fin n)) (p : Fin n → MvPolynomial (Fin n) K)
    (hp : ∀ i ∈ s, ∀ d : Fin n →₀ ℕ, MvPolynomial.coeff d (p i) ≠ 0 → ∀ j ≠ i, d j = 0) :
    ∀ d : Fin n →₀ ℕ,
      MvPolynomial.coeff d (∏ i ∈ s, p i) =
        if ∀ j, j ∉ s → d j = 0 then
          ∏ i ∈ s, MvPolynomial.coeff (Finsupp.single i (d i)) (p i)
        else 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro d
    simp only [Finset.prod_empty, Finset.notMem_empty, not_false_eq_true, forall_const,
      MvPolynomial.coeff_one]
    have hiff : (0 = d) ↔ (∀ j, d j = 0) := by
      constructor
      · rintro rfl j; simp
      · intro h; ext j; simp [h j]
    by_cases h0 : ∀ j, d j = 0
    · have h0' : 0 = d := hiff.mpr h0
      simp [h0, h0']
    · have h0' : 0 ≠ d := fun h => h0 (hiff.mp h)
      simp [h0, h0']
  | @insert x s hxs ih =>
    intro d
    rw [Finset.prod_insert hxs, MvPolynomial.coeff_mul]
    have hp_s : ∀ i ∈ s, ∀ e : Fin n →₀ ℕ, MvPolynomial.coeff e (p i) ≠ 0 → ∀ j ≠ i, e j = 0 :=
      fun i hi => hp i (Finset.mem_insert_of_mem hi)
    have ih_s := ih hp_s
    let a₀ : Fin n →₀ ℕ := Finsupp.single x (d x)
    let b₀ : Fin n →₀ ℕ := d - a₀
    have hab : a₀ + b₀ = d := by
      ext j; by_cases hj : j = x
      · subst hj; simp [a₀, b₀]
      · simp [a₀, b₀]
    have hb₀_x : b₀ x = 0 := by simp [a₀, b₀]
    have hb₀_ne : ∀ j ≠ x, b₀ j = d j := fun j hj => by simp [a₀, b₀, hj]
    rw [Finset.sum_eq_single (a₀, b₀)]
    · rw [ih_s b₀]
      have hcond : (∀ j, j ∉ s → b₀ j = 0) ↔ (∀ j, j ∉ insert x s → d j = 0) := by
        constructor
        · intro h j hj
          rw [Finset.mem_insert, not_or] at hj
          rw [← hb₀_ne j hj.1]; exact h j hj.2
        · intro h j hj
          by_cases hjx : j = x
          · subst hjx; exact hb₀_x
          · rw [hb₀_ne j hjx]; exact h j (by rw [Finset.mem_insert, not_or]; exact ⟨hjx, hj⟩)
      by_cases hc : ∀ j, j ∉ insert x s → d j = 0
      · have hc' : ∀ j, j ∉ s → b₀ j = 0 := hcond.mpr hc
        rw [ite_eq_left_iff.mpr (fun hn => (hn hc').elim),
          ite_eq_left_iff.mpr (fun hn => (hn hc).elim), Finset.prod_insert hxs]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hix : i ≠ x := fun h => hxs (h ▸ hi)
        rw [hb₀_ne i hix]
      · have hc' : ¬ ∀ j, j ∉ s → b₀ j = 0 := fun h => hc (hcond.mp h)
        rw [ite_eq_right_iff.mpr (fun h => (hc' h).elim),
          ite_eq_right_iff.mpr (fun h => (hc h).elim), mul_zero]
    · rintro ⟨a, b⟩ hmem hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
      by_contra hnz
      have ha_ne : MvPolynomial.coeff a (p x) ≠ 0 := left_ne_zero_of_mul hnz
      have hb_ne : MvPolynomial.coeff b (∏ i ∈ s, p i) ≠ 0 := right_ne_zero_of_mul hnz
      rw [ih_s b] at hb_ne
      have hb_cond : ∀ j, j ∉ s → b j = 0 := by
        by_contra hc; simp [hc] at hb_ne
      have ha_other := hp x (Finset.mem_insert_self x s) a ha_ne
      apply hne
      apply Prod.ext
      · ext j
        by_cases hj : j = x
        · subst hj
          have h1 : a j + b j = d j := by rw [← hmem]; rfl
          have hb0 : b j = 0 := hb_cond j hxs
          simp [a₀]; omega
        · simp [a₀, hj, ha_other j hj]
      · ext j
        dsimp only
        by_cases hj : j = x
        · subst hj; rw [hb₀_x, hb_cond j hxs]
        · have h1 : a j + b j = d j := by rw [← hmem]; rfl
          rw [hb₀_ne j hj]
          rw [ha_other j hj, zero_add] at h1
          exact h1
    · intro hnot
      exfalso; apply hnot
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr hab

/-- Over a field of characteristic zero every symmetric polynomial in `n` variables is a linear
combination of the polynomials `s_ρ(x‖a)` with `ρ` of at most `n` rows. -/
theorem exists_facSchur_expansion {K : Type*} [Field K] [CharZero K] (a : ℤ → K) (n : ℕ)
    (f : MvPolynomial (Fin n) K) (hf : f.IsSymmetric) :
    ∃ c : YoungDiagram →₀ K,
      (∀ ρ ∈ c.support, ρ.length ≤ n) ∧
      f = c.sum (fun ρ r => C r * facSchurTab a n ρ) := by
  let lexOrd : (Fin n →₀ ℕ) → List ℕ := fun m => List.ofFn (fun i : Fin n => m i)
  have hlex_inj : Function.Injective lexOrd := by
    intro m₁ m₂ h
    ext i
    have := congrArg (fun l => l[i.val]?) h
    simp [lexOrd, i.isLt] at this
    exact this
  let expOf (ρ : YoungDiagram) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i : Fin n => ρ.rowLen i.val + n - 1 - i.val)
  have hexpOf_apply (ρ : YoungDiagram) (i : Fin n) :
      expOf ρ i = ρ.rowLen i.val + n - 1 - i.val := rfl
  have hfacPow_deg (x : Fin n) (m : ℕ) :
      ∀ d : Fin n →₀ ℕ, MvPolynomial.coeff d (facPow (fun k => C (a k)) n (X x) m) ≠ 0 →
        (∀ j ≠ x, d j = 0) ∧ d x ≤ m := by
    induction m with
    | zero =>
      intro d hd
      rw [facPow_zero, MvPolynomial.coeff_one] at hd
      split_ifs at hd with h0
      · subst h0; simp
      · exact (hd rfl).elim
    | succ m ih =>
      intro d hd
      rw [facPow_succ, mul_sub, MvPolynomial.coeff_sub] at hd
      by_cases h1 : MvPolynomial.coeff d (facPow (fun k => C (a k)) n (X x) m * X x) ≠ 0
      · rw [MvPolynomial.coeff_mul_X'] at h1
        split_ifs at h1 with hdx
        · obtain ⟨hother, hle⟩ := ih (d - Finsupp.single x 1) h1
          refine ⟨fun j hj => ?_, ?_⟩
          · have h0 := hother j hj
            change d j - (Finsupp.single x 1) j = 0 at h0
            rw [Finsupp.single_eq_of_ne hj, tsub_zero] at h0
            exact h0
          · have hx : (d - Finsupp.single x 1 : Fin n →₀ ℕ) x = d x - 1 := by
              change d x - (Finsupp.single x 1) x = d x - 1
              simp
            omega
        · exact (h1 rfl).elim
      · push Not at h1
        have h2 : MvPolynomial.coeff d (C (a ((n : ℤ) - m)) * facPow (fun k => C (a k)) n (X x) m) ≠ 0 := by
          intro h2
          rw [mul_comm] at h2
          exact hd (by rw [h1, h2, sub_self])
        rw [MvPolynomial.coeff_C_mul] at h2
        obtain ⟨hother, hle⟩ := ih d (right_ne_zero_of_mul h2)
        exact ⟨hother, by omega⟩
  have hfacPow_lead (x : Fin n) (m : ℕ) :
      MvPolynomial.coeff (Finsupp.single x m) (facPow (fun k => C (a k)) n (X x) m) = 1 := by
    induction m with
    | zero => simp [facPow_zero]
    | succ m ih =>
      rw [facPow_succ, mul_sub, MvPolynomial.coeff_sub, mul_comm (facPow _ _ _ _) (C _),
        MvPolynomial.coeff_C_mul]
      have h2 : MvPolynomial.coeff (Finsupp.single x (m + 1)) (facPow (fun k => C (a k)) n (X x) m) = 0 := by
        by_contra hne
        have := (hfacPow_deg x m _ hne).2
        simp at this
      rw [h2, mul_zero, sub_zero, MvPolynomial.coeff_mul_X']
      simp only [Finsupp.mem_support_iff, Finsupp.single_eq_same, ne_eq, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, not_false_eq_true, ↓reduceIte]
      have hsub : Finsupp.single x (m + 1) - Finsupp.single x 1 = Finsupp.single x m := by
        ext j; by_cases hj : j = x <;> simp [hj]
      rw [hsub, ih]
  have hprod_coeff (ρ : YoungDiagram) (σ : Equiv.Perm (Fin n)) (d : Fin n →₀ ℕ) :
      MvPolynomial.coeff d (∏ j : Fin n,
        facPow (fun k => C (a k)) n (X (σ j)) (ρ.rowLen j.val + n - 1 - j.val)) =
      ∏ i : Fin n, MvPolynomial.coeff (Finsupp.single i (d i))
        (facPow (fun k => C (a k)) n (X i) (ρ.rowLen (σ.symm i).val + n - 1 - (σ.symm i).val)) := by
    have hperm : (∏ j : Fin n, facPow (fun k => C (a k)) n (X (σ j))
        (ρ.rowLen j.val + n - 1 - j.val)) =
        ∏ i : Fin n, facPow (fun k => C (a k)) n (X i)
          (ρ.rowLen (σ.symm i).val + n - 1 - (σ.symm i).val) := by
      rw [← Equiv.prod_comp σ.symm]; simp
    rw [hperm, coeff_prod_single_var Finset.univ _ (fun i _ e he => (hfacPow_deg i _ e he).1)]
    simp
  have hdet_lead (ρ : YoungDiagram) :
      MvPolynomial.coeff (expOf ρ) (facSchurDet a n ρ) = 1 ∧
      ∀ d : Fin n →₀ ℕ, MvPolynomial.coeff d (facSchurDet a n ρ) ≠ 0 →
        d = expOf ρ ∨ List.Lex (· < ·) (lexOrd d) (lexOrd (expOf ρ)) := by
    have hprod_deg (σ : Equiv.Perm (Fin n)) (d : Fin n →₀ ℕ)
        (hd : MvPolynomial.coeff d (∏ j : Fin n,
          facPow (fun k => C (a k)) n (X (σ j)) (ρ.rowLen j.val + n - 1 - j.val)) ≠ 0) :
        ∀ i : Fin n, d i ≤ ρ.rowLen (σ.symm i).val + n - 1 - (σ.symm i).val := by
      rw [hprod_coeff, Finset.prod_ne_zero_iff] at hd
      intro i
      have hne := hd i (mem_univ i)
      have hle := (hfacPow_deg i _ (Finsupp.single i (d i)) hne).2
      simpa using hle
    have hstrict : StrictAnti (fun j : Fin n => ρ.rowLen j.val + n - 1 - j.val) := by
      intro j₁ j₂ hlt
      dsimp only
      have hanti := ρ.rowLen_anti j₁.val j₂.val hlt.le
      have h1 := j₁.isLt; have h2 := j₂.isLt; have hlt' : j₁.val < j₂.val := hlt
      omega
    have hprod_eq_exp (σ : Equiv.Perm (Fin n))
        (h : ∀ i : Fin n, expOf ρ i ≤ ρ.rowLen (σ.symm i).val + n - 1 - (σ.symm i).val) :
        σ = 1 := by
      have hsymm_eq : ∀ k : ℕ, (hk : k < n) → σ.symm ⟨k, hk⟩ = ⟨k, hk⟩ := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro hk
          let fk : Fin n := ⟨k, hk⟩
          have hk_le := h fk
          rw [hexpOf_apply] at hk_le
          have hle_val : (σ.symm fk).val ≤ k := by
            by_contra hgt; push Not at hgt
            exact absurd hk_le (not_le_of_gt (hstrict (show fk < σ.symm fk from hgt)))
          rcases eq_or_lt_of_le hle_val with heq | hlt
          · exact Fin.ext heq
          · exfalso
            have hfix := ih (σ.symm fk).val hlt (σ.symm fk).isLt
            have hfin : (⟨(σ.symm fk).val, (σ.symm fk).isLt⟩ : Fin n) = σ.symm fk := Fin.ext rfl
            rw [hfin] at hfix
            have hinj := σ.symm.injective hfix
            exact (ne_of_lt hlt) (congrArg Fin.val hinj)
      ext i
      have hi := hsymm_eq i.val i.isLt
      have h1 : σ (σ.symm i) = σ i := congrArg σ hi
      simp only [Equiv.apply_symm_apply] at h1
      exact congrArg Fin.val h1.symm
    constructor
    · rw [facSchurDet, Matrix.det_apply, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
      · simp only [Equiv.Perm.sign_one, one_smul, Matrix.of_apply, Equiv.Perm.coe_one, id_eq]
        have h1 : (∏ i : Fin n, facPow (fun k => C (a k)) n (X i) (ρ.rowLen i.val + n - 1 - i.val)) =
            ∏ j : Fin n, facPow (fun k => C (a k)) n (X ((1 : Equiv.Perm (Fin n)) j))
              (ρ.rowLen j.val + n - 1 - j.val) := rfl
        rw [h1, hprod_coeff]
        refine Finset.prod_eq_one fun i _ => ?_
        have hsymm1 : ((1 : Equiv.Perm (Fin n)).symm i) = i := rfl
        rw [hsymm1, hexpOf_apply]
        exact hfacPow_lead i (ρ.rowLen i.val + n - 1 - i.val)
      · intro σ _ hσ
        rw [MvPolynomial.coeff_smul]
        suffices h0 : MvPolynomial.coeff (expOf ρ) (∏ j : Fin n,
            facPow (fun k => C (a k)) n (X (σ j)) (ρ.rowLen j.val + n - 1 - j.val)) = 0 by
          simp [Matrix.of_apply, h0]
        by_contra hne
        exact hσ (hprod_eq_exp σ (hprod_deg σ (expOf ρ) hne))
      · intro h; exact (h (mem_univ _)).elim
    · intro d hd
      rw [facSchurDet, Matrix.det_apply, MvPolynomial.coeff_sum] at hd
      obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      rw [MvPolynomial.coeff_smul] at hσ
      have hbd := hprod_deg σ d (right_ne_zero_of_smul hσ)
      by_cases heq : d = expOf ρ
      · exact Or.inl heq
      · right
        have hex_ne : ∃ i : Fin n, d i ≠ expOf ρ i := by
          by_contra hall; push Not at hall; exact heq (Finsupp.ext hall)
        let Sdiff : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => d i ≠ expOf ρ i)
        have hSdiff : Sdiff.Nonempty := by
          obtain ⟨i, hi⟩ := hex_ne; exact ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, hi⟩⟩
        let i₀ : Fin n := Sdiff.min' hSdiff
        have hi₀_ne : d i₀ ≠ expOf ρ i₀ := (Finset.mem_filter.mp (Sdiff.min'_mem hSdiff)).2
        have hi₀_eq : ∀ j : Fin n, j < i₀ → d j = expOf ρ j := by
          intro j hji
          by_contra hne
          exact not_lt_of_ge (Sdiff.min'_le j (Finset.mem_filter.mpr ⟨mem_univ _, hne⟩)) hji
        have hi₀_lt : d i₀ < expOf ρ i₀ := by
          have hfix_nat : ∀ k : ℕ, (hk : k < n) → k < i₀.val → σ.symm ⟨k, hk⟩ = ⟨k, hk⟩ := by
            intro k
            induction k using Nat.strong_induction_on with
            | h k ih =>
              intro hk hki
              let fk : Fin n := ⟨k, hk⟩
              have hle := hbd fk
              rw [hi₀_eq fk hki, hexpOf_apply] at hle
              have hle_v : (σ.symm fk).val ≤ k := by
                by_contra hgt; push Not at hgt
                exact absurd hle (not_le_of_gt (hstrict (show fk < σ.symm fk from hgt)))
              rcases eq_or_lt_of_le hle_v with heq' | hlt'
              · exact Fin.ext heq'
              · exfalso
                have hf := ih (σ.symm fk).val hlt' (σ.symm fk).isLt (lt_trans hlt' hki)
                have hfin : (⟨(σ.symm fk).val, (σ.symm fk).isLt⟩ : Fin n) = σ.symm fk := Fin.ext rfl
                rw [hfin] at hf
                exact (ne_of_lt hlt') (congrArg Fin.val (σ.symm.injective hf))
          have hfix : ∀ j : Fin n, j < i₀ → σ.symm j = j := fun j hj =>
            hfix_nat j.val j.isLt hj
          have hge_i₀ : i₀ ≤ σ.symm i₀ := by
            by_contra hlt; push Not at hlt
            have hf := hfix (σ.symm i₀) hlt
            exact (ne_of_lt hlt) (σ.symm.injective hf)
          have hle_i₀ := hbd i₀
          have hmon : ρ.rowLen (σ.symm i₀).val + n - 1 - (σ.symm i₀).val ≤
              ρ.rowLen i₀.val + n - 1 - i₀.val := by
            rcases eq_or_lt_of_le hge_i₀ with heq' | hlt'
            · rw [← heq']
            · exact (hstrict hlt').le
          rw [hexpOf_apply] at hi₀_ne ⊢
          omega
        have hlex_aux : ∀ (l₁ l₂ : List ℕ) (hlen : l₁.length = l₂.length),
            ∀ k : ℕ, (hk : k < l₁.length) →
              (∀ j (hj : j < k), l₁[j]'(lt_trans hj hk) = l₂[j]'(by omega)) →
              l₁[k]'hk < l₂[k]'(by omega) →
              List.Lex (· < ·) l₁ l₂ := by
          intro l₁
          induction l₁ with
          | nil => intro l₂ _ k hk; simp at hk
          | cons a t₁ ih =>
            intro l₂ hlen k hk hprev hlt
            cases l₂ with
            | nil => simp at hlen
            | cons b t₂ =>
              cases k with
              | zero =>
                exact List.Lex.rel (by simpa using hlt)
              | succ k =>
                have hab : a = b := by simpa using hprev 0 (Nat.succ_pos k)
                subst hab
                exact List.Lex.cons (ih t₂ (by simpa using hlen) k (by simpa using hk)
                  (fun j hj => by simpa using hprev (j + 1) (Nat.succ_lt_succ hj))
                  (by simpa using hlt))
        exact hlex_aux (lexOrd d) (lexOrd (expOf ρ)) (by simp [lexOrd]) i₀.val
          (by simp [lexOrd, i₀.isLt])
          (fun j hj => by
            simp only [lexOrd, List.getElem_ofFn]
            exact hi₀_eq ⟨j, lt_trans hj i₀.isLt⟩ hj)
          (by simp only [lexOrd, List.getElem_ofFn]; exact hi₀_lt)
  let IsAlt (g : MvPolynomial (Fin n) K) : Prop :=
    ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ g = ((Equiv.Perm.sign σ : ℤ) : K) • g
  have hlex_lt_trans : ∀ {a b c : List ℕ},
      List.Lex (· < ·) a b → List.Lex (· < ·) b c → List.Lex (· < ·) a c := by
    intro a b c hab hbc
    induction hab generalizing c with
    | nil =>
      cases hbc with
      | rel _ => exact List.Lex.nil
      | cons _ => exact List.Lex.nil
    | rel h =>
      cases hbc with
      | rel h' => exact List.Lex.rel (lt_trans h h')
      | cons _ => exact List.Lex.rel h
    | cons _ ih =>
      cases hbc with
      | rel h' => exact List.Lex.rel h'
      | cons h' => exact List.Lex.cons (ih h')
  have hlex_irrefl : ∀ (l : List ℕ), ¬ List.Lex (· < ·) l l := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons a t ih =>
      intro h; cases h with
      | rel hlt => exact lt_irrefl _ hlt
      | cons h' => exact ih h'
  have hlex_total : ∀ (l₁ l₂ : List ℕ), l₁.length = l₂.length →
      l₁ = l₂ ∨ List.Lex (· < ·) l₁ l₂ ∨ List.Lex (· < ·) l₂ l₁ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ hl; cases l₂ with
      | nil => exact Or.inl rfl
      | cons _ _ => simp at hl
    | cons a t₁ ih =>
      intro l₂ hl; cases l₂ with
      | nil => simp at hl
      | cons b t₂ =>
        rcases lt_trichotomy a b with h | rfl | h
        · exact Or.inr (Or.inl (List.Lex.rel h))
        · rcases ih t₂ (by simpa using hl) with rfl | h' | h'
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (List.Lex.cons h'))
          · exact Or.inr (Or.inr (List.Lex.cons h'))
        · exact Or.inr (Or.inr (List.Lex.rel h))
  have halt_expand : ∀ (D : ℕ) (g : MvPolynomial (Fin n) K),
      IsAlt g → (∀ d ∈ g.support, ∀ i : Fin n, d i ≤ D) →
      ∃ c : YoungDiagram →₀ K,
        (∀ ρ ∈ c.support, ρ.length ≤ n) ∧
        g = c.sum (fun ρ r => C r * facSchurDet a n ρ) := by
    intro D
    let box : Finset (Fin n →₀ ℕ) :=
      (Fintype.piFinset (fun _ : Fin n => Finset.range (D + 1))).image
        (fun f => Finsupp.equivFunOnFinite.symm f)
    have hmem_box : ∀ d : Fin n →₀ ℕ, (∀ i, d i ≤ D) → d ∈ box := by
      intro d hd
      refine Finset.mem_image.mpr ⟨fun i => d i, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]; intro i; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hd i))
      · ext i; simp
    suffices haux : ∀ (k : ℕ) (g : MvPolynomial (Fin n) K),
        IsAlt g → (∀ d ∈ g.support, ∀ i : Fin n, d i ≤ D) →
        (box.filter (fun d => ∃ m ∈ g.support, d = m ∨ List.Lex (· < ·) (lexOrd d) (lexOrd m))).card ≤ k →
        ∃ c : YoungDiagram →₀ K,
          (∀ ρ ∈ c.support, ρ.length ≤ n) ∧
          g = c.sum (fun ρ r => C r * facSchurDet a n ρ) by
      intro g hg hbd
      exact haux box.card g hg hbd (Finset.card_filter_le _ _)
    intro k
    induction k with
    | zero =>
      intro g _ hbd hcard
      have hg0 : g = 0 := by
        by_contra hne
        obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hne)
        have hm_in : m ∈ box.filter (fun d => ∃ m' ∈ g.support, d = m' ∨ List.Lex (· < ·) (lexOrd d) (lexOrd m')) :=
          Finset.mem_filter.mpr ⟨hmem_box m (hbd m hm), m, hm, Or.inl rfl⟩
        have hpos := Finset.card_pos.mpr ⟨m, hm_in⟩
        omega
      subst hg0
      exact ⟨0, by simp, by simp⟩
    | succ k ih =>
      intro g hg hbd hcard
      by_cases hg0 : g = 0
      · subst hg0; exact ⟨0, by simp, by simp⟩
      have hne_supp : g.support.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hg0)
      have hex_max_gen : ∀ s : Finset (Fin n →₀ ℕ), s.Nonempty →
          ∃ m ∈ s, ∀ d ∈ s, d = m ∨ List.Lex (· < ·) (lexOrd d) (lexOrd m) := by
        intro s hs
        induction hs using Finset.Nonempty.cons_induction with
        | singleton a => exact ⟨a, mem_singleton_self _, fun d hd => Or.inl (mem_singleton.mp hd)⟩
        | cons a s ha hs ihs =>
          obtain ⟨m, hm, hmax⟩ := ihs
          rcases hlex_total (lexOrd a) (lexOrd m) (by simp [lexOrd]) with heq | hlt | hgt
          · exact ⟨m, mem_cons_of_mem hm, fun d hd => by
              rcases mem_cons.mp hd with rfl | hd'
              · exact Or.inl (hlex_inj heq)
              · exact hmax d hd'⟩
          · exact ⟨m, mem_cons_of_mem hm, fun d hd => by
              rcases mem_cons.mp hd with rfl | hd'
              · exact Or.inr hlt
              · exact hmax d hd'⟩
          · exact ⟨a, mem_cons_self _ _, fun d hd => by
              rcases mem_cons.mp hd with rfl | hd'
              · exact Or.inl rfl
              · rcases hmax d hd' with rfl | hdm
                · exact Or.inr hgt
                · exact Or.inr (hlex_lt_trans hdm hgt)⟩
      obtain ⟨m, hm, hmax⟩ := hex_max_gen g.support hne_supp
      have hm_strict : ∀ i j : Fin n, i < j → m j < m i := by
        intro i j hij
        let τ := Equiv.swap i j
        have hcoeff_swap : MvPolynomial.coeff (m.mapDomain τ) g = - MvPolynomial.coeff m g := by
          have h1 := congrArg (MvPolynomial.coeff (m.mapDomain τ)) (hg τ)
          rw [MvPolynomial.coeff_rename_mapDomain _ τ.injective,
            Equiv.Perm.sign_swap (ne_of_lt hij), Units.val_neg, Units.val_one,
            Int.cast_neg, Int.cast_one, neg_smul, one_smul, MvPolynomial.coeff_neg] at h1
          exact (neg_eq_iff_eq_neg.mp h1.symm)
        have hne_m : MvPolynomial.coeff m g ≠ 0 := MvPolynomial.mem_support_iff.mp hm
        have hmem_swap : m.mapDomain τ ∈ g.support := by
          rw [MvPolynomial.mem_support_iff, hcoeff_swap]; exact neg_ne_zero.mpr hne_m
        have hne_exp : m.mapDomain τ ≠ m := by
          intro heq
          rw [heq] at hcoeff_swap
          have h2 : (2 : K) * MvPolynomial.coeff m g = 0 := by
            have := eq_neg_iff_add_eq_zero.mp hcoeff_swap
            linear_combination this
          have h2ne : (2 : K) ≠ 0 := by norm_num
          exact hne_m ((mul_eq_zero.mp h2).resolve_left h2ne)
        have hlt_lex : List.Lex (· < ·) (lexOrd (m.mapDomain τ)) (lexOrd m) :=
          (hmax _ hmem_swap).resolve_left hne_exp
        have hmap_apply : ∀ x : Fin n, (m.mapDomain τ) x = m (τ x) := by
          intro x
          have h1 : (m.mapDomain τ) (τ (τ x)) = m (τ x) :=
            Finsupp.mapDomain_apply τ.injective m (τ x)
          simp only [τ, Equiv.swap_apply_self] at h1
          exact h1
        have hlt_aux : ∀ (l₁ l₂ : List ℕ) (hlen : l₁.length = l₂.length),
            List.Lex (· < ·) l₁ l₂ →
            ∀ (r : ℕ) (hr : r < l₁.length),
              (∀ t (ht : t < r), l₁[t]'(lt_trans ht hr) = l₂[t]'(by omega)) →
              l₁[r]'hr ≤ l₂[r]'(by omega) := by
          intro l₁
          induction l₁ with
          | nil => intro l₂ _ _ r hr; simp at hr
          | cons a t₁ ih =>
            intro l₂ hlen hlex r hr hprev
            cases l₂ with
            | nil => simp at hlen
            | cons b t₂ =>
              cases r with
              | zero =>
                cases hlex with
                | rel hlt => exact le_of_lt (by simpa using hlt)
                | cons _ => exact le_rfl
              | succ r =>
                have hab : a = b := by simpa using hprev 0 (Nat.succ_pos r)
                subst hab
                cases hlex with
                | rel hlt => exact (lt_irrefl _ hlt).elim
                | cons hlex' =>
                  exact ih t₂ (by simpa using hlen) hlex' r (by simpa using hr)
                    (fun t ht => by simpa using hprev (t + 1) (Nat.succ_lt_succ ht))
        have hle_ij : m j ≤ m i := by
          have h := hlt_aux (lexOrd (m.mapDomain τ)) (lexOrd m) (by simp [lexOrd]) hlt_lex
            i.val (by simp [lexOrd, i.isLt]) (fun t ht => by
              simp only [lexOrd, List.getElem_ofFn, hmap_apply]
              have ht1 : (⟨t, lt_trans ht i.isLt⟩ : Fin n) ≠ i := by
                intro he; exact ne_of_lt ht (congrArg Fin.val he)
              have ht2 : (⟨t, lt_trans ht i.isLt⟩ : Fin n) ≠ j := by
                intro he; exact ne_of_lt (lt_trans ht hij) (congrArg Fin.val he)
              simp [τ, Equiv.swap_apply_of_ne_of_ne ht1 ht2])
          simp only [lexOrd, List.getElem_ofFn, hmap_apply, τ, Equiv.swap_apply_left] at h
          exact h
        have hne_ij : m j ≠ m i := by
          intro heq
          apply hne_exp
          ext x
          rw [hmap_apply]
          by_cases hx1 : x = i
          · subst hx1; simp [τ, heq]
          · by_cases hx2 : x = j
            · subst hx2; simp [τ, heq]
            · simp [τ, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
        omega
      have hm_ge : ∀ i : Fin n, n - 1 - i.val ≤ m i := by
        intro i
        suffices hstep : ∀ s : ℕ, (hs : i.val + s < n) → s ≤ m i by
          exact hstep (n - 1 - i.val) (by have := i.isLt; omega)
        intro s
        induction s generalizing i with
        | zero => intro _; exact Nat.zero_le _
        | succ s ih =>
          intro hs
          have h1 := ih ⟨i.val + 1, by omega⟩ (by dsimp only; omega)
          have h2 := hm_strict i ⟨i.val + 1, by omega⟩ (by simp [Fin.lt_def])
          omega
      have hρ_sorted : (List.ofFn (fun i : Fin n => m i - (n - 1 - i.val))).SortedGE := by
        rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
        intro i₁ i₂ h₁ h₂ hlt
        simp only [List.length_ofFn] at h₁ h₂
        simp only [List.getElem_ofFn]
        have hge1 := hm_ge ⟨i₁, h₁⟩
        have hge2 := hm_ge ⟨i₂, h₂⟩
        have hdiff : ∀ t : ℕ, (ht : i₁ + t < n) → m ⟨i₁ + t, ht⟩ + t ≤ m ⟨i₁, h₁⟩ := by
          intro t
          induction t with
          | zero => intro _; simp
          | succ t iht =>
            intro ht
            have hstep1 := iht (by omega)
            have hstep2 := hm_strict ⟨i₁ + t, by omega⟩ ⟨i₁ + (t + 1), ht⟩ (by simp [Fin.lt_def])
            omega
        have hd := hdiff (i₂ - i₁) (by omega)
        have hfin : (⟨i₁ + (i₂ - i₁), by omega⟩ : Fin n) = ⟨i₂, h₂⟩ := Fin.ext (by dsimp only; omega)
        rw [hfin] at hd
        dsimp only at hge1 hge2
        omega
      let ρ : YoungDiagram :=
        YoungDiagram.ofRowLens (List.ofFn (fun i : Fin n => m i - (n - 1 - i.val))) hρ_sorted
      have hρ_row (i : Fin n) : ρ.rowLen i.val = m i - (n - 1 - i.val) := by
        have hlen : i.val < (List.ofFn (fun i : Fin n => m i - (n - 1 - i.val))).length := by
          simp [i.isLt]
        have h := YoungDiagram.rowLen_ofRowLens (i := ⟨i.val, hlen⟩) (hw := hρ_sorted)
        simpa [ρ] using h
      have hρ_len : ρ.length ≤ n := by
        by_contra hgt; push Not at hgt
        have hm' : (n, 0) ∈ ρ := mem_iff_lt_colLen.mpr hgt
        have hlt := (YoungDiagram.mem_ofRowLens.mp hm').choose
        simp only [List.length_ofFn] at hlt
        exact lt_irrefl n hlt
      have hexp_eq : expOf ρ = m := by
        ext i
        rw [hexpOf_apply, hρ_row i]
        have := hm_ge i
        have := i.isLt
        omega
      let r : K := MvPolynomial.coeff m g
      let g' : MvPolynomial (Fin n) K := g - C r * facSchurDet a n ρ
      have hg'_alt : IsAlt g' := by
        intro σ
        dsimp [g']
        rw [map_sub, map_mul, MvPolynomial.rename_C, hg σ, rename_facSchurDet,
          mul_smul_comm, smul_sub]
      have hdet_le_m : ∀ d ∈ (facSchurDet a n ρ).support,
          d = m ∨ List.Lex (· < ·) (lexOrd d) (lexOrd m) := by
        intro d hd
        rw [← hexp_eq]
        exact (hdet_lead ρ).2 d (MvPolynomial.mem_support_iff.mp hd)
      have hdet_bd : ∀ d ∈ (facSchurDet a n ρ).support, ∀ i : Fin n, d i ≤ D := by
        intro d hd i
        have hne_d := MvPolynomial.mem_support_iff.mp hd
        rw [facSchurDet, Matrix.det_apply, MvPolynomial.coeff_sum] at hne_d
        obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_d
        rw [MvPolynomial.coeff_smul] at hσ
        have hcoeff_ne := right_ne_zero_of_smul hσ
        simp only [Matrix.of_apply] at hcoeff_ne
        rw [hprod_coeff, Finset.prod_ne_zero_iff] at hcoeff_ne
        have hdi_le : d i ≤ ρ.rowLen (σ.symm i).val + n - 1 - (σ.symm i).val := by
          have := (hfacPow_deg i _ (Finsupp.single i (d i)) (hcoeff_ne i (mem_univ i))).2
          simpa using this
        have h1 : ρ.rowLen (σ.symm i).val + n - 1 - (σ.symm i).val = m (σ.symm i) := by
          rw [← hexp_eq, hexpOf_apply]
        exact hdi_le.trans (h1.le.trans (hbd m hm (σ.symm i)))
      have hg'_supp : ∀ d ∈ g'.support,
          List.Lex (· < ·) (lexOrd d) (lexOrd m) ∧ (∀ i : Fin n, d i ≤ D) := by
        intro d hd
        have hd_ne : MvPolynomial.coeff d g' ≠ 0 := MvPolynomial.mem_support_iff.mp hd
        have hd_neq_m : d ≠ m := by
          rintro rfl
          apply hd_ne
          simp only [g', MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, ← hexp_eq,
            (hdet_lead ρ).1, mul_one]
          simp [r, hexp_eq]
        have hor : d ∈ g.support ∨ d ∈ (facSchurDet a n ρ).support := by
          by_contra hneither
          push Not at hneither
          apply hd_ne
          simp only [g', MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul,
            MvPolynomial.notMem_support_iff.mp hneither.1,
            MvPolynomial.notMem_support_iff.mp hneither.2, mul_zero, sub_self]
        rcases hor with hdg | hdd
        · exact ⟨(hmax d hdg).resolve_left hd_neq_m, hbd d hdg⟩
        · exact ⟨(hdet_le_m d hdd).resolve_left hd_neq_m, hdet_bd d hdd⟩
      have hssub :
          box.filter (fun d => ∃ m' ∈ g'.support, d = m' ∨ List.Lex (· < ·) (lexOrd d) (lexOrd m')) ⊂
          box.filter (fun d => ∃ m' ∈ g.support, d = m' ∨ List.Lex (· < ·) (lexOrd d) (lexOrd m')) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro d hd
          obtain ⟨hdbox, m', hm', hdm'⟩ := Finset.mem_filter.mp hd
          refine Finset.mem_filter.mpr ⟨hdbox, m, hm, Or.inr ?_⟩
          have hm'_lt := (hg'_supp m' hm').1
          rcases hdm' with rfl | hlt
          · exact hm'_lt
          · exact hlex_lt_trans hlt hm'_lt
        · intro heq
          have hm_in : m ∈ box.filter (fun d => ∃ m' ∈ g.support,
              d = m' ∨ List.Lex (· < ·) (lexOrd d) (lexOrd m')) :=
            Finset.mem_filter.mpr ⟨hmem_box m (hbd m hm), m, hm, Or.inl rfl⟩
          rw [← heq] at hm_in
          obtain ⟨_, m', hm', hdm'⟩ := Finset.mem_filter.mp hm_in
          have hm'_lt := (hg'_supp m' hm').1
          rcases hdm' with rfl | hlt
          · exact hlex_irrefl _ hm'_lt
          · exact hlex_irrefl _ (hlex_lt_trans hlt hm'_lt)
      have hcard' : (box.filter (fun d => ∃ m' ∈ g'.support,
          d = m' ∨ List.Lex (· < ·) (lexOrd d) (lexOrd m'))).card ≤ k := by
        have := Finset.card_lt_card hssub
        omega
      obtain ⟨c', hc'_len, hc'_eq⟩ := ih g' hg'_alt (fun d hd => (hg'_supp d hd).2) hcard'
      refine ⟨c' + Finsupp.single ρ r, ?_, ?_⟩
      · intro τ hτ
        rcases Finset.mem_union.mp (Finsupp.support_add hτ) with h1 | h2
        · exact hc'_len τ h1
        · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]
          exact hρ_len
      · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul]),
          Finsupp.sum_single_index (by simp), ← hc'_eq]
        dsimp [g']
        ring
  let g : MvPolynomial (Fin n) K := vandermondePoly (K := K) n * f
  have hg_alt : IsAlt g := by
    intro σ
    dsimp [g]
    rw [map_mul, rename_vandermondePoly, hf σ, smul_mul_assoc]
  let D : ℕ := g.support.sup (fun d => Finset.univ.sup (fun i : Fin n => d i))
  have hbd : ∀ d ∈ g.support, ∀ i : Fin n, d i ≤ D := fun d hd i =>
    le_trans (Finset.le_sup (f := fun i : Fin n => d i) (mem_univ i))
      (Finset.le_sup (f := fun d => Finset.univ.sup (fun i : Fin n => d i)) hd)
  obtain ⟨c, hc_len, hc_eq⟩ := halt_expand D g hg_alt hbd
  refine ⟨c, hc_len, ?_⟩
  apply mul_left_cancel₀ (vandermondePoly_ne_zero (K := K) n)
  change g = _
  rw [hc_eq, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun ρ hρ => ?_
  rw [mul_left_comm, vandermonde_mul_facSchurTab n a ρ (hc_len ρ hρ)]

/-- For injective `a` the coefficients of an expansion in the polynomials `s_ρ(x‖a)` are unique. The
proof evaluates the difference of two expansions at `a_ρ` for a diagram `ρ` of smallest size with a
nonzero coefficient, and uses the Vanishing Theorem. -/
theorem facSchur_expansion_unique {K : Type*} [Field K] {a : ℤ → K}
    (ha : Function.Injective a) {n : ℕ} {c₁ c₂ : YoungDiagram →₀ K}
    (h1 : ∀ ρ ∈ c₁.support, ρ.length ≤ n) (h2 : ∀ ρ ∈ c₂.support, ρ.length ≤ n)
    (heq : c₁.sum (fun ρ r => C r * facSchurTab a n ρ) =
           c₂.sum (fun ρ r => C r * facSchurTab a n ρ)) :
    c₁ = c₂ := by
  let d := c₁ - c₂
  suffices hd0 : d = 0 from sub_eq_zero.mp hd0
  by_contra hne
  have hsupp : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  -- Pick `ρ ∈ d.support` of minimal `size`
  obtain ⟨ρ, hρ_mem, hρ_min⟩ := Finset.exists_min_image d.support YoungDiagram.size hsupp
  have hρ_len : ρ.length ≤ n := by
    have := Finsupp.support_sub hρ_mem
    rcases Finset.mem_union.mp this with h | h
    · exact h1 ρ h
    · exact h2 ρ h
  have hd_sum : d.sum (fun τ r => C r * facSchurTab a n τ) = 0 := by
    dsimp [d]
    rw [Finsupp.sum_sub_index (fun _ _ _ => by rw [map_sub, sub_mul]), heq, sub_self]
  have heval := congrArg (MvPolynomial.eval (nodeA a n ρ)) hd_sum
  rw [map_zero, Finsupp.sum, map_sum] at heval
  rw [Finset.sum_eq_single ρ] at heval
  · rw [map_mul, eval_C] at heval
    have hcoeff_ne : d ρ ≠ 0 := Finsupp.mem_support_iff.mp hρ_mem
    exact (mul_ne_zero hcoeff_ne (facSchurTab_eval_self_ne_zero ha hρ_len)) heval
  · intro τ hτ hτne
    rw [map_mul, eval_C]
    have hτ_len : τ.length ≤ n := by
      rcases Finset.mem_union.mp (Finsupp.support_sub hτ) with h | h
      · exact h1 τ h
      · exact h2 τ h
    have hnotle : ¬ τ ≤ ρ := by
      intro hle
      have hcard := Finset.card_le_card (show τ.cells ⊆ ρ.cells from hle)
      have hmin := hρ_min τ hτ
      have heq_cells : τ.cells = ρ.cells := Finset.eq_of_subset_of_card_le hle (by
        unfold YoungDiagram.size at hmin; omega)
      exact hτne (YoungDiagram.ext heq_cells)
    rw [facSchurTab_eval_zero_of_not_le ha hτ_len hnotle, mul_zero]
  · intro h; exact (h hρ_mem).elim

/-- The coefficients `c^λ_{μν}(a, b)` in `s_μ(x‖b) s_ν(x‖a) = ∑_λ c^λ_{μν}(a, b) s_λ(x‖a)` for `n`
variables, as a finitely supported function of `λ`. This is Molev's (2.3), p. 8. -/
def doubleLRCoeff {K : Type*} [Field K] [CharZero K] (n : ℕ) (μ ν : YoungDiagram)
    (hμ : μ.length ≤ n) (hν : ν.length ≤ n) (a b : ℤ → K) : YoungDiagram →₀ K :=
  (exists_facSchur_expansion a n (facSchurTab b n μ * facSchurTab a n ν)
    ((facSchurTab_isSymmetric b n μ hμ).mul (facSchurTab_isSymmetric a n ν hν))).choose

/-- The diagrams `λ` with `c^λ_{μν}(a, b) ≠ 0` have at most `n` rows. -/
theorem doubleLRCoeff_support_length {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (μ ν : YoungDiagram) (hμ : μ.length ≤ n) (hν : ν.length ≤ n) (a b : ℤ → K)
    {ρ : YoungDiagram} (hρ : ρ ∈ (doubleLRCoeff n μ ν hμ hν a b).support) :
    ρ.length ≤ n :=
  (exists_facSchur_expansion a n (facSchurTab b n μ * facSchurTab a n ν)
    ((facSchurTab_isSymmetric b n μ hμ).mul (facSchurTab_isSymmetric a n ν hν))).choose_spec.1 ρ hρ

/-- The expansion defining the coefficients `c^λ_{μν}(a, b)`. -/
theorem doubleLRCoeff_spec {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (μ ν : YoungDiagram) (hμ : μ.length ≤ n) (hν : ν.length ≤ n) (a b : ℤ → K) :
    facSchurTab b n μ * facSchurTab a n ν =
      (doubleLRCoeff n μ ν hμ hν a b).sum (fun ρ r => C r * facSchurTab a n ρ) :=
  (exists_facSchur_expansion a n (facSchurTab b n μ * facSchurTab a n ν)
    ((facSchurTab_isSymmetric b n μ hμ).mul (facSchurTab_isSymmetric a n ν hν))).choose_spec.2

/-- For injective `a`, `c^λ_{μν}(a, b) = 0` unless `ν` is contained in `λ`. -/
theorem doubleLRCoeff_eq_zero_of_not_le {K : Type*} [Field K] [CharZero K] {a : ℤ → K}
    (ha : Function.Injective a) {n : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.length ≤ n) (hν : ν.length ≤ n) (b : ℤ → K) :
    ∀ {lam : YoungDiagram}, ¬ ν ≤ lam → doubleLRCoeff n μ ν hμ hν a b lam = 0 := by
  -- Strong induction on `lam.size`
  intro lam
  induction hsz : lam.size using Nat.strong_induction_on generalizing lam with
  | h k ih =>
    intro hnot
    by_cases hlen : lam.length ≤ n
    · have heval := congrArg (MvPolynomial.eval (nodeA a n lam))
        (doubleLRCoeff_spec n μ ν hμ hν a b)
      rw [map_mul, facSchurTab_eval_zero_of_not_le ha hν hnot, mul_zero,
        Finsupp.sum, map_sum] at heval
      rw [Finset.sum_eq_single lam] at heval
      · rw [map_mul, eval_C] at heval
        exact (mul_eq_zero.mp heval.symm).resolve_right (facSchurTab_eval_self_ne_zero ha hlen)
      · intro τ hτ hτne
        rw [map_mul, eval_C]
        by_cases hle : τ ≤ lam
        · have hlt : τ.size < k := by
            rw [← hsz]
            have hss : τ.cells ⊂ lam.cells :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hle, fun h => hτne (YoungDiagram.ext h)⟩
            exact Finset.card_lt_card hss
          have hnot' : ¬ ν ≤ τ := fun h => hnot (le_trans h hle)
          rw [ih τ.size hlt rfl hnot', zero_mul]
        · rw [facSchurTab_eval_zero_of_not_le ha (doubleLRCoeff_support_length n μ ν hμ hν a b hτ) hle,
            mul_zero]
      · intro hnotmem
        rw [Finsupp.notMem_support_iff.mp hnotmem, map_zero, zero_mul, map_zero]
    · by_contra hne
      exact hlen (doubleLRCoeff_support_length n μ ν hμ hν a b (Finsupp.mem_support_iff.mpr hne))

/-- **Initial values.** For injective `a`, `c^ν_{μν}(a, b) = s_μ(a_ν‖b)`. This is Molev–Sagan (10),
p. 7, and an unnumbered formula in Molev, p. 9. -/
theorem doubleLRCoeff_self {K : Type*} [Field K] [CharZero K] {a : ℤ → K}
    (ha : Function.Injective a) {n : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.length ≤ n) (hν : ν.length ≤ n) (b : ℤ → K) :
    doubleLRCoeff n μ ν hμ hν a b ν =
      MvPolynomial.eval (nodeA a n ν) (facSchurTab b n μ) := by
  have heval := congrArg (MvPolynomial.eval (nodeA a n ν))
    (doubleLRCoeff_spec n μ ν hμ hν a b)
  rw [map_mul, Finsupp.sum, map_sum] at heval
  rw [Finset.sum_eq_single ν] at heval
  · rw [map_mul, eval_C] at heval
    exact mul_right_cancel₀ (facSchurTab_eval_self_ne_zero ha hν) heval.symm
  · intro τ hτ hτne
    rw [map_mul, eval_C]
    by_cases hle : τ ≤ ν
    · have hnot : ¬ ν ≤ τ := fun h => hτne (le_antisymm hle h)
      rw [doubleLRCoeff_eq_zero_of_not_le ha hμ hν b hnot, zero_mul]
    · rw [facSchurTab_eval_zero_of_not_le ha (doubleLRCoeff_support_length n μ ν hμ hν a b hτ) hle,
        mul_zero]
  · intro hnotmem
    rw [Finsupp.notMem_support_iff.mp hnotmem, map_zero, zero_mul, map_zero]

/-- The set of diagrams obtained from `lam` by removing a box. -/
def subBoxSet (lam : YoungDiagram) : Finset YoungDiagram :=
  (Finset.powerset lam.cells).image (fun (s : Finset (ℕ × ℕ)) =>
    if h : IsLowerSet (s : Set (ℕ × ℕ)) then ⟨s, h⟩ else ⊥)
    |>.filter (fun ρ => ρ ≤ lam ∧ ρ.size + 1 = lam.size)

/-- The elements of `subBoxSet lam` are the diagrams contained in `lam` with one box less. -/
theorem mem_subBoxSet {ρ lam : YoungDiagram} :
    ρ ∈ subBoxSet lam ↔ ρ ≤ lam ∧ ρ.size + 1 = lam.size := by
  simp only [subBoxSet, Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hle, hsz⟩
    refine ⟨⟨ρ.cells, hle, ?_⟩, hle, hsz⟩
    simp [ρ.isLowerSet]

/-- For `μ` with at most `n` rows, the elements of `addBoxSet n μ` are the diagrams with at most `n`
rows that contain `μ` and have one box more. -/
theorem mem_addBoxSet_iff {n : ℕ} {μ μ' : YoungDiagram} (hμ : μ.length ≤ n) :
    μ' ∈ addBoxSet n μ ↔ μ ≤ μ' ∧ μ.size + 1 = μ'.size ∧ μ'.length ≤ n := by
  constructor
  · intro h
    unfold addBoxSet at h
    obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp h
    have hleg := (Finset.mem_filter.mp hk).2
    refine ⟨?_, ?_, addRowBox_length_le hμ k hleg⟩
    · intro c hc
      exact Finset.mem_insert_of_mem hc
    · unfold YoungDiagram.size
      have hnot : (k.val, μ.rowLen k.val) ∉ μ.cells := by
        rw [YoungDiagram.mem_cells, mem_iff_lt_rowLen]; exact lt_irrefl _
      change μ.cells.card + 1 = (insert (k.val, μ.rowLen k.val) μ.cells).card
      rw [Finset.card_insert_of_notMem hnot]
  · rintro ⟨hle, hsz, hlen⟩
    have hdiff_card : (μ'.cells \ μ.cells).card = 1 := by
      have := Finset.card_sdiff_of_subset (show μ.cells ⊆ μ'.cells from hle)
      unfold YoungDiagram.size at hsz
      omega
    obtain ⟨⟨k, c⟩, hdiff⟩ := Finset.card_eq_one.mp hdiff_card
    have hmem' : (k, c) ∈ μ'.cells \ μ.cells := by rw [hdiff]; exact mem_singleton_self _
    have hk_in : (k, c) ∈ μ' := (Finset.mem_sdiff.mp hmem').1
    have hk_not : (k, c) ∉ μ := (Finset.mem_sdiff.mp hmem').2
    have hk_lt : k < n := by
      have h1 : k < μ'.colLen 0 := mem_iff_lt_colLen.mp (μ'.up_left_mem le_rfl (Nat.zero_le c) hk_in)
      have : μ'.length = μ'.colLen 0 := rfl
      omega
    have hc_eq : c = μ.rowLen k := by
      have hge : μ.rowLen k ≤ c := not_lt.mp (fun h => hk_not (mem_iff_lt_rowLen.mpr h))
      by_contra hne
      have hlt : μ.rowLen k < c := lt_of_le_of_ne hge (Ne.symm hne)
      have hprev : (k, μ.rowLen k) ∈ μ'.cells \ μ.cells :=
        Finset.mem_sdiff.mpr ⟨μ'.up_left_mem le_rfl hlt.le hk_in,
          fun h => lt_irrefl _ (mem_iff_lt_rowLen.mp h)⟩
      rw [hdiff, mem_singleton] at hprev
      exact hne (Prod.mk.inj hprev).2.symm
    subst hc_eq
    have hleg : k = 0 ∨ μ.rowLen k < μ.rowLen (k - 1) := by
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · right
        have habove : (k - 1, μ.rowLen k) ∈ μ' :=
          μ'.up_left_mem (by omega) le_rfl hk_in
        have habove_in : (k - 1, μ.rowLen k) ∈ μ := by
          by_contra hnot
          have hm : (k - 1, μ.rowLen k) ∈ μ'.cells \ μ.cells :=
            Finset.mem_sdiff.mpr ⟨habove, hnot⟩
          rw [hdiff, mem_singleton] at hm
          have := (Prod.mk.inj hm).1
          omega
        exact mem_iff_lt_rowLen.mp habove_in
    unfold addBoxSet
    let validK : Finset (Fin n) :=
      Finset.univ.filter (fun k : Fin n => k.val = 0 ∨ μ.rowLen k.val < μ.rowLen (k.val - 1))
    let kSub : {x // x ∈ validK} := ⟨⟨k, hk_lt⟩, Finset.mem_filter.mpr ⟨mem_univ _, hleg⟩⟩
    refine (Finset.mem_image (s := validK.attach)).mpr ⟨kSub, Finset.mem_attach validK kSub, ?_⟩
    apply YoungDiagram.ext
    change insert (k, μ.rowLen k) μ.cells = μ'.cells
    ext x
    simp only [Finset.mem_insert]
    constructor
    · rintro (rfl | hx); exact hk_in; exact hle hx
    · intro hx
      by_cases hxm : x ∈ μ.cells
      · exact Or.inr hxm
      · left
        have : x ∈ μ'.cells \ μ.cells := Finset.mem_sdiff.mpr ⟨hx, hxm⟩
        rw [hdiff, mem_singleton] at this
        exact this

/-- **Recurrence** (Molev (2.5), p. 9, and Molev–Sagan (14), p. 8). For injective `a`,
`(|a_λ| - |a_ν|) c^λ_{μν}(a, b) = ∑_{ν⁺} c^λ_{μν⁺}(a, b) - ∑_{λ⁻} c^{λ⁻}_{μν}(a, b)`, where `ν⁺`
runs over the diagrams with at most `n` rows obtained from `ν` by adding a box, and `λ⁻` over those
obtained from `λ` by removing a box. -/
theorem doubleLRCoeff_rec {K : Type*} [Field K] [CharZero K] {a : ℤ → K}
    (ha : Function.Injective a) {n : ℕ} {μ ν lam : YoungDiagram}
    (hμ : μ.length ≤ n) (hν : ν.length ≤ n) (hlam : lam.length ≤ n) (b : ℤ → K) :
    (nodeSum a n lam - nodeSum a n ν) * doubleLRCoeff n μ ν hμ hν a b lam =
      (∑ ν' ∈ (addBoxSet n ν).attach,
        doubleLRCoeff n μ ν'.1 hμ ((mem_addBoxSet_iff hν).mp ν'.2).2.2 a b lam) -
      ∑ lam' ∈ subBoxSet lam, doubleLRCoeff n μ ν hμ hν a b lam' := by
  let sX : MvPolynomial (Fin n) K := ∑ i : Fin n, X i
  have hL : sX * (facSchurTab b n μ * facSchurTab a n ν) =
      C (nodeSum a n ν) * (facSchurTab b n μ * facSchurTab a n ν) +
      ∑ ν' ∈ addBoxSet n ν, facSchurTab b n μ * facSchurTab a n ν' := by
    have hp := facSchurTab_pieri a hν
    have hp' : sX * facSchurTab a n ν =
        C (nodeSum a n ν) * facSchurTab a n ν + ∑ ν' ∈ addBoxSet n ν, facSchurTab a n ν' := by
      dsimp [sX]; linear_combination hp
    rw [mul_left_comm, hp', mul_add, Finset.mul_sum, mul_left_comm]
  have hR : sX * (doubleLRCoeff n μ ν hμ hν a b).sum (fun ρ r => C r * facSchurTab a n ρ) =
      (doubleLRCoeff n μ ν hμ hν a b).sum (fun ρ r =>
        C (r * nodeSum a n ρ) * facSchurTab a n ρ +
        ∑ ρ' ∈ addBoxSet n ρ, C r * facSchurTab a n ρ') := by
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun ρ hρ => ?_
    have hρ_len := doubleLRCoeff_support_length n μ ν hμ hν a b hρ
    have hp := facSchurTab_pieri a hρ_len
    have hp' : sX * facSchurTab a n ρ =
        C (nodeSum a n ρ) * facSchurTab a n ρ + ∑ ρ' ∈ addBoxSet n ρ, facSchurTab a n ρ' := by
      dsimp [sX]; linear_combination hp
    rw [mul_left_comm, hp', mul_add, Finset.mul_sum, ← mul_assoc, ← map_mul]
  let c := doubleLRCoeff n μ ν hμ hν a b
  let cL : YoungDiagram →₀ K :=
    c.mapRange (fun r => nodeSum a n ν * r) (mul_zero _) +
    ∑ ν' ∈ (addBoxSet n ν).attach,
      doubleLRCoeff n μ ν'.1 hμ ((mem_addBoxSet_iff hν).mp ν'.2).2.2 a b
  let cR : YoungDiagram →₀ K :=
    c.sum (fun ρ r =>
      Finsupp.single ρ (r * nodeSum a n ρ) +
      ∑ ρ' ∈ addBoxSet n ρ, Finsupp.single ρ' r)
  have hcL_len : ∀ τ ∈ cL.support, τ.length ≤ n := by
    intro τ hτ
    rcases Finset.mem_union.mp (Finsupp.support_add hτ) with h1 | h2
    · exact doubleLRCoeff_support_length n μ ν hμ hν a b (Finsupp.support_mapRange h1)
    · obtain ⟨ν', _, hτ'⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h2)
      exact doubleLRCoeff_support_length n μ ν'.1 hμ ((mem_addBoxSet_iff hν).mp ν'.2).2.2 a b hτ'
  have hcR_len : ∀ τ ∈ cR.support, τ.length ≤ n := by
    intro τ hτ
    obtain ⟨ρ, hρ, hτ'⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτ)
    have hρ_len := doubleLRCoeff_support_length n μ ν hμ hν a b hρ
    rcases Finset.mem_union.mp (Finsupp.support_add hτ') with h1 | h2
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]; exact hρ_len
    · obtain ⟨ρ', hρ', hτ''⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h2)
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hτ'')]
      exact ((mem_addBoxSet_iff hρ_len).mp hρ').2.2
  have hsum_lin {ι : Type} (s : Finset ι) (g : ι → YoungDiagram →₀ K) :
      (∑ i ∈ s, g i).sum (fun τ r => C r * facSchurTab a n τ) =
        ∑ i ∈ s, (g i).sum (fun τ r => C r * facSchurTab a n τ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hxs ih =>
      rw [Finset.sum_insert hxs,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul]),
        ih, Finset.sum_insert hxs]
  have hL_eq : sX * (facSchurTab b n μ * facSchurTab a n ν) =
      cL.sum (fun τ r => C r * facSchurTab a n τ) := by
    rw [hL]
    dsimp [cL]
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])]
    congr 1
    · rw [doubleLRCoeff_spec n μ ν hμ hν a b, Finsupp.mul_sum,
        Finsupp.sum_mapRange_index (fun _ => by simp)]
      refine Finsupp.sum_congr fun ρ _ => ?_
      rw [map_mul, mul_assoc]
    · rw [hsum_lin, ← Finset.sum_attach (addBoxSet n ν)]
      refine Finset.sum_congr rfl fun ν' _ =>
        doubleLRCoeff_spec n μ ν'.1 hμ ((mem_addBoxSet_iff hν).mp ν'.2).2.2 a b
  have hR_eq : sX * (facSchurTab b n μ * facSchurTab a n ν) =
      cR.sum (fun τ r => C r * facSchurTab a n τ) := by
    rw [doubleLRCoeff_spec n μ ν hμ hν a b, hR]
    dsimp [cR]
    change (c.sum fun ρ r => C (r * nodeSum a n ρ) * facSchurTab a n ρ +
        ∑ ρ' ∈ addBoxSet n ρ, C r * facSchurTab a n ρ') =
      (∑ ρ ∈ c.support, (Finsupp.single ρ (c ρ * nodeSum a n ρ) +
        ∑ ρ' ∈ addBoxSet n ρ, Finsupp.single ρ' (c ρ))).sum (fun τ r => C r * facSchurTab a n τ)
    rw [hsum_lin, Finsupp.sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul]),
      Finsupp.sum_single_index (by simp), hsum_lin]
    congr 1
    refine Finset.sum_congr rfl fun ρ' _ => ?_
    rw [Finsupp.sum_single_index (by simp)]
  have hc_eq : cL = cR := facSchur_expansion_unique ha hcL_len hcR_len (hL_eq.symm.trans hR_eq)
  have hlam_eq := congrArg (fun f : YoungDiagram →₀ K => f lam) hc_eq
  have hcL_val : cL lam = nodeSum a n ν * c lam +
      ∑ ν' ∈ (addBoxSet n ν).attach,
        doubleLRCoeff n μ ν'.1 hμ ((mem_addBoxSet_iff hν).mp ν'.2).2.2 a b lam := by
    simp [cL]
  have hcR_val : cR lam = c lam * nodeSum a n lam +
      ∑ lam' ∈ subBoxSet lam, c lam' := by
    dsimp [cR]
    rw [Finsupp.sum, Finsupp.finsetSum_apply]
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_ite_eq']
      split_ifs with hmem
      · rfl
      · simp [Finsupp.notMem_support_iff.mp hmem]
    · have hinner (ρ : YoungDiagram) (hρ : ρ ∈ c.support) :
          (∑ ρ' ∈ addBoxSet n ρ, if ρ' = lam then c ρ else 0) =
            if ρ ∈ subBoxSet lam then c ρ else 0 := by
        rw [Finset.sum_ite_eq']
        have hρ_len := doubleLRCoeff_support_length n μ ν hμ hν a b hρ
        have hiff : lam ∈ addBoxSet n ρ ↔ ρ ∈ subBoxSet lam := by
          rw [mem_addBoxSet_iff hρ_len, mem_subBoxSet]
          exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hlam⟩⟩
        simp [hiff]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
      exact Finset.sum_subset (fun x hx => (Finset.mem_filter.mp hx).2) (fun x hx hnot => by
        simp only [Finset.mem_filter, not_and] at hnot
        by_contra hne
        exact hnot (Finsupp.mem_support_iff.mpr hne) hx)
  rw [hcL_val, hcR_val] at hlam_eq
  linear_combination -hlam_eq

end ShiftedJack.Molev.Proof
