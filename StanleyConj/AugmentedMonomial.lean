import StanleyConj.MonomialBasis
import StanleyConj.WeightZero
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.Fintype.Fin

/-!
# Integer power-sum coefficients of augmented monomials

I. G. Macdonald, [*Symmetric Functions and Hall
Polynomials*](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf), 2nd ed. (1995), I §6,
Example 10, p. 110, expresses `u_μ m_μ` as a sum over ordered tuples of distinct indices. We
prove the inclusion in `ℤ[p₁,p₂,…]` directly. Multiplication by a power sum adds an index, and
subtraction removes the terms where it coincides with an earlier index.
-/

noncomputable section
open MvPolynomial
open scoped BigOperators

/-- The product `u_μ = ∏_{r ≥ 1} m_r(μ)!` over distinct positive row lengths. Macdonald I §6,
Example 10, p. 110, uses it to normalize the augmented monomial `u_μ m_μ`. -/
def YoungDiagram.rowMultiplicityFactorial (μ : YoungDiagram) : ℕ :=
  ∏ r ∈ μ.rowLens.toFinset, (μ.rowLens.count r).factorial

namespace SymFun

variable {F : Type*} [Field F]

/-- The sum of the monomials with ordered exponents `a` on pairwise distinct variables. -/
private def distinctSum {k : ℕ} (n : ℕ) (a : Fin k → ℕ+) : MvPolynomial (Fin n) F :=
  ∑ e : Fin k ↪ Fin n, ∏ i, X (e i) ^ (a i : ℕ)

/-- An injective tuple is its tail and a first entry outside the image of that tail. -/
private def splitTuple (k n : ℕ) :
    (Fin (k+1) ↪ Fin n) ≃ Σ e : Fin k ↪ Fin n, {j // j ∉ Set.range e} where
  toFun e := ⟨Fin.Embedding.tail e, e 0, by
    rintro ⟨i, hi⟩
    exact Fin.succ_ne_zero i (e.injective hi)⟩
  invFun p := Fin.Embedding.cons p.1 p.2.prop
  left_inv e := by ext i; cases i using Fin.cases <;> simp [Fin.Embedding.tail]; rfl
  right_inv := by rintro ⟨e, j, hj⟩; rfl

/-- Multiplying the sum for the tail by the power sum of the first exponent gives the full
distinct-index sum plus the collision terms. Each collision adds the first exponent to the
exponent at one tail position. -/
private theorem distinctSum_succ {k n : ℕ} (a : Fin (k+1) → ℕ+) :
    distinctSum (F := F) n a =
      psum (Fin n) F (a 0 : ℕ) * distinctSum n (Fin.tail a) -
      ∑ i : Fin k, distinctSum n (Function.update (Fin.tail a) i (a 0 + a i.succ)) := by
  classical
  let w (e : Fin k ↪ Fin n) := ∏ j, (X (e j) : MvPolynomial (Fin n) F) ^ (a j.succ : ℕ)
  have hmerge (e : Fin k ↪ Fin n) (i : Fin k) :
      (∏ j, (X (e j) : MvPolynomial (Fin n) F) ^
        ((Function.update (Fin.tail a) i (a 0 + a i.succ)) j : ℕ)) =
      X (e i) ^ (a 0 : ℕ) * w e := by
    rw [Finset.prod_eq_mul_prod_sdiff_singleton i _ (by simp)]
    unfold w
    rw [Finset.prod_eq_mul_prod_sdiff_singleton (f := fun j => (X (e j) : MvPolynomial (Fin n) F) ^
      (a j.succ : ℕ)) i (by simp)]
    simp only [Function.update_self, PNat.add_coe, pow_add, mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (by simpa using (Finset.mem_sdiff.mp hj).2)]
    rfl
  unfold distinctSum
  rw [← (splitTuple k n).symm.sum_comp, Fintype.sum_sigma]
  simp only [Fin.prod_univ_succ, splitTuple, Equiv.coe_fn_symm_mk, Fin.Embedding.coe_cons,
    Fin.cons_zero, Fin.cons_succ]
  simp_rw [hmerge]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k))), Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  change (∑ j : {j // j ∉ Set.range e}, X j.val ^ (a 0 : ℕ) * w e) = _
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  change _ = _ * w e - _ * w e
  rw [← sub_mul]
  congr 1
  apply eq_sub_iff_add_eq.mpr
  let v (j : Fin n) := (X j : MvPolynomial (Fin n) F) ^ (a 0 : ℕ)
  change (∑ j : {j // j ∉ Set.range e}, v j) + (∑ i, v (e i)) = ∑ j, v j
  rw [add_comm, ← Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ Set.range e) v]
  let : Fintype (Set.range e) := Subtype.fintype _
  exact congrArg (· + _) (Fintype.sum_equiv e.toEquivRange (fun i => v (e i)) (fun j => v j.val) (fun _ => rfl))

/-- The ordered distinct-index sum is the evaluation of an integral polynomial in power sums. -/
private theorem distinctSum_lift (n : ℕ) {k : ℕ} (a : Fin k → ℕ+) :
    ∃ f : SymFun ℤ, toPoly n (MvPolynomial.map (Int.castRingHom F) f) = distinctSum n a := by
  classical
  induction k with
  | zero => exact ⟨1, by simp [distinctSum]⟩
  | succ k ih =>
    obtain ⟨g, hg⟩ := ih (Fin.tail a)
    choose f hf using fun i : Fin k => ih (Function.update (Fin.tail a) i (a 0 + a i.succ))
    refine ⟨X (a 0) * g - ∑ i, f i, ?_⟩
    rw [distinctSum_succ]
    simp only [map_sub, map_mul, map_sum, map_X, hg, hf]
    simp [toPoly]

/-- The permutations preserving the positive row lengths of `μ` form a group of order `u_μ`.
Each block of equal parts can be permuted independently (Macdonald I §6, Example 10, p. 110).
-/
theorem card_rowLength_perms (μ : YoungDiagram) :
    Fintype.card {g : Equiv.Perm (Fin μ.rowLens.length) // μ.rowLens.get ∘ g = μ.rowLens.get} =
      μ.rowMultiplicityFactorial := by
  classical
  rw [DomMulAct.stabilizer_card', YoungDiagram.rowMultiplicityFactorial]
  have hs : Finset.univ.image μ.rowLens.get = μ.rowLens.toFinset := by
    ext r
    simp [List.mem_iff_get]
  rw [hs]
  refine Finset.prod_congr rfl fun r _ => congrArg Nat.factorial ?_
  rw [Fintype.card_subtype]
  exact Fin.card_filter_univ_eq_vector_get_eq_count r ⟨μ.rowLens, rfl⟩

/-- The positive row lengths regarded as exponents indexed by their positions. -/
private def parts (μ : YoungDiagram) (i : Fin μ.rowLens.length) : ℕ+ :=
  ⟨μ.rowLens.get i, μ.pos_of_mem_rowLens _ (μ.rowLens.get_mem i)⟩

/-- The exponent vector of the monomial with ordered exponents `a` on the variables `e i`. -/
private def placed {k n : ℕ} (a : Fin k → ℕ+) (e : Fin k ↪ Fin n) : Fin n →₀ ℕ :=
  Finsupp.embDomain e (Finsupp.equivFunOnFinite.symm fun i => (a i : ℕ))

/-- At an occupied variable the exponent is the corresponding part. -/
private theorem placed_self {k n : ℕ} (a : Fin k → ℕ+) (e : Fin k ↪ Fin n) (i : Fin k) :
    placed a e (e i) = a i := by simp [placed]

/-- An unoccupied variable has exponent zero. -/
private theorem placed_zero {k n : ℕ} (a : Fin k → ℕ+) (e : Fin k ↪ Fin n)
    {j : Fin n} (hj : j ∉ Set.range e) : placed a e j = 0 :=
  Finsupp.embDomain_of_notMem_range _ _ _ hj

/-- The coefficient of `x^d` in the distinct-index sum counts injections giving `d`. -/
private theorem coeff_distinctSum {k n : ℕ} (a : Fin k → ℕ+) (d : Fin n →₀ ℕ) :
    coeff d (distinctSum (F := F) n a) = (Fintype.card {e : Fin k ↪ Fin n // placed a e = d} : F) := by
  classical
  have hm (e : Fin k ↪ Fin n) : (∏ i, X (e i) ^ (a i : ℕ) : MvPolynomial (Fin n) F) =
      monomial (placed a e) 1 := by
    rw [monomial_eq, placed, Finsupp.prod_embDomain, Finsupp.prod_fintype _ _ (by simp)]
    simp
  simp only [distinctSum, coeff_sum, hm, coeff_monomial, Finset.sum_boole, Fintype.card_subtype]

/-- All placements of the same exponent vector differ uniquely by a permutation
of equal parts. This computes the coefficient of an augmented monomial. -/
private theorem card_placements {k n : ℕ} (a : Fin k → ℕ+) (b : Fin k ↪ Fin n) :
    Fintype.card {e : Fin k ↪ Fin n // placed a e = placed a b} =
    Fintype.card {g : Equiv.Perm (Fin k) // (fun i => (a i : ℕ)) ∘ g = fun i => (a i : ℕ)} := by
  classical
  symm
  let relabel (g : {g : Equiv.Perm (Fin k) // (fun i => (a i : ℕ)) ∘ g = fun i => (a i : ℕ)}) :
      {e : Fin k ↪ Fin n // placed a e = placed a b} :=
    ⟨g.val.toEmbedding.trans b, by
      ext j
      by_cases hj : j ∈ Set.range b
      · obtain ⟨i, rfl⟩ := hj
        have he : (g.val.toEmbedding.trans b) (g.val.symm i) = b i := by simp
        rw [← he, placed_self, he, placed_self]
        simpa using (congrFun g.prop (g.val.symm i)).symm
      · rw [placed_zero _ _ hj, placed_zero _ _ (fun ⟨i, hi⟩ => hj ⟨g.val i, hi⟩)]⟩
  apply Fintype.card_congr (Equiv.ofBijective relabel ?_)
  constructor
  · intro g h he
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact b.injective (congrArg (fun z => (z.val : Fin k ↪ Fin n) i) he)
  · rintro ⟨e, he⟩
    have hex (i : Fin k) : ∃ j, b j = e i := by
      by_contra hn
      have hz := placed_zero a b hn
      rw [← he, placed_self] at hz
      exact (a i).ne_zero hz
    choose g hg using hex
    have hi : Function.Injective g := fun i j hij => e.injective (by rw [← hg i, ← hg j, hij])
    let σ := Equiv.ofBijective g ⟨hi, Finite.surjective_of_injective hi⟩
    have hσ : (fun i => (a i : ℕ)) ∘ σ = fun i => (a i : ℕ) := by
      funext i
      change (a (g i) : ℕ) = a i
      rw [← placed_self a b (g i), hg, ← he, placed_self]
    exact ⟨⟨σ, hσ⟩, Subtype.ext (Function.Embedding.ext fun i => hg i)⟩

/-- In at least `ℓ(μ)` variables, the distinct-index sum is `u_μ m_μ`.
Its support is the permutation orbit of the padded row lengths and every
exponent in that orbit has exactly `u_μ` placements. -/
private theorem distinctSum_eq_augmented (μ : YoungDiagram) {n : ℕ} (hn : μ.length ≤ n) :
    distinctSum (F := F) n (parts μ) = (μ.rowMultiplicityFactorial : F) • msymmPoly n μ := by
  classical
  let b := Fin.castLEEmb (show μ.rowLens.length ≤ n by simpa [YoungDiagram.length] using hn)
  have hb : placed (parts μ) b = expVec μ n := by
    ext j
    by_cases hj : j.val < μ.rowLens.length
    · let i : Fin μ.rowLens.length := ⟨j.val, hj⟩
      have hi : b i = j := rfl
      rw [← hi, placed_self]
      simp [parts, expVec, List.get_eq_getElem, b, i]
    · have hout : j ∉ Set.range b := by
        rintro ⟨i, rfl⟩
        exact hj i.isLt
      rw [placed_zero _ _ hout]
      exact (YoungDiagram.rowLen_eq_zero_of_length_le (by
        simpa [YoungDiagram.length] using Nat.le_of_not_gt hj)).symm
  have hperm (σ : Equiv.Perm (Fin n)) :
      placed (parts μ) (b.trans σ.toEmbedding) = (expVec μ n).mapDomain σ := by
    rw [← hb, placed, Finsupp.embDomain_trans_apply, Finsupp.embDomain_eq_mapDomain]
    rfl
  ext d
  rw [coeff_distinctSum, coeff_smul, coeff_msymmPoly, smul_eq_mul]
  by_cases hd : d ∈ orbit n μ
  · obtain ⟨σ, rfl⟩ := mem_orbit.mp hd
    rw [if_pos hd, mul_one, ← hperm, card_placements, ← card_rowLength_perms]
    rfl
  · rw [if_neg hd, mul_zero]
    have : IsEmpty {e : Fin μ.rowLens.length ↪ Fin n // placed (parts μ) e = d} := by
      constructor
      rintro ⟨e, rfl⟩
      obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair b e b.injective e.injective
      exact hd (mem_orbit.mpr ⟨σ, (hperm σ).symm.trans
        (congrArg (placed (parts μ)) (Function.Embedding.ext hσ))⟩)
    simp

/-- For every partition `μ`, the augmented monomial `u_μ m_μ` has integer power-sum
coefficients.

I. G. Macdonald, [*Symmetric Functions and Hall
Polynomials*](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf), 2nd ed. (1995), I §6,
Example 10, p. 110, gives the stronger integral basis statement used in VI, Remark (10.33), p.
382. Here we lift the distinct-index sum in `|μ|` variables and use injectivity in degree
`|μ|` to identify the lift. -/
theorem macdonald1995_i_ex_6_10_augmented_monomial_integral (μ : YoungDiagram) :
    ∃ m : SymFun ℤ, MvPolynomial.map (Int.castRingHom (RatFunc ℚ)) m =
      (μ.rowMultiplicityFactorial : RatFunc ℚ) • monomialSF μ := by
  classical
  let w := fun k : ℕ+ => (k : ℕ)
  obtain ⟨f, hf⟩ := distinctSum_lift (F := RatFunc ℚ) μ.size (parts μ)
  refine ⟨weightedHomogeneousComponent w μ.size f, ?_⟩
  have hmap : MvPolynomial.map (Int.castRingHom (RatFunc ℚ)) (weightedHomogeneousComponent w μ.size f) =
      weightedHomogeneousComponent w μ.size (MvPolynomial.map (Int.castRingHom (RatFunc ℚ)) f) := by
    ext d
    simp only [coeff_map, coeff_weightedHomogeneousComponent]
    split_ifs <;> simp
  rw [hmap]
  have hh := isHomogeneous_smul (isHomogeneous_monomialSF (F := RatFunc ℚ) μ)
    (μ.rowMultiplicityFactorial : RatFunc ℚ)
  apply toPoly_injective_of_homogeneous (N := μ.size) le_rfl
    (weightedHomogeneousComponent_isWeightedHomogeneous μ.size _) hh
  rw [toPoly_weightedHomogeneousComponent, hf, distinctSum_eq_augmented μ μ.length_le_size,
    map_smul, map_smul, toPoly_monomialSF,
    homogeneousComponent_eq_self (isHomogeneous_msymmPoly (F := RatFunc ℚ) μ.length_le_size)]

end SymFun
