import StanleyConj.HookRibbonScaledLeading

/-!
# Stronger positivity with scaled dilation

The sum in (11) of `notes/hook_family/scaled_dilation.md` at `da87d9f`
has ordinary exponents in every variable after division by the common
unit. At the plane origin the whole polynomial is the LR multiplicity,
with every additional character still independent.
-/

noncomputable section
namespace SymFun.HookRibbon.Scaled

open Characters Circular Finset MvPolynomial

variable {σ : Type} [Fintype σ] {p : ℕ} (D : Axes σ p)

/-- Specialization at the origin in the two plane coordinates, keeping
all other variables in the polynomial ring. -/
def originMap : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial σ ℚ := by
  classical
  exact aeval fun i => if i = D.q ∨ i = D.s then 0 else X i

/-- A monomial involving either plane coordinate vanishes under `originMap`. -/
theorem originMap_vanish {e : σ →₀ ℕ} (h : e D.q ≠ 0 ∨ e D.s ≠ 0) :
    originMap D (monomial e 1) = 0 := by
  classical
  rw [originMap, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rcases h with h|h
  · exact prod_eq_zero (mem_univ D.q) (by simp [zero_pow h])
  · exact prod_eq_zero (mem_univ D.s) (by simp [zero_pow h])

/-- A normalized coefficient with `2N` differences, integral nonnegative
multipliers and exact value `c` when only the plane variables vanish.
`Mixed.polynomial` supplies the polynomial in the difference variables. -/
def Strong (N c : ℕ) (G : Rat σ) : Prop :=
  Mixed indet (2*N) G ∧ ∃ f : MvPolynomial σ ℚ,
    algebraMap _ (Rat σ) f = G ∧ originMap D f = c

/-- An even Euler product per interval proves the strong expansion. The
origin value counts its constant prefactors if every other prefactor
and every binomial monomial involves at least one plane coordinate. -/
theorem strong_of_sum {I E : Type} [Fintype I] (N c : ℕ) (G : Rat σ)
    (r : I → σ →₀ ℕ) (w : E → σ →₀ ℕ) (B : I → Finset E) (Z : Finset I)
    (hc : Z.card = c) (hb : ∀ k, (B k).card = 2*N)
    (hz : ∀ k ∈ Z, r k = 0)
    (hr : ∀ k ∉ Z, r k D.q ≠ 0 ∨ r k D.s ≠ 0)
    (hw : ∀ e, w e D.q ≠ 0 ∨ w e D.s ≠ 0)
    (he : G = ∑ k, character (r k) * ∏ e ∈ B k, (1 - character (w e))) :
    Strong D N c G := by
  classical
  rw [he]
  constructor
  · refine Mixed.sum _ fun k => ?_
    simpa only [zero_add] using
      (character_monomial (r k)).mixed.1.mul (mixed_even_product w (B k) (hb k))
  · refine ⟨∑ k, monomial (r k) 1 * ∏ e ∈ B k, (1 - monomial (w e) 1), ?_, ?_⟩
    · simp only [map_sum, map_prod, map_mul, map_one, map_sub, character]
    · simp only [map_sum, map_mul, map_prod, map_sub, map_one, originMap_vanish D (hw _),
        sub_zero, prod_const_one, mul_one]
      have hZ : (∑ k, if k ∈ Z then (1 : MvPolynomial σ ℚ) else 0) = Z.card := by simp
      rw [← hc, ← hZ]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ Z
      · simp [hk, hz k hk]
      · simp [hk, originMap_vanish D (hr k hk)]

namespace Partition

variable {a b : ℕ} (P : Partition a b) (T : Diagram a b)
  (D : Axes σ (a+b+1))

/-- Plane coordinates of an oriented weight agree before and after the
addition of independent directions. -/
theorem plane_component (e : SiteIndex T) (j : Fin 2) :
    oriented T D e (![D.q,D.s] j) = oriented T (plane _) e j := by
  have hd : D.dir (![D.q,D.s] j) = (plane (a+b+1)).dir j := by
    fin_cases j
    · exact D.hq
    · exact D.hs
  cases e with
  | inl i =>
    simp [oriented, normal, hd]
  | inr e =>
    simp only [oriented, Sum.elim_inr, Chamber.siteWeight, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, chamber_degree, hd]

/-- Every binomial contributes 1 at the plane origin with all other
variables left independent. -/
theorem site_plane (e : SiteIndex T) :
    oriented T D e D.q ≠ 0 ∨ oriented T D e D.s ≠ 0 := by
  by_contra! h
  apply oriented_ne T (plane _) e
  ext j
  rw [← plane_component T D, Finsupp.zero_apply]
  fin_cases j
  · exact h.1
  · exact h.2

/-- Ordinary exponent vector of the interval prefactor after removal of
the common Laurent monomial of a minimizing interval. -/
def excess (k i : Fin P.n) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j =>
    (P.power T i (D.dir j) - P.power T k (D.dir j)).toNat

/-- Each excess is the true difference of exponents, without truncation. -/
theorem excess_apply {k : Fin P.n} (hk : P.Least k) (i : Fin P.n) (j : σ) :
    (P.excess T D k i j : ℤ) = P.power T i (D.dir j) - P.power T k (D.dir j) :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (P.least_power T hk i _))

/-- **The equivariant interval formula (11).** The normalized coefficient
is an exact sum of monomials times products of `2N` oriented differences.
The factor `1-v` has the same total sign as `v-1` since the count is even. -/
theorem normalized_formula {k : Fin P.n} (hk : P.Least k) :
    T.sectionCoefficient D / laurent (P.minimum T k ∘ D.dir) =
      ∑ i, character (P.excess T D k i) *
        ∏ e ∈ P.omitted T i, (1 - character (oriented T D e)) := by
  have hn : laurent (P.minimum T k ∘ D.dir) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (indet_ne_zero j)
  rw [div_eq_iff hn, P.formula, (P.plane_bounds T).2.1.neg_one_pow, one_mul, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have he : P.power T i ∘ D.dir = P.minimum T k ∘ D.dir +
      fun j => (P.excess T D k i j : ℤ) := by
    ext j
    simp only [Function.comp_apply, Pi.add_apply, P.excess_apply T D hk,
      ← P.power_eq_minimum T hk]
    abel
  rw [he, laurent_add, laurent_nat, mul_assoc, mul_comm (laurent _)]

/-- **Stronger positivity and the exact origin value in the scaled
chamber.** This holds on every physical diagram, for every partition,
and before forgetting the independent span and gap characters. -/
theorem strong {k : Fin P.n} (hk : P.Least k) :
    Strong D T.lam.size ((a+b).choose b)
      (T.sectionCoefficient D / laurent (P.minimum T k ∘ D.dir)) := by
  refine strong_of_sum D _ _ _ (P.excess T D k) (oriented T D) (P.omitted T)
    (atOrigin (P.physicalPower T)) (P.plane_bounds T).2.2 (P.omitted_card T) ?_ ?_
    (site_plane T D) (P.normalized_formula T D hk)
  · intro i hi
    have eq := le_antisymm (P.least_power T (P.origin_least T hi) k)
      (P.least_power T hk i)
    ext j
    simp [excess, eq]
  · intro i hi
    by_contra! h
    apply hi
    rw [mem_origin, ← (P.mem_origin T k).mp (P.least_origin T hk)]
    have hq := P.excess_apply T D hk i D.q
    have hs := P.excess_apply T D hk i D.s
    rw [h.1, D.hq, Nat.cast_zero] at hq
    rw [h.2, D.hs, Nat.cast_zero] at hs
    funext j
    fin_cases j
    · exact sub_eq_zero.mp hq.symm
    · exact sub_eq_zero.mp hs.symm

end Partition
end SymFun.HookRibbon.Scaled
