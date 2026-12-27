import StanleyConj.MixedDifference
import StanleyConj.HookRibbonBdd

/-!
# Mixed difference expansions in the hook orientation, and hook inputs

Macdonald hooks are written `1 - q^u t^v` in this library, while a mixed difference expansion
(`SymFun.HasMixedDifferenceExpansion`) uses the differences `q - 1` and `t - 1`. We say that `x`
has a **hook expansion of order `d`** if `(-1)^d x` has a mixed difference expansion of order `d`
with coefficients in `ℕ`. A binomial `1 - q^u t^v` has one of order one, a monomial has one of
order zero, products add the orders, and sums keep them. In even order the sign is one, so a hook
expansion of order `2N` is a mixed difference expansion of order `2N`.

This is stronger than nonnegativity in the sense of Ben Dali and D'Adderio: if `x` has a hook
expansion of order `d`, then `x/(1-t)^d` lies in `ℕ[α,γ]` (`HasHookExpansion.bddNonneg_div`).

For a hook input `(r+1, 1^l)` we state the two parts of the expansion of the Macdonald
coefficient and prove that they suffice (`hook_mixedDifference_of_factorization_of_active`).

* `RibbonFactorizationExpansion`: the Macdonald coefficient is zero, or it is a product with a
  hook expansion of order `2N - p² - 1` times the active factor `activeFactor p a`.
* `ActiveExpansion p a`: the active factor has a hook expansion of order `p² + 1` at all
  physical nodes. Lean proves it for `a = 0` here, and for `a ≤ 1` or `p - 2 ≤ a` in `Hook21Mixed`.

`HookRibbonSum` proves the first part. The expansion of the Macdonald coefficient for every hook
input, `HookMixedDifference`, is proved in `HookRibbonPhysical` by a geometric argument that does
not use the second part.

**Source.** The form of the expansion is due to GPT Astra 6.3, building on the work of this
collaboration. A written proof for hook inputs, by GPT Astra 6.3, is Theorem 8 of
`mixed_hook_tours.md` (15 December 2026, commit `6a9e64d`, unpublished). It proves
`ActiveExpansion` in all ranks from a shelling of a simplicial complex. Lean proves the shelling
(`Circular.circularShelling_holds`), but not `ActiveExpansion` when both ranks are at least two.
-/

open MvPolynomial

noncomputable section

namespace SymFun

namespace HasMixedDifferenceExpansion

variable {R : Type*} [CommSemiring R] [Algebra R QQt]

/-- The sum of two expansions of order `d` is an expansion of order `d`. -/
theorem add {d : ℕ} {x y : QQt} (hx : HasMixedDifferenceExpansion R d x)
    (hy : HasMixedDifferenceExpansion R d y) : HasMixedDifferenceExpansion R d (x + y) := by
  obtain ⟨H, rfl⟩ := hx
  obtain ⟨K, rfl⟩ := hy
  exact ⟨fun p => H p + K p, by simp only [map_add, mul_add, Finset.sum_add_distrib]⟩

/-- A finite sum of expansions of order `d` is an expansion of order `d`. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → QQt} {d : ℕ}
    (h : ∀ i ∈ s, HasMixedDifferenceExpansion R d (f i)) :
    HasMixedDifferenceExpansion R d (∑ i ∈ s, f i) :=
  Finset.sum_induction f (HasMixedDifferenceExpansion R d) (fun _ _ => add) (zero R d) h

/-- A monomial `q^u t^v` has the expansion of order zero with `H_0 = q^u t^v`. -/
theorem monomial (u v : ℕ) : HasMixedDifferenceExpansion R 0 (macQ ^ u * macT ^ v) :=
  ⟨fun _ => X 0 ^ u * X 1 ^ v, by simp⟩

end HasMixedDifferenceExpansion

/-- The element `x` has a **hook expansion of order `d`** if `(-1)^d x` has a mixed difference
expansion of order `d` with coefficients in `ℕ`. The sign accounts for the orientation
`1 - q^u t^v` of the Macdonald hooks. -/
def HasHookExpansion (d : ℕ) (x : QQt) : Prop :=
  HasMixedDifferenceExpansion ℕ d ((-1) ^ d * x)

namespace HasHookExpansion

variable {d e : ℕ} {x y : QQt}

/-- Zero has a hook expansion of every order. -/
theorem zero (d : ℕ) : HasHookExpansion d 0 := by
  simpa only [HasHookExpansion, mul_zero] using HasMixedDifferenceExpansion.zero ℕ d

/-- One has a hook expansion of order zero. -/
theorem one : HasHookExpansion 0 1 := by
  simpa only [HasHookExpansion, pow_zero, one_mul] using HasMixedDifferenceExpansion.one (R := ℕ)

/-- A finite sum of hook expansions of order `d` is a hook expansion of order `d`. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → QQt} (h : ∀ i ∈ s, HasHookExpansion d (f i)) :
    HasHookExpansion d (∑ i ∈ s, f i) := by
  rw [HasHookExpansion, Finset.mul_sum]
  exact HasMixedDifferenceExpansion.sum s h

/-- Orders add under multiplication. -/
theorem mul (hx : HasHookExpansion d x) (hy : HasHookExpansion e y) :
    HasHookExpansion (d + e) (x * y) := by
  have h := HasMixedDifferenceExpansion.mul hx hy
  rwa [mul_mul_mul_comm, ← pow_add] at h

/-- A monomial `q^u t^v` with `u, v ≥ 0` has a hook expansion of order zero. -/
theorem of_isMono (hx : HookRibbon.IsMono x) : HasHookExpansion 0 x := by
  obtain ⟨u, v, rfl⟩ := hx
  simpa only [HasHookExpansion, pow_zero, one_mul] using
    HasMixedDifferenceExpansion.monomial (R := ℕ) u v

/-- For a monomial `x = q^u t^v`, the binomial `1 - x` has a hook expansion of order one. -/
theorem one_sub_of_isMono (hx : HookRibbon.IsMono x) : HasHookExpansion 1 (1 - x) := by
  obtain ⟨u, v, rfl⟩ := hx
  rw [HasHookExpansion, pow_one, neg_one_mul, neg_sub]
  exact HasMixedDifferenceExpansion.macQ_pow_mul_macT_pow_sub_one u v

/-- A product of factors with hook expansions of order one has a hook expansion whose order is
the number of factors. -/
theorem prod {ι : Type*} (s : Finset ι) {f : ι → QQt} (h : ∀ i ∈ s, HasHookExpansion 1 (f i)) :
    HasHookExpansion s.card (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- In even order `2N` a hook expansion is a mixed difference expansion. -/
theorem mixed {N : ℕ} (h : HasHookExpansion (2 * N) x) :
    HasMixedDifferenceExpansion ℕ (2 * N) x := by
  simpa only [HasHookExpansion, pow_mul, neg_one_sq, one_pow, one_mul] using h

/-- If `x` has a hook expansion of order `d`, then `x/(1-t)^d` lies in `ℕ[α,γ]` for
`α = (1-q)/(1-t)` and `γ = t - 1`. -/
theorem bddNonneg_div (h : HasHookExpansion d x) : BddNonneg (x / (1 - macT) ^ d) := by
  have hb := HasMixedDifferenceExpansion.bddNonneg_div h
  rwa [show (macT - 1) ^ d = (-1) ^ d * (1 - macT) ^ d by rw [← mul_pow]; ring,
    mul_div_mul_left _ _ (pow_ne_zero d (neg_ne_zero.mpr one_ne_zero))] at hb

end HasHookExpansion

namespace HookRibbon

/-- **The hook expansion of the active factor.** At all physical nodes, `activeFactor p a` has a
hook expansion of order `p² + 1`. The written proof by GPT Astra 6.3 gives it for every `a < p`
(`mixed_hook_tours.md`, §7, (2), at `6a9e64d`). Lean proves it when `a ≤ 1` or `p - 2 ≤ a`
(`activeExpansion_of_min_le_one`). -/
def ActiveExpansion (p a : ℕ) : Prop :=
  ∀ X Y : Fin p → QQt, PhysicalNodes p X Y →
    HasHookExpansion (p ^ 2 + 1) (activeFactor p a (macQ / macT) X Y)

/-- The hook expansion of the active factor implies the sign `ActiveWindow` used for
Ben Dali–D'Adderio's Conjecture 3. -/
theorem ActiveExpansion.window {p a : ℕ} (h : ActiveExpansion p a) : ActiveWindow p a :=
  fun X Y hXY => (h X Y hXY).bddNonneg_div

/-- **The case `a = 0`.** The active factor is a product of `p² + 1` binomials `1 - q^u t^v`. -/
theorem activeExpansion_zero (p : ℕ) : ActiveExpansion p 0 := by
  intro X Y hXY
  rw [activeFactor_zero]
  have hU : HasHookExpansion (p ^ 2) (unitFactor p X Y) := by
    have h := HasHookExpansion.prod (Finset.univ : Finset (Fin p × Fin p))
      (f := fun c => if c.1 ≤ c.2 then 1 - X c.1 / Y c.2 else 1 - Y c.2 / X c.1) (by
        rintro ⟨i, j⟩ -
        dsimp only
        split_ifs with hij
        · exact .one_sub_of_isMono (hXY.isMono_X_div_Y hij)
        · exact .one_sub_of_isMono (hXY.isMono_Y_div_X (lt_of_not_ge hij)))
    rwa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at h
  exact hU.mul (.one_sub_of_isMono hXY.isMono_nodeProd)

/-- **The ribbon factorization with the order of the outside factor.** For every monic Macdonald
family and every triple with first input the hook `(r+1, 1^l)`, either the Macdonald coefficient
is zero, or it is `x · activeFactor p a` at physical nodes, with `a < p` and `x` having a hook
expansion of order `e = 2|λ| - p² - 1`.

This follows from the factorization of `bdd_hook_ribbons.md`, §3, (2), and §4, at `52e4bc7`,
where `x` is a product of `e` binomials. It is proved in `HookRibbonSum`
(`ribbonFactorizationExpansion_holds`). -/
def RibbonFactorizationExpansion : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
    ∀ (r l : ℕ) (ν lam : YoungDiagram),
      macPair macQ macT P (hookShape r l) ν lam = 0 ∨
        ∃ (p a : ℕ) (X Y : Fin p → QQt) (x : QQt) (e : ℕ),
          a < p ∧ PhysicalNodes p X Y ∧ HasHookExpansion e x ∧
            e + (p ^ 2 + 1) = 2 * lam.size ∧
            macPair macQ macT P (hookShape r l) ν lam =
              x * activeFactor p a (macQ / macT) X Y

/-- **The mixed difference expansion for hook inputs.** For every monic Macdonald
family, every hook `μ = (r+1, 1^l)` and all `ν, λ`, the Macdonald coefficient of `(μ, ν; λ)` has
a mixed difference expansion of order `2|λ|` with coefficients in `ℕ`. It is proved as
`hook_mixedDifference_holds` in `HookRibbonPhysical`. -/
def HookMixedDifference : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
    ∀ (r l : ℕ) (ν lam : YoungDiagram),
      HasMixedDifferenceExpansion ℕ (2 * lam.size) (macPair macQ macT P (hookShape r l) ν lam)

/-- **The mixed difference expansion for hook inputs from its two parts.** The orders of the
outside factor and of the active factor add up to `2|λ|`. -/
theorem hook_mixedDifference_of_factorization_of_active (hA : RibbonFactorizationExpansion)
    (hW : ∀ p a : ℕ, a < p → ActiveExpansion p a) : HookMixedDifference := by
  intro P hP r l ν lam
  rcases hA P hP r l ν lam with h | ⟨p, a, X, Y, x, e, hap, hXY, hx, he, h⟩
  · rw [h]
    exact HasMixedDifferenceExpansion.zero ℕ _
  · have hm := hx.mul (hW p a hap X Y hXY)
    rw [he, ← h] at hm
    exact hm.mixed

/-- **The mixed difference expansion for hook inputs implies Ben Dali–D'Adderio's Conjecture 3
for hook inputs.** -/
theorem bdd_hook_inputs_of_mixedDifference (h : HookMixedDifference) :
    bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_hook_inputs := by
  intro P hP r l ν lam
  rw [bddPair_eq_macPair_div]
  by_cases hs : (hookShape r l).size + ν.size = lam.size
  · rw [hs, ← two_mul, pow_mul, ← neg_sq (1 - macT), neg_sub, ← pow_mul]
    exact (h P hP r l ν lam).bddNonneg_div
  · rw [macPair_eq_zero_of_size_ne hP hs, zero_div]
    exact BddNonneg.zero

end HookRibbon

end SymFun
