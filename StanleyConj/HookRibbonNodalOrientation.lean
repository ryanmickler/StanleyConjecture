import StanleyConj.HookRibbonNodalCircular

/-!
# Independent dilation and orientation

The geometric character comparison retains the scalar degree. In
Macdonald variables a plane weight `(x,y)` gives `q^x t^(-y)`. With
an independent scalar `z` the resulting three exponents need not be
oriented. Multiplying both `q` and `t` by `z` gives an injective
change of characters that orients all normal factors. Matching the
pivot weights to the circular chamber is a separate question.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open Geo UnionCorr UnionCorr.Window UnionCorr.StairTC UnionCorr.TanChar Characters Circular

variable {ν lam : YoungDiagram} {r l a b : ℕ}

/-- Substitute `q z^k, t z^k, z` for the Macdonald plane variables
and the cone dilation. In particular `k = 0` uses the original axes. -/
def dilation (k : ℤ) : (TBasis →₀ ℤ) →+ (Fin 3 → ℤ) where
  toFun w := ![w .e1, -w .e2, w .deg + k * (w .e1 - w .e2)]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring

/-- Dilation remains independent of the plane even after the
monomial substitution. -/
theorem dilation_injective (k : ℤ) : Function.Injective (dilation k) := by
  intro w v h
  have h0 : w .e1 = v .e1 := congrFun h 0
  have h1 : -w .e2 = -v .e2 := congrFun h 1
  have h2 : w .deg + k * (w .e1 - w .e2) =
      v .deg + k * (v .e1 - v .e2) := congrFun h 2
  rw [h0, neg_injective h1] at h2
  ext i
  cases i <;> first | exact h0 | exact neg_injective h1 | exact add_right_cancel h2

/-- A positive leg gives the normal with exponents `(0,-1,1)` on
the original three axes, so the orientation criterion fails there. -/
theorem not_oriented_dilation (r : ℕ) (hl : 0 < l) (ν lam : YoungDiagram) :
    ¬ ∀ γ ∈ (hookNormalWts r l ν lam).map addDeg, Oriented (dilation 0 γ) := by
  intro h
  have hm : wt2 0 1 ∈ hookNormalWts r l ν lam := by
    simp only [hookNormalWts, Multiset.mem_add, Multiset.mem_map, Multiset.mem_range]
    exact Or.inl (Or.inr ⟨0, hl, by simp⟩)
  rcases h _ (Multiset.mem_map.mpr ⟨_, hm, rfl⟩) with hpos | hneg
  · simpa [dilation, addDeg, wt2] using hpos 1
  · simpa [dilation, addDeg, wt2] using hneg 2

/-- Each unrefined normal has zero cone degree, including the
normal pairs of skew boxes. -/
theorem hookNormal_deg {w : TBasis →₀ ℤ} (hw : w ∈ hookNormalWts r l ν lam) :
    w .deg = 0 := by
  simp only [hookNormalWts, ribbonNormalWts, Multiset.mem_add, Multiset.mem_map] at hw
  rcases hw with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) |
    ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩)) <;>
    simp [mixL, mixU, cellWt, wt2]

/-- In the independent directions `q z, t z, z`, every normal is
oriented. The last exponent is `1 + x - y`, which has the required
weak sign since `x - y` is a nonzero integer of the plane sign. -/
theorem oriented_dilation (r l : ℕ) (hle : ν ≤ lam) (hsq : NoSquare ν lam) :
    ∀ γ ∈ (hookNormalWts r l ν lam).map addDeg, Oriented (dilation 1 γ) := by
  intro γ hγ
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hγ
  have hd := hookNormal_deg hw
  rcases normalSign_hook hle hsq hw with h | h
  · left
    intro i
    fin_cases i <;> simp [dilation, addDeg, hd] <;> omega
  · right
    intro i
    fin_cases i <;> simp [dilation, addDeg, hd] <;> omega

variable {σ : Type} [Fintype σ]

/-- Equality of Laurent monomials in independent indeterminates
determines every integral exponent. Translate both vectors into the
nonnegative orthant to use `character_injective`. -/
theorem laurent_injective : Function.Injective (laurent (σ := σ)) := by
  intro x y h
  let d : σ → ℤ := fun i => max (-x i) (-y i)
  let X : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (x i + d i).toNat
  let Y : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (y i + d i).toNat
  have hx : (fun i => (X i : ℤ)) = x + d := by
    funext i
    change ((x i + d i).toNat : ℤ) = x i + d i
    dsimp only [d]
    omega
  have hy : (fun i => (Y i : ℤ)) = y + d := by
    funext i
    change ((y i + d i).toNat : ℤ) = y i + d i
    dsimp only [d]
    omega
  have he : character X = character Y := by
    rw [← laurent_nat, ← laurent_nat, hx, hy, laurent_add, laurent_add, h]
  have hXY := character_injective he
  rw [hXY, hy] at hx
  exact (add_right_cancel hx).symm

/-- A multiplicative realization of the matrix and pivot weights
forces equal residual ranks or trivial cone dilation. Indeed the
sum of the diagonal weights is the first pivot plus `b` loop
weights, each loop being an opposite pair of entries. -/
theorem pivot_constraint (R : BlockData r l a b ν lam)
    (u : (TBasis →₀ ℤ) →+ (σ → ℤ)) (M : Wt (a+b+1) →+ Additive (Rat σ))
    (hm : ∀ i, M (wY a b i) = Additive.ofMul (laurent (u (addDeg (R.residual i))))) :
    a = b ∨ u (Finsupp.single TBasis.deg 1) = 0 := by
  let F : (TBasis →₀ ℤ) →+ Additive (Rat σ) :=
    { toFun := fun x => Additive.ofMul (laurent (u x))
      map_zero' := by change laurent (u 0) = 1; simp [laurent]
      map_add' := by
        intro x y
        change laurent (u (x+y)) = laurent (u x) * laurent (u y)
        rw [map_add, laurent_add] }
  let i : Fin (a+b+1) := 0
  have hdet : ∑ j, wY a b (.A j j) =
      wY a b .U + b • (wY a b (.A i i) + wY a b (.B i i)) := by
    simp [wY]
  have hdet' := congrArg M hdet
  change ∀ j, M (wY a b j) = F (addDeg (R.residual j)) at hm
  simp only [map_sum, map_add, map_nsmul, hm] at hdet'
  rw [← map_sum F, ← map_add F, ← map_nsmul F, ← map_add F] at hdet'
  have he : u (∑ j, addDeg (R.residual (.A j j))) = u (addDeg (R.residual .U) +
      b • (addDeg (R.residual (.A i i)) + addDeg (R.residual (.B i i)))) :=
    laurent_injective (congrArg Additive.toMul hdet')
  simp only [addDeg, BlockData.residual, Finset.sum_add_distrib, ← map_sum R.torus,
    hdet, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at he
  simp only [map_add, map_nsmul] at he
  by_cases hab : a = b
  · exact Or.inl hab
  right
  funext j
  have eq := congrFun he j
  simp only [Pi.add_apply, Pi.smul_apply] at eq
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at eq
  have hz : ((a : ℤ) - b) * u (Finsupp.single TBasis.deg 1) j = 0 := by
    linear_combination eq
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hab))

/-- The matrix-character test in `torusCoefficient_positive` cannot
hold with unequal ranks if the cone degree is independent. This is
an obstruction to that test alone. -/
theorem chamber_constraint (R : BlockData r l a b ν lam)
    (u : (TBasis →₀ ℤ) →+ (σ → ℤ)) (c : Chamber σ (a+b+1))
    (hc : ∀ i, laurent (u (addDeg (R.residual i))) =
      matrixCharacter (c.values .q / c.values .t) (nodeXU c.values) (nodeYU c.values) (wY a b i)) :
    a = b ∨ u (Finsupp.single TBasis.deg 1) = 0 := by
  have h := c.admissible.distinct
  let M : Wt (a+b+1) →+ Additive (Rat σ) :=
    { toFun := fun w => Additive.ofMul (matrixCharacter (c.values .q / c.values .t)
        (nodeXU c.values) (nodeYU c.values) w)
      map_zero' := by
        change matrixCharacter (c.values .q / c.values .t) (nodeXU c.values)
          (nodeYU c.values) 0 = 1
        exact Finsupp.prod_zero_index
      map_add' := fun x y => congrArg Additive.ofMul
        (matrixCharacter_add h.beta h.X_ne h.Y_ne x y) }
  exact pivot_constraint R u M fun i => congrArg Additive.ofMul (hc i).symm

end SymFun.HookRibbon.Nodal
