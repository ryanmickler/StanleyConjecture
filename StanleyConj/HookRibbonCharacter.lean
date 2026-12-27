import StanleyConj.HookRibbonSection
import StanleyConj.HookRibbonWindow

/-!
# Character and sign of the circular complex

Codex, `bdd_hook_circular.md` §§1–5, Theorems 2 and 3, (4) and (9) at
`52e4bc7`, 13 December 2026. We state the physical specialization of (4)
and the normalized sign separately. A balanced hook expansion is one
sufficient input for the sign. It is stronger than the conclusion of the
split Cohen–Macaulay argument and is not assumed in the character
formula.
-/

noncomputable section

namespace SymFun.HookRibbon

open Geo Finset

local notation "β" => macQ / macT

variable {p a b : ℕ} {X Y : Fin p → QQt}

/-- Evaluate a weight at row characters `1/Yᵢ`, column characters `Xⱼ`
and loop character `q/t`. -/
def nodeCharacter (X Y : Fin p → QQt) (γ : Wt p) : QQt :=
  γ.prod fun v k => (match v with
    | .row i => (Y i)⁻¹
    | .col j => X j
    | .beta => β) ^ k

/-- The matrix entry `Aᵢⱼ` has character `Mᵢⱼ=Xⱼ/Yᵢ`. -/
theorem nodeCharacter_tt (X Y : Fin p → QQt) (i j : Fin p) :
    nodeCharacter X Y (tt i j) = X j / Y i := by
  unfold nodeCharacter tt row col
  rw [Finsupp.prod_add_index_of_disjoint]
  · simp [Finsupp.prod_single_index, div_eq_mul_inv, mul_comm]
  · simp

/-- Evaluate a multigraded K-polynomial at the component nodes. -/
def nodeEval (X Y : Fin p → QQt) (K : Wt p → ℤ) : QQt :=
  ∑ᶠ γ, (K γ : QQt) * nodeCharacter X Y γ

/-- The signed factor in (4) in the library orientation.
With `T = choose (p+1) 2`, the sign is `(-1)^(T-a) (-1)^(p²+1)`.
Here `c` is the product strictly above the diagonal and `d` the
diagonal product. -/
def zShift (a b : ℕ) (X Y : Fin p → QQt) : QQt :=
  let T := (p+1).choose 2
  let c := ∏ ij : Fin p × Fin p, if ij.1 < ij.2 then X ij.2 / Y ij.1 else 1
  let d := ∏ i, X i / Y i
  (-1 : QQt) ^ (T-a) * (-1) ^ (p^2+1) * β ^ (T - (b+1).choose 2) * c / d ^ (a+1)

/-- The shift in the K-polynomial formula is invertible at physical nodes. -/
theorem zShift_ne (a b : ℕ) (h : PhysicalNodes p X Y) : zShift a b X Y ≠ 0 := by
  have hn (i j) := div_ne_zero (h.X_ne_zero i) (h.Y_ne_zero j)
  unfold zShift
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr
    one_ne_zero)) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
      (pow_ne_zero _ (div_ne_zero macQ_ne_zero macT_ne_zero))) ?_)
        (pow_ne_zero _ (prod_ne_zero_iff.mpr fun i _ => hn i i))
  apply prod_ne_zero_iff.mpr
  intro ij _
  split
  · exact hn _ _
  · exact one_ne_zero

/-- The K-polynomial of the circular complex with its residual signed
monomial removed. -/
def zWindow (a b : ℕ) (X Y : Fin (a+b+1) → QQt) : QQt :=
  nodeEval X Y (kPoly wN (Zideal a b)) / zShift a b X Y

/-- The character formula for `Z_{a,b}`: the specialization of Codex's `bdd_hook_circular.md`,
Theorem 2, (4), at all physical nodes. The identity with independent formal variables is
stronger. This statement is not proved in Lean and is passed as a hypothesis. The results for
every hook input in `HookRibbonPhysical` do not use it. -/
def ZKPolyFormula (a b : ℕ) : Prop :=
  ∀ X Y : Fin (a+b+1) → QQt, PhysicalNodes (a+b+1) X Y →
    nodeEval X Y (kPoly wN (Zideal a b)) =
      zShift a b X Y * activeFactor (a+b+1) a β X Y

/-- Nonnegativity of the corrected K-polynomial of `Z_{a,b}` in the normalized physical form. The
shift and the orientation of the binomials are included before dividing by `(1-t)^(p²+1)`. This
statement is not proved in Lean and is passed as a hypothesis. For a written argument see Codex,
`bdd_circular_positroids.md`, Theorem 1 (unpublished). The results for every hook input in
`HookRibbonPhysical` do not use this statement. -/
def ZWindowNonneg (a b : ℕ) : Prop :=
  ∀ X Y : Fin (a+b+1) → QQt, PhysicalNodes (a+b+1) X Y →
    BddNonneg (zWindow a b X Y / (1 - macT) ^ ((a+b+1)^2+1))

/-- `ZKPolyFormula` identifies the corrected K-polynomial with the active factor. -/
theorem ZKPolyFormula.window_eq (hc : ZKPolyFormula a b)
    {X Y : Fin (a+b+1) → QQt} (h : PhysicalNodes (a+b+1) X Y) :
    zWindow a b X Y = activeFactor (a+b+1) a β X Y := by
  rw [zWindow, hc X Y h, mul_div_cancel_left₀ _ (zShift_ne a b h)]

/-- Under the character identity the two physical sign statements are
equivalent. This lets either a path expansion or a proof for the circular
complex supply the normalized sign. -/
theorem ZKPolyFormula.window_iff (hc : ZKPolyFormula a b) :
    ZWindowNonneg a b ↔ ActiveWindow (a+b+1) a := by
  constructor <;> intro hw X Y h
  · rw [← hc.window_eq h]
    exact hw X Y h
  · rw [hc.window_eq h]
    exact hw X Y h

/-- Ordinary hook of a matrix coordinate after reversing negative
characters in the two opposite triangles of (9). -/
def zHook (X Y : Fin p → QQt) : NCoord p → QQt
  | .A i j => if j ≤ i then X j / Y i else Y i / X j
  | .B j i => if j ≤ i then X j / (β * Y i) else β * Y i / X j

/-- Both triangles of both matrices give ordinary monomials under
the independent component and gap inequalities. -/
theorem zHook_isMono (h : PhysicalNodes p X Y) (c : NCoord p) : IsMono (zHook X Y c) := by
  cases c with
  | A i j =>
    rw [zHook]
    split
    next hji => exact h.isMono_X_div_Y hji
    next hji => exact h.isMono_Y_div_X (lt_of_not_ge hji)
  | B j i =>
    have := macQ_ne_zero
    have := macT_ne_zero
    rw [zHook]
    split
    next hji =>
      convert IsMono.t.mul (h.isMono_X_div_qY hji) using 1
      field_simp
    next hji =>
      convert IsMono.q.mul (h.isMono_Y_div_tX (lt_of_not_ge hji)) using 1
      field_simp

/-- A sufficient form of `ZWindowNonneg` at physical nodes. Each summand has an
ordinary monomial coefficient and a complement of `p²+1` coordinates
with `choose (p+1) 2 - a` positive ones. Repeated terms are allowed.
This is a separate expansion problem, not a consequence claimed here
of Cohen–Macaulayness alone. -/
def ZHookExpansion (a b : ℕ) : Prop :=
  ∀ X Y : Fin (a+b+1) → QQt, PhysicalNodes (a+b+1) X Y →
    ∃ (n : ℕ) (u : Fin n → QQt) (S : Fin n → Finset (NCoord (a+b+1))),
      (∀ i, IsMono (u i) ∧ (S i).card = (a+b+1)^2+1 ∧
        ((S i).filter fun c => isPlus c.toCoord).card = (a+b+2).choose 2 - a) ∧
      zWindow a b X Y = ∑ i, u i * ∏ c ∈ S i, (1 - zHook X Y c)

/-- A physical hook expansion suffices for every order in the BDD
substitution. Only the total count is needed once signs are corrected. -/
theorem ZHookExpansion.nonneg (he : ZHookExpansion a b) : ZWindowNonneg a b := by
  intro X Y h
  obtain ⟨n,u,S,hs,hz⟩ := he X Y h
  rw [hz, sum_div]
  apply BddNonneg.sum
  intro i _
  obtain ⟨⟨r,s,hu⟩,hc,_⟩ := hs i
  rw [hu, mul_div_assoc, ← hc]
  exact ((BddNonneg.q.pow r).mul (BddNonneg.t.pow s)).mul
    (BddNonneg.normalized_prod _ fun c _ => bddNonneg_one_sub_of_isMono (zHook_isMono h c))

end SymFun.HookRibbon
