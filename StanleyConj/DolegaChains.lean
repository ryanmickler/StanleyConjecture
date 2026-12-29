import StanleyConj.DolegaComplex
import StanleyConj.DolegaEuler
import Mathlib.LinearAlgebra.StdBasis

/-!
# The terms of the relative partition complex

This file identifies the terms of the complex (5) of `notes/macdonald_cumulants/schur_positivity.md`
with products of endpoint modules over chains of strict refinements, and computes their dimensions
(§§4 and 6). The one-block partition is 0 in the note and ⊤ in the order on setoids. A cochain of
degree k belongs to a chain of k strict refinements, hence of k + 1 partitions.

`StanleyConj.DolegaComplex` defines a cochain on all weak chains and requires it to vanish on chains
with a repetition and on chains that do not start at ⊤. The lists there are built from the first
step and `Dolega.Chain` from the last step. An induction on the length shows that the two
descriptions agree.
-/

namespace Dolega.Chains
noncomputable section

section Steps
variable {P : Type*} [PartialOrder P]

/-- The k strict steps from x to z. The weak list omits the initial x,
so we put it back before testing strictness of the first step. -/
abbrev Steps (x z : P) (k : ℕ) :=
  {s : Complex.WeakChain P k x z // (Complex.WeakChain.cons (le_refl x) s).Strict}

/-- A list of zero steps ends at its initial vertex. -/
def zeroEquiv (x z : P) : Steps x z 0 ≃ PLift (z = x) where
  toFun s := by rcases s with ⟨s, _⟩; cases s; exact ⟨rfl⟩
  invFun h := by rw [h.down]; exact ⟨.nil, trivial⟩
  left_inv s := by rcases s with ⟨s, _⟩; cases s; rfl
  right_inv _ := Subsingleton.elim _ _

/-- Strictness only compares adjacent vertices, independently of the external bound. -/
theorem strict_cons_iff {x y z : P} {k : ℕ} (h : y ≤ x) (s : Complex.WeakChain P k y z) :
    (Complex.WeakChain.cons h s).Strict ↔ (Complex.WeakChain.cons (le_refl y) s).Strict := by
  cases s <;> rfl

/-- Separating the first step leaves a strict list from its target to z. -/
def firstEquiv (x z : P) (k : ℕ) :
    Steps x z (k + 1) ≃ Σ y : {y : P // y < x}, Steps y.val z k where
  toFun
    | ⟨.cons h s, hs⟩ => ⟨⟨_, lt_of_le_of_ne h hs.1⟩, s, (strict_cons_iff h s).mp hs.2⟩
  invFun a := ⟨.cons a.1.property.le a.2.val, a.1.property.ne,
    (strict_cons_iff _ _).mpr a.2.property⟩
  left_inv s := by rcases s with ⟨s, _⟩; cases s; rfl
  right_inv _ := rfl

/-- Separate the last step instead. With two or more steps the first
and penultimate vertices can be selected in either order. -/
def lastEquiv (x z : P) (k : ℕ) :
    Steps x z (k + 1) ≃ Σ y : {y : P // z < y}, Steps x y.val k := by
  induction k generalizing x with
  | zero =>
    exact {
      toFun := fun
        | ⟨.cons h .nil, hs⟩ => ⟨⟨_, lt_of_le_of_ne h hs.1⟩, .nil, trivial⟩
      invFun := fun
        | ⟨⟨_, h⟩, .nil, _⟩ => ⟨.cons h.le .nil, h.ne, trivial⟩
      left_inv := by rintro ⟨s, _⟩; cases s with | cons _ t => cases t; rfl
      right_inv := by rintro ⟨⟨_, _⟩, s, _⟩; cases s; rfl }
  | succ k ih =>
    calc
      _ ≃ (Σ y : {y : P // y < x}, Steps y.val z (k + 1)) := firstEquiv x z _
      _ ≃ (Σ y : {y : P // y < x}, Σ w : {w : P // z < w}, Steps y.val w.val k) :=
        Equiv.sigmaCongrRight fun y => ih y.val
      _ ≃ (Σ w : {w : P // z < w}, Σ y : {y : P // y < x}, Steps y.val w.val k) :=
        ⟨fun s => ⟨s.2.1, s.1, s.2.2⟩, fun s => ⟨s.2.1, s.1, s.2.2⟩, fun _ => rfl, fun _ => rfl⟩
      _ ≃ _ := Equiv.sigmaCongrRight fun w => (firstEquiv x w.val k).symm

end Steps

variable {ι : Type}

/-- The strict lists in (5) are exactly the chains counted at π in §6.
Each step can be any strict refinement, including a split into many blocks. -/
def chainEquiv (π : Setoid ι) (k : ℕ) : Steps ⊤ π k ≃ Chain π k := by
  induction k generalizing π with
  | zero => exact (zeroEquiv ⊤ π).trans (Chain.zeroEquiv π).symm
  | succ k ih =>
    exact (lastEquiv ⊤ π k).trans ((Equiv.sigmaCongrRight fun τ : {τ // π < τ} => ih τ.val).trans
      (Chain.succEquiv π k).symm)

section Cochains
open Classical
variable {R : Type*} [Ring R] (A : Complex.Diagram R (Setoid ι)) {k : ℕ}

/-- Extend the endpoint values by zero on lists with a repetition or an initial
vertex other than ⊤. These are exactly the two conditions defining (5). -/
def extend (e : ChainTerm A.obj k) : Complex.Raw A ⊤ (k + 1) :=
  fun π s => match s with
  | .cons (x := x) _ t =>
    if hx : x = ⊤ then by
      subst x
      exact if hs : (Complex.WeakChain.cons le_rfl t).Strict then
        e π (chainEquiv π k ⟨t, hs⟩) else 0
    else 0

/-- Extension by zero satisfies normalization and the relative condition. -/
theorem extend_mem (e : ChainTerm A.obj k) : extend A e ∈ Complex.Cochain A k := by
  constructor
  · intro π s hs
    cases s with
    | @cons _ _ x _ h t =>
      by_cases hx : x = ⊤
      · subst x
        simp [extend, hs]
      · simp [extend, hx]
  · intro x h hx
    funext π t
    change extend A e π (.cons h t) = 0
    simp [extend, hx]

/-- The linear equivalence of (5) over any ring. Restrict to strict lists
beginning at ⊤, keeping the coefficient at their last vertex. Its inverse
extends by zero. No finiteness assumption on the input or the modules is needed. -/
def cochainEquiv (k : ℕ) : Complex.Cochain A k ≃ₗ[R] ChainTerm A.obj k where
  toFun c π s := c.val π (.cons le_rfl ((chainEquiv π k).symm s).val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun e := ⟨extend A e, extend_mem A e⟩
  left_inv c := by
    apply Subtype.ext
    funext π s
    cases s with
    | @cons _ _ x _ h t =>
      by_cases hx : x = ⊤
      · subst x
        by_cases hs : (Complex.WeakChain.cons le_rfl t).Strict
        · simp [extend, hs]
        · simp [extend, hs]
          exact (c.property.1 π (.cons h t) hs).symm
      · have hz : c.val π (.cons h t) = 0 := congrFun (congrFun (c.property.2 x h hx) π) t
        simp [extend, hx, hz]
  right_inv e := by
    funext π s
    simp [extend, ((chainEquiv π k).symm s).property]

/-- If all chains in degree k end at π, evaluating the endpoint product
there loses no information. The inverse puts zero at the other endpoints. -/
def onlyEndpointEquiv (π : Setoid ι) (h : ∀ τ, Chain τ k → τ = π) :
    Complex.Cochain A k ≃ₗ[R] (Chain π k → A.obj π) :=
  (cochainEquiv A k).trans {
    toFun c := c π
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    invFun e := Pi.single π e
    left_inv c := by
      funext τ s
      obtain rfl := h τ s
      simp only [Pi.single_eq_same]
    right_inv e := Pi.single_eq_same _ _ }

/-- Degree zero consists of one copy of the indiscrete endpoint, for every order. -/
def cochainZeroEquiv : Complex.Cochain A 0 ≃ₗ[R] A.obj ⊤ :=
  (onlyEndpointEquiv A ⊤ (fun τ s => (Chain.zeroEquiv τ s).down)).trans {
    toFun e := e .start
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    invFun a := fun _ => a
    left_inv e := by funext s; cases s; rfl
    right_inv _ := rfl }

variable [Fintype ι]

/-- For a finite input, finitely generated endpoints give finitely generated
terms of (5), over the same ring. -/
theorem cochain_finite [∀ π, Module.Finite R (A.obj π)] (k : ℕ) :
    Module.Finite R (Complex.Cochain A k) :=
  Module.Finite.equiv (cochainEquiv A k).symm

/-- For a finite input, free endpoints give free terms of (5). -/
theorem cochain_free [∀ π, Module.Free R (A.obj π)] (k : ℕ) :
    Module.Free R (Complex.Cochain A k) :=
  Module.Free.of_equiv (cochainEquiv A k).symm

variable [Nonempty ι]

/-- In positive order only the discrete endpoint occurs in the last degree.
Any other endpoint would have strictly fewer blocks than the discrete one. -/
theorem top_endpoint {π : Setoid ι} (s : Chain π (Fintype.card ι - 1)) : π = ⊥ := by
  by_contra h
  have hlt := (blocks_lt (bot_lt_iff_ne_bot.mpr h)).trans_le (Fintype.card_quotient_le _)
  exact (Nat.le_sub_one_of_lt hlt).not_gt s.length_lt_blocks

/-- The top term is a product of copies of the discrete endpoint indexed
by maximal chains. This also holds in order one, where ⊤ and ⊥ coincide. -/
def cochainTopEquiv :
    Complex.Cochain A (Fintype.card ι - 1) ≃ₗ[R]
      (Chain (⊥ : Setoid ι) (Fintype.card ι - 1) → A.obj ⊥) :=
  onlyEndpointEquiv A ⊥ fun _ => top_endpoint

/-- Above degree r − 1 the cochain submodule itself is zero. Each strict
step adds a block, and there are at most r blocks. -/
theorem cochain_eq_bot (hk : Fintype.card ι ≤ k) : Complex.Cochain A k = ⊥ := by
  apply (Complex.Cochain A k).eq_bot_iff.mpr
  intro c hc
  have h : (⟨c, hc⟩ : Complex.Cochain A k) = 0 := by
    apply (cochainEquiv A k).injective
    funext π s
    exact (hk.not_gt s.length_lt_card).elim
  exact congrArg Subtype.val h

/-- At degree r − 1 and above the differential has zero target, so the top
cokernel used in the Euler calculation is the full top cohomology. -/
theorem d_eq_zero (hk : Fintype.card ι - 1 ≤ k) : Complex.d A k = 0 := by
  have he : Complex.Cochain A (k + 1) = ⊥ :=
    cochain_eq_bot A (Nat.sub_le_iff_le_add.mp hk)
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  exact (Complex.Cochain A _).eq_bot_iff.mp he _ (Complex.d A k c).property

end Cochains

section Euler
open Module
variable [Fintype ι] {K : Type*} [Field K] (A : Complex.Diagram K (Setoid ι))
  [∀ π, FiniteDimensional K (A.obj π)]

/-- The dimension of the cochains (5) in degree k is the sum over the endpoints of the number of
chains times the dimension of the endpoint. -/
theorem finrank_cochain (k : ℕ) :
    finrank K (Complex.Cochain A k) =
      ∑ π, Fintype.card (Chain π k) * finrank K (A.obj π) :=
  (cochainEquiv A k).finrank_eq.trans (finrank_chainTerm K A.obj k)

variable [Nonempty ι]

/-- Before imposing any exactness, the alternating sum of the dimensions
of (5) is the weighted sum over endpoints in §6. -/
theorem euler_eq_weighted_sum :
    ∑ k ∈ Finset.range (Fintype.card ι), (-1 : ℤ) ^ k * finrank K (Complex.Cochain A k) =
      ∑ π, weight (blocks π) * (finrank K (A.obj π) : ℤ) := by
  simp_rw [finrank_cochain]
  exact weighted_chain_sum (fun π => finrank K (A.obj π))

/-- The Euler identity of §6 for the differential (6), assuming exactness
strictly below the top degree. Order one requires no exactness assumption. -/
theorem weighted_sum_eq_top (he : ExactBelow (Complex.d A) (Fintype.card ι - 1)) :
    ∑ π, weight (blocks π) * (finrank K (A.obj π) : ℤ) =
      (-1 : ℤ) ^ (Fintype.card ι - 1) *
        finrank K (Complex.Cochain A (Fintype.card ι - 1) ⧸
          boundaries (Complex.d A) (Fintype.card ι - 1)) := by
  let : ∀ k, FiniteDimensional K (Complex.Cochain A k) := cochain_finite A
  exact Dolega.weighted_sum_eq_top (Complex.d A) (fun π => finrank K (A.obj π))
    (fun k _ => finrank_cochain A k) he

end Euler
end
end Dolega.Chains
