import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Data.Setoid.Basic
import Mathlib.Tactic.Abel

/-!
# The relative partition complex and its contraction

This file defines the complex (5) of `notes/macdonald_cumulants/schur_positivity.md`, with the
differential (6), for a diagram of modules on any partially ordered set with a greatest element. It
then proves the contraction of §4. Suppose that a monotone map f sends every element x to an element
f(x) ≤ x, moves the greatest element, and that all restrictions from x to f(x) are isomorphisms.
Then the complex is contractible.

In the application the elements are set partitions, with finer partitions smaller, and f takes the
common refinement with a fixed partition. The one-block partition is 0 in the note and ⊤ here.

The contraction is the one in the proof of Theorem 7.1 of *Schur positivity of LLT and Macdonald
cumulants*, Hexagon 2612.09825v1, contributed by A. Hu, (7.1)–(7.2) and p. 11,
https://hexagonmath.org/pdf/2612.09825v1#page=11, with the chains read in the opposite order. The
proof here is self-contained. It allows the modules to vary and uses neither freeness nor f ∘ f = f.
-/

noncomputable section

namespace Dolega.Complex

universe u v w

/-- The module at each vertex and the functorial restriction along every refinement. -/
structure Diagram (R : Type u) [Ring R] (P : Type v) [PartialOrder P] where
  obj : P → Type w
  [group : ∀ x, AddCommGroup (obj x)]
  [module : ∀ x, Module R (obj x)]
  res : ∀ {x y : P}, x ≤ y → obj y →ₗ[R] obj x
  res_id : ∀ {x} (a : obj x), res le_rfl a = a
  res_comp : ∀ {x y z} (h : x ≤ y) (k : y ≤ z) (a : obj z),
    res h (res k a) = res (h.trans k) a

attribute [instance] Diagram.group Diagram.module

variable {R : Type u} [Ring R] {P : Type v} [PartialOrder P] {a b x y z : P} {n : ℕ}

/-- A weakly descending list of `n` vertices below a bound `b`, ending at `z`.
The bound is external. The empty list has endpoint `b` for the augmentation. -/
inductive WeakChain (P : Type v) [PartialOrder P] : ℕ → P → P → Type v
  | nil {b : P} : WeakChain P 0 b b
  | cons {n : ℕ} {b x z : P} (h : x ≤ b) (s : WeakChain P n x z) : WeakChain P (n+1) b z

variable (A : Diagram R P)

/-- All cochains on weak chains of length `n`, with the value in the last module.
The relative complex in degree `k` will use `n = k + 1`. -/
abbrev Raw (b : P) (n : ℕ) := ∀ z, WeakChain P n b z → A.obj z

/-- Evaluate with a fixed first vertex `x`, leaving a cochain on the remaining list. -/
def first (h : x ≤ b) : Raw A b (n+1) →ₗ[R] Raw A x n where
  toFun c z s := c z (.cons h s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Two cochains on nonempty lists agree if they agree for each first vertex. -/
theorem first_ext {c e : Raw A b (n+1)}
    (he : ∀ x (h : x ≤ b), first A h c = first A h e) : c = e := by
  funext z s
  cases s with
  | cons h s => exact congrFun (congrFun (he _ h) _) s

/-- Assemble a linear map by prescribing its values for each first vertex. -/
def assemble {M : Type*} [AddCommGroup M] [Module R M]
    (g : ∀ x, x ≤ b → M →ₗ[R] Raw A x n) : M →ₗ[R] Raw A b (n+1) where
  toFun c _ s := match s with
    | .cons h t => g _ h c _ t
  map_add' c e := by
    funext z s
    cases s with
    | cons h t => exact congrFun (congrFun (map_add (g _ h) c e) _) t
  map_smul' r c := by
    funext z s
    cases s with
    | cons h t => exact congrFun (congrFun (map_smul (g _ h) r c) _) t

/-- Lower the bound on a list. Only the empty list needs coefficient transport. -/
def restrict (h : x ≤ b) : (n : ℕ) → Raw A b n →ₗ[R] Raw A x n
  | 0 => {
      toFun c _ s := match s with
        | .nil => A.res h (c b .nil)
      map_add' c e := by
        funext z s
        cases s
        exact map_add (A.res h) _ _
      map_smul' r c := by
        funext z s
        cases s
        exact map_smul (A.res h) _ _ }
  | _+1 => assemble A fun _ k => first A (k.trans h)

/-- On nonempty chains restriction only changes the proof of the bound. -/
theorem first_restrict (h : x ≤ b) (k : y ≤ x) (c : Raw A b (n+1)) :
    first A k (restrict A h _ c) = first A (k.trans h) c := rfl

/-- Restricting to the original bound leaves every cochain unchanged. -/
theorem restrict_self (c : Raw A b n) : restrict A (le_refl b) _ c = c := by
  cases n with
  | zero =>
    funext z s
    cases s
    exact A.res_id _
  | succ => exact first_ext A fun _ _ => rfl

/-- Successive restrictions compose, including on the augmentation. -/
theorem restrict_restrict (h : x ≤ b) (k : y ≤ x) (c : Raw A b n) :
    restrict A k _ (restrict A h _ c) = restrict A (k.trans h) _ c := by
  cases n with
  | zero =>
    funext z s
    cases s
    exact A.res_comp k h _
  | succ => exact first_ext A fun _ _ => rfl

/-- The ordinary augmented coboundary. Delete the head with sign +, then
delete each vertex of the tail with reversed sign. The last deletion uses `A.res`. -/
def delta : (n : ℕ) → ∀ {b : P}, Raw A b n →ₗ[R] Raw A b (n+1)
  | 0, _ => assemble A fun _ h => restrict A h 0
  | n+1, _ => assemble A fun _ h => restrict A h (n+1) - (delta n).comp (first A h)

/-- The coboundary of an augmentation value consists of its restrictions. -/
theorem first_delta_zero (h : x ≤ b) (c : Raw A b 0) :
    first A h (delta A 0 c) = restrict A h 0 c := rfl

/-- The head face and the alternating sum of the remaining faces. -/
theorem first_delta (h : x ≤ b) (c : Raw A b (n+1)) :
    first A h (delta A _ c) = restrict A h _ c - delta A n (first A h c) := rfl

/-- Restriction to a smaller bound commutes with taking the coboundary. -/
theorem restrict_delta (h : x ≤ b) (c : Raw A b n) :
    restrict A h _ (delta A _ c) = delta A _ (restrict A h _ c) := by
  apply first_ext A
  intro y k
  cases n with
  | zero => rw [first_restrict, first_delta_zero, first_delta_zero, restrict_restrict]
  | succ => rw [first_restrict, first_delta, first_delta, restrict_restrict, first_restrict]

/-- Opposite orders of deletion cancel. Functoriality enters through `restrict_delta`. -/
theorem delta_delta (c : Raw A b n) : delta A _ (delta A _ c) = 0 := by
  induction n generalizing b with
  | zero =>
    apply first_ext A
    intro x h
    rw [first_delta, first_delta_zero, restrict_delta, sub_self, map_zero]
  | succ n ih =>
    apply first_ext A
    intro x h
    rw [first_delta, first_delta, restrict_delta, map_sub, ih, sub_zero, sub_self, map_zero]

/-- Adjacent vertices in the list are distinct. The external bound is ignored. -/
def WeakChain.Strict : {n : ℕ} → {b z : P} → WeakChain P n b z → Prop
  | _, _, _, .nil => True
  | _, _, _, .cons _ .nil => True
  | _, _, _, .cons (x := x) _ (.cons (x := y) k s) => y ≠ x ∧ Strict (.cons k s)

/-- Normalized cochains vanish on all lists containing a repetition. -/
def Normalized (c : Raw A b n) : Prop := ∀ z (s : WeakChain P n b z), ¬s.Strict → c z s = 0

variable {A}

/-- A single vertex has no repetition. -/
theorem normalized_one (c : Raw A b 1) : Normalized A c := by
  intro z s
  cases s with
  | cons _ t =>
    cases t
    exact fun h => False.elim (h trivial)

/-- A difference of normalized cochains is normalized. -/
theorem Normalized.sub {c e : Raw A b n} (hc : Normalized A c) (he : Normalized A e) :
    Normalized A (c - e) := by
  intro z s hs
  exact (congrArg₂ (· - ·) (hc z s hs) (he z s hs)).trans (sub_zero 0)

/-- Fixing the head preserves vanishing on repetitions in the tail. -/
theorem Normalized.tail {c : Raw A b (n+1)} (hc : Normalized A c) (h : x ≤ b) :
    Normalized A (first A h c) := by
  intro z s hs
  cases s with
  | nil => exact False.elim (hs trivial)
  | cons k s => exact hc z (.cons h (.cons k s)) fun he => hs he.2

/-- A normalized cochain vanishes when the first two vertices agree. -/
theorem Normalized.repeat_head {c : Raw A b (n+2)} (hc : Normalized A c) (h : x ≤ b) :
    first A le_rfl (first A h c) = 0 := by
  funext z s
  exact hc z (.cons h (.cons le_rfl s)) fun he => he.1 rfl

/-- It suffices to check repetitions in the tail and at the first edge. -/
theorem normalized_cons {c : Raw A b (n+2)}
    (ht : ∀ x (h : x ≤ b), Normalized A (first A h c))
    (hr : ∀ x (h : x ≤ b), first A le_rfl (first A h c) = 0) : Normalized A c := by
  intro z s hs
  cases s with
  | @cons _ _ x _ h t =>
    cases t with
    | @cons _ _ y _ k s =>
      by_cases e : y = x
      · subst y
        exact congrFun (congrFun (hr x h) _) s
      · exact ht x h z (.cons k s) fun he => hs ⟨e, he⟩

/-- Lowering the bound does not change any vertex. -/
theorem Normalized.restrict {c : Raw A b n} (hc : Normalized A c) (h : x ≤ b) :
    Normalized A (restrict A h n c) := by
  intro z s hs
  cases s with
  | nil => exact False.elim (hs trivial)
  | cons k t =>
    cases t with
    | nil => exact False.elim (hs trivial)
    | cons l t => exact hc _ (.cons (k.trans h) (.cons l t)) hs

/-- The two faces deleting the first or second copy of a repeated vertex cancel. -/
theorem Normalized.delta {c : Raw A b n} (hc : Normalized A c) :
    Normalized A (delta A n c) := by
  induction n generalizing b with
  | zero => exact normalized_one _
  | succ n ih =>
    apply normalized_cons
    · intro x h
      rw [first_delta]
      exact (hc.restrict h).sub (ih (hc.tail h))
    · intro x h
      rw [first_delta, map_sub, first_restrict]
      cases n with
      | zero => rw [first_delta_zero, restrict_self, sub_self]
      | succ => rw [first_delta, restrict_self, hc.repeat_head h, map_zero, sub_zero, sub_self]

section Relative

variable [OrderTop P] (A)

/-- A relative cochain is zero unless the chain starts at the top. -/
def Relative (c : Raw A ⊤ (n+1)) : Prop := ∀ x (h : x ≤ ⊤), x ≠ ⊤ → first A h c = 0

/-- The relative coboundary vanishes on a chain starting strictly below the top,
since every face still starts below the top. -/
theorem Relative.delta {c : Raw A ⊤ (n+1)} (hc : Relative A c) :
    Relative A (delta A _ c) := by
  intro x h hx
  rw [first_delta, hc x h hx, map_zero, sub_zero]
  apply first_ext A
  intro y k
  rw [first_restrict, map_zero]
  exact hc _ _ fun e => hx (top_unique (e ▸ k))

/-- Degree `n` of (5), realized by extension by zero to all weak chains of
`n + 1` vertices. A strict chain starting at ⊤ contributes the last module. -/
def Cochain (n : ℕ) : Submodule R (Raw A ⊤ (n+1)) where
  carrier := {c | Normalized A c ∧ Relative A c}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => map_zero _⟩
  add_mem' := by
    intro c e hc he
    constructor
    · intro z s hs
      exact (congrArg₂ (· + ·) (hc.1 z s hs) (he.1 z s hs)).trans (add_zero 0)
    · intro x h hx
      rw [map_add, hc.2 _ h hx, he.2 _ h hx, add_zero]
  smul_mem' := by
    intro r c hc
    constructor
    · intro z s hs
      exact (congrArg (r • ·) (hc.1 z s hs)).trans (smul_zero r)
    · intro x h hx
      rw [map_smul, hc.2 _ h hx, smul_zero]

/-- The differential (6) of §4. The top face vanishes on strict chains, so the
negative ordinary coboundary starts with sign + on the first vertex after ⊤. -/
def d (n : ℕ) : Cochain A n →ₗ[R] Cochain A (n+1) :=
  ((-delta A (n+1)).comp (Cochain A n).subtype).codRestrict _ fun c =>
    (Cochain A (n+1)).neg_mem (show delta A _ c.val ∈ Cochain A (n+1) from
      ⟨Normalized.delta c.property.1, Relative.delta A c.property.2⟩)

/-- On weak chains the differential is the negative ordinary coboundary,
including the coefficient map for the final deletion. -/
theorem d_val (c : Cochain A n) : (d A n c).val = -delta A _ c.val := rfl

/-- In degree zero the component at a strict refinement is its restriction map. -/
theorem d_zero (c : Cochain A 0) (hx : x ≠ ⊤) :
    (d A 0 c).val x (.cons le_rfl (.cons le_top .nil)) =
      A.res le_top (c.val ⊤ (.cons le_rfl .nil)) := by
  change -(first A le_top (first A le_rfl (delta A 1 c.val)) x .nil) = _
  rw [first_delta, map_sub, first_restrict,
    (show Relative A c.val from c.property.2) x le_top hx, first_delta_zero, zero_sub]
  exact neg_neg _

/-- The normalized relative differential squares to zero in every degree. -/
theorem d_d (c : Cochain A n) : d A _ (d A _ c) = 0 := by
  apply Subtype.ext
  rw [d_val, d_val, map_neg, delta_delta, neg_zero, neg_zero]
  rfl

end Relative

/-- A monotone refinement of each vertex for which every coefficient restriction
is invertible. For the contraction we will also require that the top moves. -/
structure Cut (A : Diagram R P) where
  f : P → P
  mono : Monotone f
  below : ∀ x, f x ≤ x
  bij : ∀ x, Function.Bijective (A.res (below x))

namespace Cut

variable (K : Cut A)

/-- Identify a coefficient module with that at its refinement. -/
def iso (x : P) : A.obj x ≃ₗ[R] A.obj (K.f x) :=
  LinearEquiv.ofBijective _ (K.bij x)

/-- The inverse identifications commute with all refinement maps by functoriality. -/
theorem naturality (h : x ≤ b) (v : A.obj (K.f b)) :
    A.res h ((K.iso b).symm v) = (K.iso x).symm (A.res (K.mono h) v) := by
  apply (K.iso x).injective
  rw [LinearEquiv.apply_symm_apply]
  change A.res (K.below x) _ = _
  rw [A.res_comp, ← A.res_comp (K.mono h) (K.below b)]
  exact congrArg (A.res (K.mono h)) ((K.iso b).apply_symm_apply v)

/-- Evaluate on the image list under `f` and transport back at the endpoint.
The input bound `b` can be any upper bound for the image of the output bound `x`. -/
def pull : (n : ℕ) → ∀ {x b : P}, K.f x ≤ b → Raw A b n →ₗ[R] Raw A x n
  | 0, x, b, k => {
      toFun c _ s := match s with
        | .nil => (K.iso x).symm (A.res k (c b .nil))
      map_add' c e := by
        funext z s
        cases s
        exact map_add ((K.iso x).symm.toLinearMap.comp (A.res k)) _ _
      map_smul' r c := by
        funext z s
        cases s
        exact map_smul ((K.iso x).symm.toLinearMap.comp (A.res k)) _ _ }
  | n+1, _, _, k => assemble A fun y h =>
      (pull n (le_refl (K.f y))).comp (first A ((K.mono h).trans k))

/-- Pullback on the empty list is the identity when the bound is unchanged. -/
theorem pull_empty (c : Raw A b 0) : K.pull 0 (K.below b) c = c := by
  funext z s
  cases s
  exact (K.iso b).symm_apply_apply _

/-- The first vertex used by pullback is its image under the cut. -/
theorem first_pull (k : K.f x ≤ b) (h : y ≤ x) (c : Raw A b (n+1)) :
    first A h (K.pull _ k c) = K.pull _ (le_refl (K.f y))
      (first A ((K.mono h).trans k) c) := rfl

/-- Pullback is compatible with a smaller output bound. For the empty list this
uses the naturality of the inverse identifications. -/
theorem restrict_pull (k : K.f x ≤ b) (h : y ≤ x) (c : Raw A b n) :
    restrict A h n (K.pull n k c) = K.pull n ((K.mono h).trans k) c := by
  cases n with
  | zero =>
    funext z s
    cases s
    change A.res h ((K.iso x).symm (A.res k (c b .nil))) = (K.iso y).symm _
    rw [K.naturality, A.res_comp]
  | succ => exact first_ext A fun _ _ => rfl

/-- Pullback is compatible with a smaller input bound. -/
theorem pull_restrict (k : K.f y ≤ x) (h : x ≤ b) (c : Raw A b n) :
    K.pull n k (restrict A h n c) = K.pull n (k.trans h) c := by
  cases n with
  | zero =>
    funext z s
    cases s
    exact congrArg (K.iso y).symm (A.res_comp k h (c b .nil))
  | succ => exact first_ext A fun _ _ => rfl

/-- Pullback commutes with all faces of the augmented coboundary. -/
theorem pull_delta (k : K.f x ≤ b) (c : Raw A b n) :
    K.pull _ k (delta A _ c) = delta A _ (K.pull _ k c) := by
  induction n generalizing x b with
  | zero =>
    apply first_ext A
    intro y h
    rw [K.first_pull, first_delta_zero, K.pull_restrict, first_delta_zero, K.restrict_pull]
  | succ n ih =>
    apply first_ext A
    intro y h
    rw [K.first_pull, first_delta, map_sub, ih, K.pull_restrict, first_delta, K.first_pull,
      K.restrict_pull]

/-- A repeated vertex remains repeated after applying a cut. -/
theorem normalized_pull (k : K.f x ≤ b) {c : Raw A b n} (hc : Normalized A c) :
    Normalized A (K.pull _ k c) := by
  induction n generalizing x b with
  | zero =>
    intro z s hs
    cases s
    exact False.elim (hs trivial)
  | succ n ih =>
    cases n with
    | zero => exact normalized_one _
    | succ =>
      apply normalized_cons
      · intro y h
        rw [K.first_pull]
        exact ih _ (hc.tail _)
      · intro y h
        rw [K.first_pull, K.first_pull, hc.repeat_head, map_zero]

/-- The alternating prism of Hexagon 2612.09825v1, Theorem 7.1, p. 11, read
from the top. For each vertex `xᵢ` insert `f xᵢ` immediately after it and
apply `f` to the suffix. The first term has sign +, then the signs alternate.
The inverse identification at the end is part of `pull`. -/
def prism : (n : ℕ) → ∀ {b : P}, Raw A b (n+1) →ₗ[R] Raw A b n
  | 0, _ => 0
  | n+1, _ => assemble A fun x h =>
      ((first A le_rfl).comp (K.pull (n+1) (K.below x)) - prism n).comp (first A h)

/-- The prism on a list with head `x` consists of the term inserting `f x`
and the negative prism on its tail, with `x` fixed. -/
theorem first_prism (h : x ≤ b) (c : Raw A b (n+2)) :
    first A h (K.prism _ c) =
      first A le_rfl (K.pull _ (K.below x) (first A h c)) - K.prism _ (first A h c) := rfl

/-- Lowering the bound commutes with the prism. -/
theorem restrict_prism (h : x ≤ b) (c : Raw A b (n+1)) :
    restrict A h _ (K.prism n c) = K.prism n (restrict A h _ c) := by
  cases n with
  | zero => exact map_zero _
  | succ => exact first_ext A fun _ _ => rfl

/-- The first face of the prism applied to a coboundary. Commuting the other
faces past pullback puts the two interior sums in the order needed to cancel. -/
theorem first_prism_delta (h : x ≤ b) (c : Raw A b (n+1)) :
    first A h (K.prism _ (delta A _ c)) =
      first A h (K.pull _ (K.below b) c) -
      first A le_rfl (delta A _ (K.pull _ (K.below x) (first A h c))) -
      (restrict A h _ (K.prism _ c) - K.prism _ (delta A _ (first A h c))) := by
  rw [K.first_prism, first_delta, map_sub, map_sub, map_sub, K.pull_restrict,
    K.pull_delta, K.restrict_prism]
  rfl

/-- On all weak chains the prism gives a homotopy from the identity to pullback.
The first-face calculation telescopes by induction on the tail of the chain. -/
theorem prism_delta (c : Raw A b (n+1)) :
    delta A _ (K.prism _ c) + K.prism _ (delta A _ c) = K.pull _ (K.below b) c - c := by
  induction n generalizing b with
  | zero =>
    apply first_ext A
    intro x h
    rw [map_add, first_delta_zero, K.first_prism_delta, K.pull_empty, first_delta_zero,
      restrict_self, map_sub]
    simp only [prism, LinearMap.zero_apply, map_zero, sub_zero, zero_add]
  | succ n ih =>
    apply first_ext A
    intro x h
    rw [map_add, K.first_prism_delta, first_delta, K.first_prism, map_sub, first_delta,
      restrict_self, map_sub, eq_sub_of_add_eq' (ih (first A h c))]
    abel

/-- Every prism term over a repetition has a repetition, either before or
after the transition to the refined list. -/
theorem normalized_prism {c : Raw A b (n+1)} (hc : Normalized A c) :
    Normalized A (K.prism n c) := by
  induction n generalizing b with
  | zero =>
    intro z s hs
    cases s
    exact False.elim (hs trivial)
  | succ n ih =>
    cases n with
    | zero => exact normalized_one _
    | succ =>
      apply normalized_cons
      · intro x h
        rw [K.first_prism]
        exact ((K.normalized_pull _ (hc.tail h)).tail _).sub (ih (hc.tail h))
      · intro x h
        rw [K.first_prism, map_sub, (K.normalized_pull _ (hc.tail h)).repeat_head,
          K.first_prism, hc.repeat_head, map_zero, map_zero, map_zero, sub_zero, sub_zero]

variable [OrderTop P]

/-- Every prism term starts at the original first vertex. -/
theorem relative_prism {c : Raw A ⊤ (n+2)} (hc : Relative A c) :
    Relative A (K.prism _ c) := by
  intro x h hx
  rw [K.first_prism, hc x h hx, map_zero, map_zero, map_zero, sub_zero]

/-- When the top moves, every image chain starts strictly below the top.
Consequently the entire relative pullback vanishes. -/
theorem pull_eq_zero (ht : K.f ⊤ ≠ ⊤) {c : Raw A ⊤ (n+1)} (hc : Relative A c) :
    K.pull _ (K.below ⊤) c = 0 := by
  apply first_ext A
  intro x h
  have hx : K.f x ≠ ⊤ := fun e => ht (top_unique (e.ge.trans (K.mono h)))
  rw [K.first_pull, hc _ _ hx, map_zero, map_zero]

/-- The prism on normalized relative cochains lowers degree by one. -/
def homotopy (n : ℕ) : Cochain A (n+1) →ₗ[R] Cochain A n :=
  ((K.prism (n+1)).comp (Cochain A (n+1)).subtype).codRestrict _ fun c =>
    ⟨K.normalized_prism c.property.1, K.relative_prism c.property.2⟩

/-- The homotopy is obtained by applying the weak-chain prism to the zero extension. -/
theorem homotopy_val (c : Cochain A (n+1)) :
    (K.homotopy n c).val = K.prism _ c.val := rfl

/-- In degree zero the contraction consists of `H d = id`. -/
theorem homotopy_d_zero (ht : K.f ⊤ ≠ ⊤) (c : Cochain A 0) :
    K.homotopy 0 (d A 0 c) = c := by
  have e := K.prism_delta c.val
  rw [K.pull_eq_zero ht c.property.2, zero_sub] at e
  have h0 : K.prism 0 c.val = 0 := rfl
  rw [h0, map_zero, zero_add (K.prism _ _)] at e
  apply Subtype.ext
  rw [K.homotopy_val, d_val, map_neg, e, neg_neg]

/-- If the cut moves ⊤ and all cut restrictions are invertible, the normalized
relative complex contracts in every positive degree. This is the local
contraction in §4, before any argument about supports or depth. -/
theorem contraction (ht : K.f ⊤ ≠ ⊤) (c : Cochain A (n+1)) :
    d A n (K.homotopy n c) + K.homotopy (n+1) (d A (n+1) c) = c := by
  apply Subtype.ext
  change (d A _ _).val + (K.homotopy _ _).val = _
  rw [d_val, K.homotopy_val, K.homotopy_val, d_val, map_neg, ← neg_add, K.prism_delta,
    K.pull_eq_zero ht c.property.2, zero_sub, neg_neg]

/-- Exactness at the left end follows from the left inverse in degree zero. -/
theorem injective (ht : K.f ⊤ ≠ ⊤) : Function.Injective (d A 0) :=
  Function.LeftInverse.injective (K.homotopy_d_zero ht)

/-- Every cocycle of positive degree is the coboundary of its prism. -/
theorem exact (ht : K.f ⊤ ≠ ⊤) (n : ℕ) : Function.Exact (d A n) (d A (n+1)) := by
  intro c
  constructor
  · intro hc
    refine ⟨K.homotopy n c, ?_⟩
    simpa only [hc, map_zero, add_zero] using K.contraction ht c
  · rintro ⟨e, rfl⟩
    exact d_d A e

end Cut

section Inf

variable {Q : Type*} [SemilatticeInf Q] [OrderTop Q] (B : Diagram R Q) (θ : Q)
  (hθ : ∀ x : Q, Function.Bijective (B.res (inf_le_left (a := x) (b := θ))))

/-- In a meet semilattice the common refinement with a fixed vertex gives a cut
as soon as all corresponding coefficient restrictions are isomorphisms. -/
def Cut.ofInf : Cut B where
  f x := x ⊓ θ
  mono := fun _ _ h => inf_le_inf_right θ h
  below _ := inf_le_left
  bij := hθ

/-- The single-cut exactness used in §4. For a proper cut θ it suffices to have
the isomorphisms to the common refinements, including the one from ⊤ to θ.
This gives the local part of Hexagon 2612.09825v1, Theorem 7.1, p. 11. -/
theorem exact_of_inf (hne : θ ≠ ⊤)
    (h : ∀ x : Q, Function.Bijective (B.res (inf_le_left (a := x) (b := θ)))) :
    Function.Injective (d B 0) ∧ ∀ n, Function.Exact (d B n) (d B (n+1)) := by
  have ht : (Cut.ofInf B θ h).f ⊤ ≠ ⊤ := by
    change ⊤ ⊓ θ ≠ ⊤
    rwa [top_inf_eq]
  exact ⟨(Cut.ofInf B θ h).injective ht, (Cut.ofInf B θ h).exact ht⟩

end Inf

section Partitions

variable {ι : Type*} (D : Diagram R (Setoid ι)) (θ : Setoid ι)

/-- The single-cut hypothesis after base change. The common refinement of π and
θ splits each block of π by its nonempty intersections with the blocks of θ. -/
def InvertibleAt : Prop :=
  ∀ π : Setoid ι, Function.Bijective (D.res (show π ⊓ θ ≤ π from inf_le_left))

/-- Construct the partition cut of §4 from invertible common-refinement maps. -/
def singleCut (h : InvertibleAt D θ) : Cut D := Cut.ofInf D θ h

/-- A nontrivial cut takes the indiscrete partition to a proper refinement. -/
theorem singleCut_moves_top (hθ : θ ≠ ⊤) (h : InvertibleAt D θ) :
    (singleCut D θ h).f ⊤ ≠ ⊤ := by
  change ⊤ ⊓ θ ≠ ⊤
  rwa [top_inf_eq]

/-- One nontrivial partition with invertible common-refinement maps suffices
for exactness at every term, including injectivity at degree zero. -/
theorem exact_of_singleCut (hθ : θ ≠ ⊤) (h : InvertibleAt D θ) :
    Function.Injective (d D 0) ∧ ∀ n, Function.Exact (d D n) (d D (n+1)) :=
  exact_of_inf D θ hθ h

end Partitions

end Dolega.Complex
