import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The cumulative Hilbert count of a family of supports

The support formula of Codex, `bdd_circular_chains.md` §6 (10), at
52e4bc7, summed through ordinary degree `n`. We count directly by Pascal
recursion, including the empty support. No purity is required.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset

variable {E : Type} [Finite E] [DecidableEq E]

/-- Exponents of all monomials of ordinary degree at most `n`. -/
def degreeBall (E : Type) [Finite E] (n : ℕ) : Finset (E →₀ ℕ) :=
  (Finsupp.finite_of_degree_le n).toFinset

omit [DecidableEq E] in
/-- Membership is the ordinary degree bound. -/
theorem mem_degreeBall {n : ℕ} {d : E →₀ ℕ} : d ∈ degreeBall E n ↔ d.degree ≤ n := by
  simp [degreeBall]

/-- The exponents of degree at most `n` having exactly support `S`. -/
def exactSupportBall (S : Finset E) (n : ℕ) :=
  (degreeBall E n).filter fun d => d.support = S

/-- A monomial of exact support `S` has positive exponents precisely there. -/
theorem mem_exactSupportBall {S : Finset E} {n : ℕ} {d : E →₀ ℕ} :
    d ∈ exactSupportBall S n ↔ d.degree ≤ n ∧ d.support = S := by
  rw [exactSupportBall, mem_filter, mem_degreeBall]

/-- Removing one copy of a prescribed variable either keeps the
support or deletes exactly that variable. -/
theorem exactSupportBall_insert {S : Finset E} {e : E} (he : e ∉ S) (n : ℕ) :
    exactSupportBall (insert e S) (n+1) =
      (exactSupportBall S n ∪ exactSupportBall (insert e S) n).image
        (fun d => d + Finsupp.single e 1) := by
  have hs (d : E →₀ ℕ) : (d + Finsupp.single e 1).support = insert e d.support := by
    rw [Finsupp.support_add_eq_union, Finsupp.support_single _ one_ne_zero,
      union_comm, singleton_union]
  have hsub (T : Finset E) : insert e T = insert e S ↔ T = S ∨ T = insert e S := by
    constructor
    · intro h
      by_cases hx : e ∈ T
      · exact Or.inr ((insert_eq_of_mem hx).symm.trans h)
      · left
        simpa [hx, he] using congrArg (fun t => Finset.erase t e) h
    · rintro (rfl | rfl) <;> simp
  ext d
  simp only [mem_exactSupportBall, mem_image, mem_union]
  constructor
  · rintro ⟨hd, hS⟩
    have hn : d e ≠ 0 := Finsupp.mem_support_iff.mp (hS.symm ▸ mem_insert_self _ _)
    have hle : Finsupp.single e 1 ≤ d := by rw [Finsupp.single_le_iff]; exact Nat.pos_of_ne_zero hn
    have hr := tsub_add_cancel_of_le hle
    refine ⟨_, ?_, hr⟩
    have hdeg : (d - Finsupp.single e 1).degree ≤ n := by
      have h := congrArg Finsupp.degree hr
      rw [map_add, Finsupp.degree_single] at h
      omega
    have ht := (hsub _).mp ((hs _).symm.trans ((congrArg Finsupp.support hr).trans hS))
    exact ht.imp (fun h => ⟨hdeg,h⟩) (fun h => ⟨hdeg,h⟩)
  · rintro ⟨f,hf,rfl⟩
    rw [map_add, Finsupp.degree_single, hs, hsub]
    exact ⟨Nat.add_le_add_right (hf.elim And.left And.left) _,hf.imp And.right And.right⟩

/-- Cumulative stars and bars with prescribed positive support. -/
theorem card_exactSupportBall (S : Finset E) (n : ℕ) :
    (exactSupportBall S n).card = n.choose S.card := by
  have hempty (k : ℕ) : exactSupportBall (∅ : Finset E) k = {0} := by
    ext d
    rw [mem_exactSupportBall, Finsupp.support_eq_empty, mem_singleton]
    exact ⟨And.right, by rintro rfl; simp⟩
  induction n generalizing S with
  | zero =>
    have hz : exactSupportBall S 0 = if S = ∅ then {0} else ∅ := by
      ext d
      by_cases h : S = ∅
      · simp [h, hempty]
      · simp [h, mem_exactSupportBall, Finsupp.degree_eq_zero_iff]
        grind
    rw [hz]
    by_cases h : S = ∅
    · simp [h]
    · simp [h, Nat.choose_eq_zero_of_lt (card_pos.mpr (nonempty_iff_ne_empty.mpr h))]
  | succ n ih =>
    induction S using Finset.induction_on with
    | empty => simp [hempty]
    | @insert e S he _ =>
      have hdis : Disjoint (exactSupportBall S n) (exactSupportBall (insert e S) n) := by
        refine disjoint_left.mpr fun d h₁ h₂ => he ?_
        rw [← (mem_exactSupportBall.mp h₁).2, (mem_exactSupportBall.mp h₂).2]
        exact mem_insert_self _ _
      rw [exactSupportBall_insert he, card_image_of_injective _ (add_left_injective _),
        card_union_of_disjoint hdis, ih, ih, card_insert_of_notMem he, Nat.choose_succ_succ]

/-- Exponents through degree `n` whose support is an allowed face. -/
def faceBall (Δ : Finset (Finset E)) (n : ℕ) :=
  (degreeBall E n).filter fun d => d.support ∈ Δ

/-- The cumulative Hilbert count is the binomial transform of the
face numbers. -/
theorem card_faceBall (Δ : Finset (Finset E)) (n : ℕ) :
    (faceBall Δ n).card = ∑ S ∈ Δ, n.choose S.card := by
  rw [card_eq_sum_card_fiberwise (s := faceBall Δ n) (t := Δ) (f := Finsupp.support)
    (fun _ h => (mem_filter.mp h).2)]
  refine sum_congr rfl fun S hS => ?_
  rw [← card_exactSupportBall]
  congr 1
  ext d
  simp only [faceBall, mem_filter, mem_degreeBall, mem_exactSupportBall]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1,h.2.symm ▸ hS⟩,h.2⟩⟩

end SymFun.HookRibbon.Circular
