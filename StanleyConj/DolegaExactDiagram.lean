import StanleyConj.DolegaExactCochain
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Data.Fintype.EquivFin

/-!
# Exactness for diagrams with local isomorphisms

This file proves §§4–5 of `notes/macdonald_cumulants/schur_positivity.md` for a diagram of finite
flat modules over a polynomial ring in the shift variables. Suppose that a refinement map becomes an
isomorphism at every prime that contains none of the differences of the shifts it separates. Then
the complex (5)–(6) is exact below its last degree, and its last cohomology is finite over the
coefficient ring. At a prime that omits some shift, the contraction uses the partition that groups
the inputs whose shifts agree modulo the prime.
-/

namespace Dolega.Exact

open Dolega.Complex MvPolynomial

noncomputable section

variable {K σ P : Type*} [CommRing K] [Fintype σ] [PartialOrder P] [OrderTop P]

section Diagram

variable (A : Diagram (MvPolynomial σ K) P)

/-- At every prime missing a shift there is a cut moving the top of the
poset, with invertible restrictions in the localized coefficient diagram. -/
def LocalizedCuts : Prop :=
  ∀ (p : Ideal (MvPolynomial σ K)) [p.IsPrime], (∃ j, X j ∉ p) →
    ∃ T : Cut (localizedDiagram A p.primeCompl), T.f ⊤ ≠ ⊤

/-- The quotient of the last term by the incoming boundaries, as a module over the coefficient ring.
It is the last cohomology, since the next differential is zero. -/
abbrev topQuotient :=
  RestrictScalars K (MvPolynomial σ K) (Cochain A (Fintype.card σ) ⧸
    boundaries (M := fun i => Cochain A i) (d A) (Fintype.card σ))

/-- Cuts on localized coefficients give the local homotopy hypothesis on
cochains from §4, with no flatness assumption. -/
theorem contractsOffOrigin_of_localizedCuts [Finite P] (hc : LocalizedCuts A) :
    ContractsOffOrigin (C := fun i => Cochain A i) (d A) := by
  intro p _ hp
  obtain ⟨T, hT⟩ := hc p hp
  exact contractsThrough_of_localized_cut A p.primeCompl T hT _

/-- In a finite poset with top, assume a diagram of finite flat modules,
a vanishing outgoing differential in degree `card σ`, and a cut at every
prime away from the shift origin. Then the relative complex (5) is exact
below `card σ` and its top cohomology is finite over the coefficient ring. -/
theorem cochain_exact_and_finite_top [Finite P]
    (hfin : ∀ z, Module.Finite (MvPolynomial σ K) (A.obj z))
    (hflat : ∀ z, Module.Flat (MvPolynomial σ K) (A.obj z))
    (hn : d A (Fintype.card σ) = 0) (hc : LocalizedCuts A) :
    (∀ i < Fintype.card σ, LinearMap.ker (d A i) =
      boundaries (M := fun j => Cochain A j) (d A) i) ∧ Module.Finite K (topQuotient A) := by
  let := finite_cochain A hfin (Fintype.card σ)
  let V := Cochain A (Fintype.card σ)
  let : Module K V := Module.restrictScalars K (MvPolynomial σ K) V
  let : IsScalarTower K (MvPolynomial σ K) V := IsScalarTower.restrictScalars K _ V
  exact exact_and_finite_top_of_contractsOffOrigin (C := fun i => Cochain A i) (d A)
    (fun _ c => d_d A c) (fun i _ => flat_cochain A hflat i) hn
    (contractsOffOrigin_of_localizedCuts A hc)

end Diagram

section ChainLength

variable {ι : Type*} [Fintype ι]

/-- The type of set partitions of a finite type is finite. -/
theorem finite_setoid : Finite (Setoid ι) := by
  classical
  exact Finite.of_injective (fun r : Setoid ι => r.r)
    (by intro a b h; ext i j; exact iff_of_eq (congrFun (congrFun h i) j))

/-- A strict refinement strictly increases the number of blocks. -/
theorem blocks_lt_of_refinement {a b : Setoid ι} (h : a < b) :
    Nat.card (Quotient b) < Nat.card (Quotient a) := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_surjective_not_injective (Setoid.map_of_le h.le)
  · intro y
    induction y using Quotient.inductionOn with
    | _ i => exact ⟨Quotient.mk a i, rfl⟩
  · intro hi
    exact h.not_ge fun i j hij => Quotient.exact
      (hi (show Setoid.map_of_le h.le (Quotient.mk a i) =
        Setoid.map_of_le h.le (Quotient.mk a j) from Quotient.sound hij))

/-- With the external bound omitted, a strict list starting at `a`
and containing `n` further vertices has at least `n` more blocks at
its endpoint than at `a`. -/
theorem blocks_add_length_le {n : ℕ} {a b z : Setoid ι} (h : a ≤ b)
    (s : WeakChain (Setoid ι) n a z) (hs : (WeakChain.cons h s).Strict) :
    Nat.card (Quotient a) + n ≤ Nat.card (Quotient z) := by
  induction n generalizing a b with
  | zero =>
    cases s
    exact le_rfl
  | succ n ih =>
    cases s with
    | @cons _ _ x _ k t =>
      have hl := blocks_lt_of_refinement (lt_of_le_of_ne k hs.1)
      have hr := ih k t hs.2
      omega

/-- For `card σ + 1` inputs there are no strict chains contributing to
degree `card σ + 1`. The additional input is the one with shift zero. -/
theorem no_chains_above_top (hsize : Fintype.card ι = Fintype.card σ + 1) :
    IsEmpty (Coordinates (Setoid ι) (Fintype.card σ + 1)) := by
  classical
  have hι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  constructor
  rintro ⟨z, s, hs⟩
  cases s with
  | @cons _ _ x _ h t =>
    have hl := blocks_add_length_le h t hs.2
    have : Nonempty (Quotient x) := hι.map (Quotient.mk x)
    have hp := Fintype.card_pos (α := Quotient x)
    have hu := Fintype.card_quotient_le z
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hl
    omega

end ChainLength

section Partition

variable {ι : Type*} (A : Diagram (MvPolynomial σ K) (Setoid ι))

/-- The partition version of §5. The number of shifts is one less than
the number of inputs. The degree bound follows from strict refinement. -/
theorem partition_exact_and_finite_top [Fintype ι]
    (hsize : Fintype.card ι = Fintype.card σ + 1)
    (hfin : ∀ π, Module.Finite (MvPolynomial σ K) (A.obj π))
    (hflat : ∀ π, Module.Flat (MvPolynomial σ K) (A.obj π))
    (hc : LocalizedCuts A) :
    (∀ i < Fintype.card σ, LinearMap.ker (d A i) =
      boundaries (M := fun j => Cochain A j) (d A) i) ∧ Module.Finite K (topQuotient A) := by
  let := finite_setoid (ι := ι)
  exact cochain_exact_and_finite_top A hfin hflat
    (d_eq_zero_of_no_chains A (no_chains_above_top hsize)) hc

/-- The local isomorphism of §3. At a prime that contains none of the differences of the shifts of
the pairs separated by a refinement, the refinement map is an isomorphism. Pairs that stay in one
block give no condition. -/
def IsomorphismsOnSeparation (u : ι → MvPolynomial σ K) : Prop :=
  ∀ (p : Ideal (MvPolynomial σ K)) [p.IsPrime] (π τ : Setoid ι) (h : τ ≤ π),
    (∀ i j, π i j → ¬ τ i j → u i - u j ∉ p) →
      Function.Bijective (LocalizedModule.map p.primeCompl (A.res h))

omit [Fintype σ] in
/-- If one shift is zero and every variable is a shift, the local isomorphisms of §3 give a
contraction at every prime that omits some variable. It uses the partition that groups the inputs
whose shifts agree modulo the prime. -/
theorem localizedCuts_of_separation (u : ι → MvPolynomial σ K)
    (hz : ∃ i, u i = 0) (hx : ∀ j, ∃ i, u i = X j)
    (hiso : IsomorphismsOnSeparation A u) : LocalizedCuts A := by
  intro p _ hp
  let θ := Setoid.ker (fun i => Ideal.Quotient.mk p (u i))
  have hθ : θ ≠ ⊤ := by
    obtain ⟨j, hj⟩ := hp
    obtain ⟨a, ha⟩ := hx j
    obtain ⟨b, hb⟩ := hz
    intro ht
    have hab : θ a b := ht.symm ▸ (show (⊤ : Setoid ι) a b from trivial)
    change Ideal.Quotient.mk p (u a) = Ideal.Quotient.mk p (u b) at hab
    rw [ha, hb, map_zero, Ideal.Quotient.eq_zero_iff_mem] at hab
    exact hj hab
  have hc : InvertibleAt (localizedDiagram A p.primeCompl) θ := by
    intro π
    apply hiso p π (π ⊓ θ) inf_le_left
    intro i j hij hne hmem
    exact hne (Setoid.inf_iff_and.mpr ⟨hij, Ideal.Quotient.eq.mpr hmem⟩)
  exact ⟨singleCut _ θ hc, singleCut_moves_top _ θ hθ hc⟩

/-- Sections 4 and 5 of the note for a diagram of finite flat modules whose refinement maps satisfy
§3. The cohomology below the last degree is zero and the last cohomology is finite over `K`. One
input, with no shift variables, is allowed. -/
theorem partition_exact_and_finite_top_of_separation [Fintype ι]
    (hsize : Fintype.card ι = Fintype.card σ + 1)
    (hfin : ∀ π, Module.Finite (MvPolynomial σ K) (A.obj π))
    (hflat : ∀ π, Module.Flat (MvPolynomial σ K) (A.obj π))
    (u : ι → MvPolynomial σ K) (hz : ∃ i, u i = 0) (hx : ∀ j, ∃ i, u i = X j)
    (hiso : IsomorphismsOnSeparation A u) :
    (∀ i < Fintype.card σ, LinearMap.ker (d A i) =
      boundaries (M := fun j => Cochain A j) (d A) i) ∧ Module.Finite K (topQuotient A) :=
  partition_exact_and_finite_top A hsize hfin hflat
    (localizedCuts_of_separation A u hz hx hiso)

end Partition
end
end Dolega.Exact
