import StanleyConj.CompactSupportEuler
import StanleyConj.UnionBallotEquations

/-!
# Comparison with compactly supported singular cohomology

Two published inputs from Joyce §3.2 are isolated below. The line
calculation and induction on affine slices are proved separately.
The finite pivot sum uses the constructible-set convention of Definition 3.7.
-/

noncomputable section
open Finset CompactSupportEuler
open scoped Classical
namespace ComplexEuler

/-- Additivity for removing a finite closed subset of the affine line,
normalized by the value one on the whole line. -/
def LineAdditivity : Prop :=
  ∀ S : Set ℂ, S.Finite → euler ↥S + euler ↥(Sᶜ : Set ℂ) = 1

/-- **Cited theorem.** A finite subset of the complex line and its
complement have compactly supported Euler characteristics summing to one.

**Source.** Dominic Joyce, *Constructible functions on Artin stacks*,
[arXiv:math/0403305v7](https://arxiv.org/pdf/math/0403305v7#page=6),
§3.2, Definition 3.5 and Proposition 3.6(i),(v), p. 6. Checked the PDF
on 29 December 2026. Joyce states the properties without proof. Take
the separated finite type scheme to be the affine line and the closed
subscheme to be the reduced finite set. We use rational singular cohomology
with compact support in the analytic topology. -/
theorem joyce_0403305v7_prop_3_6_line : LineAdditivity := by
  sorry

variable {I : Type}

/-- Fibre weights of the coordinate projection in the analytic topology. -/
def weights (S : Set (I → ℂ)) (i : I) (z : ℂ) : ℤ :=
  euler ↥{y ∈ S | y i = z}

/-- Constructibility and composition for the projection to a line and
then to a point. The finite range bound may include zero. -/
def CoordinatePushforward (I : Type) : Prop :=
  ∀ (S : Set (I → ℂ)), Equations S → ∀ i : I, ∃ r : Finset ℤ,
    (∀ z, weights S i z ∈ r) ∧
    (∀ b ∈ r, {z | weights S i z = b}.Finite ∨ {z | weights S i z = b}ᶜ.Finite) ∧
    euler ↥S = ∑ b ∈ r, b * euler ↥{z | weights S i z = b}

/-- **Cited theorem.** The Euler pushforward of the constant function one
along a coordinate projection is constructible and its weighted integral
on the line computes the Euler characteristic of the source.

**Source.** Dominic Joyce, *Constructible functions on Artin stacks*,
[arXiv:math/0403305v7](https://arxiv.org/pdf/math/0403305v7#page=7),
§3.2, Definition 3.7, (2)–(3), and Theorem 3.8, p. 7. Checked the PDF
on 29 December 2026. Joyce refers to MacPherson for varieties and
describes the extension by stratification. Specialize to the reduced
affine zero locus of the equations, its coordinate morphism to the
affine line and the structure map to a point. These schemes are separated
of finite type. Fibres have the analytic subspace topology. The integer
weights embed in Joyce's rationals, and including zero in the range adds
a zero summand. On the affine line constructible sets are exactly finite
or cofinite sets since every proper closed subset is finite. -/
theorem joyce_0403305v7_thm_3_8_coordinate [Fintype I] :
    CoordinatePushforward I := by
  sorry

/-- The integral of `f` with respect to the compactly supported Euler
characteristic, computed from the level sets of `f`, equals `line f`, the
generic value plus the sum of the deviations. -/
theorem weighted_line (hL : LineAdditivity) (f : ℂ → ℤ) (r : Finset ℤ)
    (hr : ∀ z, f z ∈ r)
    (hc : ∀ b ∈ r, {z | f z = b}.Finite ∨ {z | f z = b}ᶜ.Finite) :
    (∑ b ∈ r, b * euler ↥{z | f z = b}) = line f := by
  obtain ⟨a,ha,h⟩ : ∃ a ∈ r, {z | f z = a}ᶜ.Finite := by
    by_contra! he
    apply (Set.infinite_univ (α := ℂ))
    refine (r.finite_toSet.biUnion (t := fun b => {z | f z = b})
      (fun b hb => (hc b hb).resolve_right (he b hb))).subset ?_
    intro z _
    exact Set.mem_biUnion (hr z) (show z ∈ {w | f w = f z} from rfl)
  let s := h.toFinset
  have hs (z : ℂ) : z ∈ s ↔ f z ≠ a := by simp [s]
  have fin (t : Finset ℂ) : euler ↥(t : Set ℂ) = (t.card : ℤ) := by
    rw [euler_finite, Nat.card_eq_fintype_card]
    simp
  have wt (b : ℤ) : euler ↥{z | f z = b} =
      (if b = a then 1 - (s.card : ℤ) else 0) + (#{z ∈ s | f z = b} : ℤ) := by
    by_cases hb : b = a
    · subst b
      have hempty : s.filter (fun z => f z = a) = ∅ := by ext; simp [hs]
      have hl := hL (s : Set ℂ) s.finite_toSet
      rw [fin, show (s : Set ℂ)ᶜ = {z | f z = a} by ext; simp [hs]] at hl
      rw [hempty]
      simp
      omega
    · have heq : {z | f z = b} = ↑(s.filter (fun z => f z = b)) := by
        ext z
        simp only [Set.mem_ofPred_eq,mem_coe,mem_filter,hs]
        exact ⟨fun hz => ⟨hz ▸ hb,hz⟩,And.right⟩
      rw [heq,fin]
      simp [hb]
  have hsum : ∑ b ∈ r, b * (#{z ∈ s | f z = b} : ℤ) = ∑ z ∈ s, f z := by
    rw [← sum_fiberwise_of_maps_to (s := s) (fun z _ => hr z) f]
    apply sum_congr rfl
    intro b _
    calc
      _ = ∑ _z ∈ s.filter (fun z => f z = b), b := by simp [mul_comm]
      _ = _ := sum_congr rfl fun _ hz => (mem_filter.mp hz).2.symm
  unfold line
  rw [generic_eq (f := f) (c := a) h, finsum_eq_sum_of_support_subset _ (s := s)
    (fun z hz => (hs z).2 (sub_ne_zero.mp hz))]
  simp only [wt, mul_add, sum_add_distrib, hsum, mul_ite, mul_zero, sum_ite_eq',
    ha, ↓reduceIte, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

variable [DecidableEq I]

/-- The slice in which only coordinates from l may vary. -/
def slice (S : Set (I → ℂ)) (l : List I) (x : I → ℂ) : Set (I → ℂ) :=
  {y ∈ S | ∀ j, j ∉ l → y j = x j}

/-- A coordinate fibre fixes one more coordinate. No repeated coordinate
is allowed in the integration order. -/
theorem slice_fiber (S : Set (I → ℂ)) (l : List I) (x : I → ℂ)
    (i : I) (hi : i ∉ l) (z : ℂ) :
    {y ∈ slice S (i :: l) x | y i = z} = slice S l (Function.update x i z) := by
  ext y
  constructor
  · rintro ⟨⟨hy,h⟩,hz⟩
    refine ⟨hy,fun j hj => ?_⟩
    by_cases he : j = i
    · simpa [he] using hz
    · rw [Function.update_of_ne he]
      exact h j (by simp [he,hj])
  · rintro ⟨hy,h⟩
    refine ⟨⟨hy,fun j hj => ?_⟩,by simpa using h i hi⟩
    simp only [List.mem_cons,not_or] at hj
    simpa [hj.1] using h j hj.2

variable [Fintype I] {S : Set (I → ℂ)}

omit [DecidableEq I] in
/-- Slicing adds only finitely many linear equations. -/
theorem Equations.slice_eqns (h : Equations S) (l : List I) (x : I → ℂ) :
    Equations (slice S l x) :=
  equations_and h (equations_all fun j =>
    equations_if (j ∉ l) (equations_eq (regular_proj j) (regular_const (x j))))

/-- The iterated line integral evaluates the compactly supported Euler
characteristic of the corresponding slice, given the two geometric inputs. -/
theorem foldr_slice (hL : LineAdditivity) (hP : CoordinatePushforward I)
    (h : Equations S) (l : List I) (hl : l.Nodup) (x : I → ℂ) :
    l.foldr push (fun v => if v ∈ S then 1 else 0) x = euler ↥(slice S l x) := by
  induction l generalizing x with
  | nil =>
    have hm (y : I → ℂ) : y ∈ slice S [] x ↔ y ∈ S ∧ y = x :=
      and_congr_right fun _ => ⟨fun h => funext fun j => h j (by simp),
        fun he j _ => congrFun he j⟩
    by_cases hx : x ∈ S
    · have he : slice S [] x = {x} := by
        ext y
        rw [hm]
        exact ⟨And.right, fun hy => ⟨(show y = x from hy).symm ▸ hx,hy⟩⟩
      rw [he,euler_finite]
      simp [hx]
    · have he : slice S [] x = ∅ := by
        ext y
        rw [hm]
        exact ⟨fun hy => (hx (hy.2 ▸ hy.1)).elim,fun hy => hy.elim⟩
      rw [he,euler_finite]
      simp [hx]
  | cons i l ih =>
    obtain ⟨hi,hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨r,hr,hc,he⟩ := hP _ (h.slice_eqns (i :: l) x) i
    rw [he, weighted_line hL _ r hr hc,List.foldr_cons]
    rw [push]
    apply congrArg line
    funext z
    rw [ih hl', weights, slice_fiber S l x i hi]

/-- Comparison for every affine algebraic set and every complete order
without repetitions, with both external facts as explicit hypotheses. -/
theorem chi_eq_euler_of_pushforward (hL : LineAdditivity) (hP : CoordinatePushforward I)
    (h : Equations S) (order : List I) (hn : order.Nodup) (ha : ∀ i, i ∈ order) :
    chi order S = euler ↥S := by
  have hs : slice S order.reverse 0 = S := by ext; simp [slice,ha]
  have he := foldr_slice hL hP h order.reverse (by simpa using hn) 0
  rw [hs,List.foldr_reverse] at he
  exact he

/-- The coordinate integral of an affine algebraic set is independent of
the complete order and equals its compactly supported Euler characteristic.
Uses the two cited Joyce inputs above. -/
theorem chi_eq_euler (h : Equations S) (order : List I) (hn : order.Nodup)
    (ha : ∀ i, i ∈ order) : chi order S = euler ↥S :=
  chi_eq_euler_of_pushforward joyce_0403305v7_prop_3_6_line
    joyce_0403305v7_thm_3_8_coordinate h order hn ha

end ComplexEuler

namespace UnionCorr.Horizontal.Ballot
open YoungDiagram

/-- Compactly supported Euler characteristic of the constructible ballot
locus, summed over its finite disjoint pivot strata as in Joyce, Definition
3.7. Each summand uses rational singular cochains on the analytic chart. -/
def compactSupportChi (μ ν lam : YoungDiagram) (n : ℕ) : ℤ :=
  ∑ᶠ A : Locus μ ν lam n, CompactSupportEuler.euler ↥(chart A)

/-- Comparison on all pivot strata, with no padding requirement. -/
theorem chiC_eq_compactSupportChi (μ ν lam : YoungDiagram) (n : ℕ) :
    chiC μ ν lam n = compactSupportChi μ ν lam n := by
  unfold chiC compactSupportChi
  apply finsum_congr
  intro A
  exact ComplexEuler.chi_eq_euler (chart_equations A) univ.toList
    (nodup_toList univ) (fun i => mem_toList.mpr (mem_univ i))

/-- Localization for the compactly supported cohomological value, using
the two published inputs in the chart comparison. -/
theorem compactSupportChi_eq_card_fixed (μ ν lam : YoungDiagram) (n : ℕ) :
    compactSupportChi μ ν lam n = (Nat.card (TorusFixed μ ν lam n) : ℤ) := by
  rw [← chiC_eq_compactSupportChi,chiC_eq_card_fixed]

/-- Under the usual padding bounds the Schur coefficient equals the
compactly supported Euler characteristic of the ballot strata. -/
theorem lrCoeff_eq_compactSupportChi (μ ν lam : YoungDiagram) {n : ℕ}
    (hl : lam.length ≤ n) (hv : ν.length ≤ n) :
    lrCoeff μ ν lam = (compactSupportChi μ ν lam n : ℚ) := by
  rw [← chiC_eq_compactSupportChi,lrCoeff_eq_chiC μ ν lam hl hv]

end UnionCorr.Horizontal.Ballot
