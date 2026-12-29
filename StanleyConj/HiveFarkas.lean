import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-!
# Finite rational Farkas' lemma and exact linear programming attainment

This module provides self-contained rational Fourier–Motzkin elimination over `ℚ` to prove:

* `Hive.farkas_inhomog`: inhomogeneous finite rational Farkas' lemma for linear systems
  `b i ≤ ∑ e, a i e * x e` over a finite variable type `α` and finite constraint type `ι`.
* `Hive.farkas_homog`: homogeneous Farkas' lemma (conic hull characterization of dual cones).
* `Hive.lp_max_exists`: exact attainment of the maximum of any linear functional on a nonempty
  bounded rational polytope over `ℚ`.
* `Hive.lex_max_exists`: sequential (lexicographic) maximization of a finite list of linear
  functionals on a nonempty bounded rational polytope, yielding an extreme point (corner) that
  also maximizes a prescribed primary objective (used for Buch's saturation proof and the
  KTW facet classification in Stages 5a–5b).
-/

noncomputable section

open Finset

namespace Hive

/-! ### Fourier–Motzkin elimination on `Fin n → ℚ` -/

/-- A linear inequality `c.2 ≤ ∑ j, c.1 j * x j` on `Fin n → ℚ`. -/
abbrev LinCon (n : ℕ) := (Fin n → ℚ) × ℚ

/-- A point `x : Fin n → ℚ` satisfies a list of linear inequalities. -/
def Satisfies {n : ℕ} (cs : List (LinCon n)) (x : Fin n → ℚ) : Prop :=
  ∀ c ∈ cs, c.2 ≤ ∑ j, c.1 j * x j

/-- A nonnegative certificate on a list `cs` of linear inequalities: weights `w i ≥ 0` on
`i : Fin cs.length` with zero weighted coefficient sum and strictly positive RHS sum. -/
def HasInfeasCert {n : ℕ} (cs : List (LinCon n)) : Prop :=
  ∃ w : Fin cs.length → ℚ,
    (∀ i, 0 ≤ w i) ∧
    (∀ j : Fin n, ∑ i : Fin cs.length, w i * (cs[i]).1 j = 0) ∧
    0 < ∑ i : Fin cs.length, w i * (cs[i]).2

/-- Soundness of an infeasibility certificate: if `HasInfeasCert cs`, no point satisfies `cs`. -/
private theorem not_satisfies_of_cert {n : ℕ} {cs : List (LinCon n)}
    (hcert : HasInfeasCert cs) (x : Fin n → ℚ) (hx : Satisfies cs x) : False := by
  rcases hcert with ⟨w, hw, hzero, hpos⟩
  have hle : ∑ i : Fin cs.length, w i * (cs[i]).2 ≤
      ∑ i : Fin cs.length, w i * ∑ j : Fin n, (cs[i]).1 j * x j :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx _ (List.getElem_mem _)) (hw i)
  have hrhs : ∑ i : Fin cs.length, w i * ∑ j : Fin n, (cs[i]).1 j * x j = 0 := by
    calc ∑ i : Fin cs.length, w i * ∑ j : Fin n, (cs[i]).1 j * x j
        = ∑ i : Fin cs.length, ∑ j : Fin n, (w i * (cs[i]).1 j) * x j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin n, (∑ i : Fin cs.length, w i * (cs[i]).1 j) * x j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
      _ = 0 := Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left (hzero j) _
  linarith

/-- One step of Fourier–Motzkin elimination removing coordinate `0` of `Fin (n + 1) → ℚ`. -/
private def fmStep {n : ℕ} (cs : List (LinCon (n + 1))) : List (LinCon n) :=
  let zeroPart := (cs.filter fun c => decide (c.1 0 = 0)).map fun c => (Fin.tail c.1, c.2)
  let posPart := cs.filter fun c => decide (0 < c.1 0)
  let negPart := cs.filter fun c => decide (c.1 0 < 0)
  let pairPart := posPart.flatMap fun p =>
    negPart.map fun q =>
      (fun j => (-q.1 0) * p.1 j.succ + p.1 0 * q.1 j.succ, (-q.1 0) * p.2 + p.1 0 * q.2)
  zeroPart ++ pairPart

/-- Forward direction of `fmStep`: projecting a feasible point yields a feasible point for
`fmStep cs`. -/
private theorem fmStep_of_satisfies {n : ℕ} {cs : List (LinCon (n + 1))} {x₀ : ℚ}
    {y : Fin n → ℚ} (h : Satisfies cs (Fin.cons x₀ y)) :
    Satisfies (fmStep cs) y := by
  intro c hc
  simp only [fmStep, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq,
    List.mem_flatMap] at hc
  rcases hc with ⟨d, ⟨hd, hd0⟩, rfl⟩ | ⟨p, ⟨hp, hp0⟩, q, ⟨hq, hq0⟩, rfl⟩
  · have hsat := h d hd
    rw [Fin.sum_univ_succ] at hsat
    simpa [hd0, Fin.tail] using hsat
  · have hsp := h p hp
    have hsq := h q hq
    rw [Fin.sum_univ_succ] at hsp hsq
    simp only [Fin.cons_zero, Fin.cons_succ] at hsp hsq
    have h1 : (-q.1 0) * p.2 ≤ (-q.1 0) * (p.1 0 * x₀ + ∑ j, p.1 j.succ * y j) :=
      mul_le_mul_of_nonneg_left hsp (by linarith)
    have h2 : p.1 0 * q.2 ≤ p.1 0 * (q.1 0 * x₀ + ∑ j, q.1 j.succ * y j) :=
      mul_le_mul_of_nonneg_left hsq hp0.le
    have hsum : ∑ j : Fin n, ((-q.1 0) * p.1 j.succ + p.1 0 * q.1 j.succ) * y j =
        (-q.1 0) * ∑ j : Fin n, p.1 j.succ * y j + p.1 0 * ∑ j : Fin n, q.1 j.succ * y j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith

/-- Backward direction of `fmStep`: any point satisfying `fmStep cs` lifts to `Fin (n + 1) → ℚ`. -/
private theorem exists_cons_of_fmStep {n : ℕ} {cs : List (LinCon (n + 1))} {y : Fin n → ℚ}
    (h : Satisfies (fmStep cs) y) :
    ∃ x₀ : ℚ, Satisfies cs (Fin.cons x₀ y) := by
  let posL := cs.filter fun c => decide (0 < c.1 0)
  let negL := cs.filter fun c => decide (c.1 0 < 0)
  let lbound (c : LinCon (n + 1)) : ℚ := (c.2 - ∑ j, c.1 j.succ * y j) / c.1 0
  have hpair : ∀ p ∈ posL, ∀ q ∈ negL, lbound p ≤ lbound q := by
    intro p hp q hq
    have hp' : p ∈ cs ∧ 0 < p.1 0 := by simpa [posL] using hp
    have hq' : q ∈ cs ∧ q.1 0 < 0 := by simpa [negL] using hq
    have hmem : (fun j : Fin n => (-q.1 0) * p.1 j.succ + p.1 0 * q.1 j.succ,
        (-q.1 0) * p.2 + p.1 0 * q.2) ∈ fmStep cs := by
      simp only [fmStep, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      exact Or.inr ⟨p, hp', q, hq', rfl⟩
    have hsat := h _ hmem
    have hsum : ∑ j : Fin n, ((-q.1 0) * p.1 j.succ + p.1 0 * q.1 j.succ) * y j =
        (-q.1 0) * ∑ j : Fin n, p.1 j.succ * y j + p.1 0 * ∑ j : Fin n, q.1 j.succ * y j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum] at hsat
    have hp_pos : 0 < p.1 0 := hp'.2
    have hq_neg : q.1 0 < 0 := hq'.2
    have hmul : (p.2 - ∑ j, p.1 j.succ * y j) * (-q.1 0) ≤
        (q.2 - ∑ j, q.1 j.succ * y j) * (-p.1 0) := by linarith
    -- Divide by `p.1 0 * (-q.1 0) > 0`
    have hden : 0 < p.1 0 * (-q.1 0) := mul_pos hp_pos (by linarith)
    have hle : lbound p - lbound q ≤ 0 := by
      have hdiff : lbound p - lbound q =
          ((p.2 - ∑ j, p.1 j.succ * y j) * (-q.1 0) -
           (q.2 - ∑ j, q.1 j.succ * y j) * (-p.1 0)) / (p.1 0 * (-q.1 0)) := by
        dsimp [lbound]
        have hpne : p.1 0 ≠ 0 := ne_of_gt hp_pos
        have hqne : q.1 0 ≠ 0 := ne_of_lt hq_neg
        field_simp
        ring
      rw [hdiff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
    linarith
  -- Choose `x₀`
  have hx₀ : ∃ x₀ : ℚ, (∀ p ∈ posL, lbound p ≤ x₀) ∧ (∀ q ∈ negL, x₀ ≤ lbound q) := by
    by_cases hpos : posL.toFinset.Nonempty
    · refine ⟨(posL.toFinset.image lbound).max' (hpos.image lbound), ?_, ?_⟩
      · intro p hp
        exact Finset.le_max' _ _ (Finset.mem_image_of_mem lbound (List.mem_toFinset.mpr hp))
      · intro q hq
        refine Finset.max'_le _ _ _ fun v hv => ?_
        rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
        exact hpair p (List.mem_toFinset.mp hp) q hq
    · by_cases hneg : negL.toFinset.Nonempty
      · refine ⟨(negL.toFinset.image lbound).min' (hneg.image lbound), ?_, ?_⟩
        · intro p hp
          exact False.elim (hpos ⟨p, List.mem_toFinset.mpr hp⟩)
        · intro q hq
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem lbound (List.mem_toFinset.mpr hq))
      · refine ⟨0, ?_, ?_⟩
        · intro p hp; exact False.elim (hpos ⟨p, List.mem_toFinset.mpr hp⟩)
        · intro q hq; exact False.elim (hneg ⟨q, List.mem_toFinset.mpr hq⟩)
  rcases hx₀ with ⟨x₀, hxpos, hxneg⟩
  refine ⟨x₀, fun c hc => ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rcases lt_trichotomy (c.1 0) 0 with hlt | heq | hgt
  · have hq : c ∈ negL := by simp [negL, hc, hlt]
    have hle := hxneg c hq
    dsimp [lbound] at hle
    have h1 := mul_le_mul_of_nonpos_left hle hlt.le
    rw [mul_div_cancel₀ _ (ne_of_lt hlt)] at h1
    linarith
  · have hmem : (Fin.tail c.1, c.2) ∈ fmStep cs := by
      simp only [fmStep, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact Or.inl ⟨c, ⟨hc, heq⟩, rfl⟩
    have hsat := h _ hmem
    simpa [heq, Fin.tail] using hsat
  · have hp : c ∈ posL := by simp [posL, hc, hgt]
    have hle := hxpos c hp
    dsimp [lbound] at hle
    have h1 := mul_le_mul_of_nonneg_left hle hgt.le
    rw [mul_div_cancel₀ _ (ne_of_gt hgt)] at h1
    linarith

/-- Pulling back a nonnegative combination of `fmStep cs` to a nonnegative combination of `cs`. -/
private theorem fmStep_cert_lift {n : ℕ} {cs : List (LinCon (n + 1))}
    (hcert : HasInfeasCert (fmStep cs)) : HasInfeasCert cs := by
  -- Express every element of `fmStep cs` as a nonnegative combination of `cs` with zero `0`-coeff
  have hrep : ∀ d ∈ fmStep cs, ∃ u : Fin cs.length → ℚ,
      (∀ i, 0 ≤ u i) ∧
      (∑ i, u i * (cs[i]).1 0 = 0) ∧
      (∀ j : Fin n, ∑ i, u i * (cs[i]).1 j.succ = d.1 j) ∧
      (∑ i, u i * (cs[i]).2 = d.2) := by
    intro d hd
    simp only [fmStep, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq,
      List.mem_flatMap] at hd
    rcases hd with ⟨c, ⟨hc, hc0⟩, rfl⟩ | ⟨p, ⟨hp, hp0⟩, q, ⟨hq, hq0⟩, rfl⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem.mp hc
      refine ⟨fun k => if k = ⟨i, hi.1⟩ then 1 else 0,
        fun k => by dsimp; split_ifs <;> norm_num, ?_, ?_, ?_⟩
      · simp [hi.2, hc0]
      · intro j; simp [hi.2, Fin.tail]
      · simp [hi.2]
    · obtain ⟨ip, hip⟩ := List.mem_iff_getElem.mp hp
      obtain ⟨iq, hiq⟩ := List.mem_iff_getElem.mp hq
      let fp : Fin cs.length := ⟨ip, hip.1⟩
      let fq : Fin cs.length := ⟨iq, hiq.1⟩
      refine ⟨fun k => (if k = fp then -q.1 0 else 0) + (if k = fq then p.1 0 else 0),
        fun k => add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith), ?_, ?_, ?_⟩
      · simp [add_mul, Finset.sum_add_distrib, fp, fq, hip.2, hiq.2]
        ring
      · intro j
        simp [add_mul, Finset.sum_add_distrib, fp, fq, hip.2, hiq.2]
      · simp [add_mul, Finset.sum_add_distrib, fp, fq, hip.2, hiq.2]
  rcases hcert with ⟨w, hw, hzero, hpos⟩
  choose u hu_nn hu0 hu_succ hu_rhs using fun k : Fin (fmStep cs).length =>
    hrep ((fmStep cs)[k]) (List.getElem_mem _)
  refine ⟨fun i => ∑ k : Fin (fmStep cs).length, w k * u k i,
    fun i => Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (hu_nn k i), ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ (fun j' => ?_) j
    · calc ∑ i : Fin cs.length, (∑ k, w k * u k i) * (cs[i]).1 0
          = ∑ k, w k * ∑ i, u k i * (cs[i]).1 0 := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
        _ = 0 := Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (hu0 k)
    · calc ∑ i : Fin cs.length, (∑ k, w k * u k i) * (cs[i]).1 j'.succ
          = ∑ k, w k * ∑ i, u k i * (cs[i]).1 j'.succ := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
        _ = ∑ k, w k * ((fmStep cs)[k]).1 j' := by
            exact Finset.sum_congr rfl fun k _ => by rw [hu_succ]
        _ = 0 := hzero j'
  · calc 0 < ∑ k, w k * ((fmStep cs)[k]).2 := hpos
      _ = ∑ k, w k * ∑ i, u k i * (cs[i]).2 := by
          exact Finset.sum_congr rfl fun k _ => by rw [hu_rhs]
      _ = ∑ i, (∑ k, w k * u k i) * (cs[i]).2 := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          rw [Finset.sum_comm]

/-- List-based inhomogeneous Farkas' lemma on `Fin n → ℚ` by induction on `n`. -/
private theorem farkas_list : ∀ {n : ℕ} (cs : List (LinCon n)),
    (∃ x : Fin n → ℚ, Satisfies cs x) ∨ HasInfeasCert cs
  | 0, cs => by
    by_cases h : ∀ c ∈ cs, c.2 ≤ 0
    · exact Or.inl ⟨Fin.elim0, fun c hc => by simpa using h c hc⟩
    · push Not at h
      rcases h with ⟨c, hc, hpos⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem.mp hc
      refine Or.inr ⟨fun k => if k = ⟨i, hi.1⟩ then 1 else 0,
        fun k => by dsimp; split_ifs <;> norm_num, fun j => j.elim0, ?_⟩
      simpa [hi.2] using hpos
  | n + 1, cs => by
    rcases farkas_list (fmStep cs) with ⟨y, hy⟩ | hcert
    · obtain ⟨x₀, hx⟩ := exists_cons_of_fmStep hy
      exact Or.inl ⟨Fin.cons x₀ y, hx⟩
    · exact Or.inr (fmStep_cert_lift hcert)

/-! ### Public Farkas' lemmas over arbitrary finite types -/

/-- **Inhomogeneous finite rational Farkas' lemma.** A finite system of rational linear
inequalities `b i ≤ ∑ e, a i e * x e` has a solution `x : α → ℚ` if and only if every
nonnegative dual vector `w : ι → ℚ` annihilating all columns `∑ i, w i * a i e = 0` satisfies
`∑ i, w i * b i ≤ 0`. -/
theorem farkas_inhomog {α ι : Type*} [Fintype α] [Fintype ι]
    (a : ι → α → ℚ) (b : ι → ℚ) :
    (∃ x : α → ℚ, ∀ i : ι, b i ≤ ∑ e : α, a i e * x e) ↔
      ∀ w : ι → ℚ, (∀ i, 0 ≤ w i) → (∀ e : α, ∑ i : ι, w i * a i e = 0) →
        ∑ i : ι, w i * b i ≤ 0 := by
  constructor
  · rintro ⟨x, hx⟩ w hw hzero
    have hle : ∑ i : ι, w i * b i ≤ ∑ i : ι, w i * ∑ e : α, a i e * x e :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hw i)
    have hrhs : ∑ i : ι, w i * ∑ e : α, a i e * x e = 0 := by
      calc ∑ i : ι, w i * ∑ e : α, a i e * x e
          = ∑ e : α, (∑ i : ι, w i * a i e) * x e := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
        _ = 0 := by simp [hzero]
    linarith
  · intro hdual
    let eα := Fintype.equivFin α
    let eι := Fintype.equivFin ι
    let cs : List (LinCon (Fintype.card α)) :=
      List.ofFn fun k : Fin (Fintype.card ι) => (fun j => a (eι.symm k) (eα.symm j), b (eι.symm k))
    rcases farkas_list cs with ⟨y, hy⟩ | hcert
    · refine ⟨fun e => y (eα e), fun i => ?_⟩
      have hmem : (fun j => a i (eα.symm j), b i) ∈ cs := by
        refine List.mem_ofFn.mpr ⟨eι i, ?_⟩
        simp
      have hsat := hy _ hmem
      have hsum : ∑ j : Fin (Fintype.card α), a i (eα.symm j) * y j =
          ∑ e : α, a i e * y (eα e) :=
        Fintype.sum_equiv eα.symm _ _ fun j => by simp
      linarith
    · exfalso
      rcases hcert with ⟨w, hw, hzero, hpos⟩
      have hlen : cs.length = Fintype.card ι := List.length_ofFn
      let w' : ι → ℚ := fun i => w (Fin.cast hlen.symm (eι i))
      have hw' : ∀ i, 0 ≤ w' i := fun i => hw _
      have hzero' : ∀ e : α, ∑ i : ι, w' i * a i e = 0 := by
        intro e
        have heq : ∑ i : ι, w' i * a i e =
            ∑ k : Fin cs.length, w k * (cs[k]).1 (eα e) := by
          refine Fintype.sum_equiv (eι.trans (finCongr hlen.symm)) _ _ fun i => ?_
          simp [w', cs]
        rw [heq, hzero (eα e)]
      have hpos' : 0 < ∑ i : ι, w' i * b i := by
        have heq : ∑ i : ι, w' i * b i = ∑ k : Fin cs.length, w k * (cs[k]).2 := by
          refine Fintype.sum_equiv (eι.trans (finCongr hlen.symm)) _ _ fun i => ?_
          simp [w', cs]
        rw [heq]
        exact hpos
      linarith [hdual w' hw' hzero']

/-- **Homogeneous finite rational Farkas' lemma.** A linear functional `c` is nonnegative on the
polyhedral cone `{x : α → ℚ | ∀ i, 0 ≤ ∑ e, a i e * x e}` if and only if `c` is a nonnegative
rational linear combination of the `a i`. -/
theorem farkas_homog {α ι : Type*} [Fintype α] [Fintype ι]
    (a : ι → α → ℚ) (c : α → ℚ) :
    (∀ x : α → ℚ, (∀ i : ι, 0 ≤ ∑ e : α, a i e * x e) → 0 ≤ ∑ e : α, c e * x e) ↔
      ∃ w : ι → ℚ, (∀ i, 0 ≤ w i) ∧ ∀ e : α, c e = ∑ i : ι, w i * a i e := by
  constructor
  · intro hcone
    let a' : Option ι → α → ℚ := fun o => Option.elim o (fun e => -c e) a
    let b' : Option ι → ℚ := fun o => Option.elim o 1 (fun _ => 0)
    have hno : ¬ ∃ x : α → ℚ, ∀ o : Option ι, b' o ≤ ∑ e : α, a' o e * x e := by
      rintro ⟨x, hx⟩
      have ha : ∀ i : ι, 0 ≤ ∑ e : α, a i e * x e := fun i => hx (some i)
      have hc := hcone x ha
      have hneg : 1 ≤ ∑ e : α, (-c e) * x e := hx none
      have hsum : ∑ e : α, (-c e) * x e = -(∑ e : α, c e * x e) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun e _ => by ring
      linarith
    rw [farkas_inhomog] at hno
    push Not at hno
    rcases hno with ⟨w, hw, hzero, hpos⟩
    have ht : 0 < w none := by
      have hb : ∑ o : Option ι, w o * b' o = w none := by
        rw [Fintype.sum_option]
        simp [b']
      linarith
    refine ⟨fun i => w (some i) / w none, fun i => div_nonneg (hw (some i)) ht.le, fun e => ?_⟩
    have hz := hzero e
    rw [Fintype.sum_option] at hz
    simp only [a', Option.elim_none, Option.elim_some] at hz
    have hsum : ∑ i : ι, w (some i) / w none * a i e =
        (∑ i : ι, w (some i) * a i e) / w none := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    have hne : w none ≠ 0 := ne_of_gt ht
    field_simp
    linarith
  · rintro ⟨w, hw, hc⟩ x hx
    calc 0 ≤ ∑ i : ι, w i * ∑ e : α, a i e * x e :=
          Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hx i)
      _ = ∑ e : α, (∑ i : ι, w i * a i e) * x e := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
      _ = ∑ e : α, c e * x e := Finset.sum_congr rfl fun e _ => by rw [← hc e]

/-! ### Exact rational LP maximization and lexicographic extreme-point selection -/

/-- Eliminate the first `k` coordinates of `Fin (k + 1) → ℚ` by `k` steps of `fmStep`, leaving
the final coordinate `z = x (Fin.last k)`. -/
private def fmElimAll : ∀ {k : ℕ}, List (LinCon (k + 1)) → List (LinCon 1)
  | 0, cs => cs
  | _ + 1, cs => fmElimAll (fmStep cs)

private theorem fmElimAll_iff : ∀ {k : ℕ} (cs : List (LinCon (k + 1))) (z : ℚ),
    (∃ y : Fin k → ℚ, Satisfies cs (Fin.snoc (α := fun _ => ℚ) y z)) ↔
      Satisfies (fmElimAll cs) ![z]
  | 0, cs, z => by
    constructor
    · rintro ⟨y, hy⟩
      have heq : Fin.snoc (α := fun _ => ℚ) y z = ![z] := by
        ext i; fin_cases i
        exact Fin.snoc_last (α := fun _ => ℚ) z y
      rwa [← heq]
    · intro hz
      refine ⟨Fin.elim0, ?_⟩
      have heq : Fin.snoc (α := fun _ => ℚ) Fin.elim0 z = ![z] := by
        ext i; fin_cases i
        exact Fin.snoc_last (α := fun _ => ℚ) z Fin.elim0
      rwa [heq]
  | k + 1, cs, z => by
    rw [fmElimAll, ← fmElimAll_iff (fmStep cs) z]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨Fin.tail y, ?_⟩
      have hcons : Fin.cons (y 0) (Fin.snoc (α := fun _ => ℚ) (Fin.tail y) z) =
          Fin.snoc (α := fun _ => ℚ) y z := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [Fin.snoc]
        · refine Fin.lastCases ?_ (fun l => ?_) j
          · change Fin.snoc (α := fun _ => ℚ) (Fin.tail y) z (Fin.last k) =
              Fin.snoc (α := fun _ => ℚ) y z (Fin.last (k + 1))
            rw [Fin.snoc_last, Fin.snoc_last]
          · change Fin.snoc (α := fun _ => ℚ) (Fin.tail y) z l.castSucc =
              Fin.snoc (α := fun _ => ℚ) y z l.succ.castSucc
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            rfl
      exact fmStep_of_satisfies (hcons.symm ▸ hy)
    · rintro ⟨y', hy'⟩
      obtain ⟨x₀, hx₀⟩ := exists_cons_of_fmStep hy'
      refine ⟨Fin.cons x₀ y', ?_⟩
      have hcons : Fin.snoc (α := fun _ => ℚ) (Fin.cons x₀ y') z =
          Fin.cons x₀ (Fin.snoc (α := fun _ => ℚ) y' z) := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [Fin.snoc]
        · refine Fin.lastCases ?_ (fun l => ?_) j
          · change Fin.snoc (α := fun _ => ℚ) (Fin.cons x₀ y') z (Fin.last (k + 1)) =
              Fin.snoc (α := fun _ => ℚ) y' z (Fin.last k)
            rw [Fin.snoc_last, Fin.snoc_last]
          · change Fin.snoc (α := fun _ => ℚ) (Fin.cons x₀ y') z l.succ.castSucc =
              Fin.snoc (α := fun _ => ℚ) y' z l.castSucc
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            simp
      rwa [hcons]

/-- A nonempty bounded-above 1D rational inequality system attains its maximum over `ℚ`. -/
private theorem max_exists_1d (cs : List (LinCon 1))
    (hne : ∃ z : ℚ, Satisfies cs ![z])
    (hbdd : ∃ U : ℚ, ∀ z : ℚ, Satisfies cs ![z] → z ≤ U) :
    ∃ zStar : ℚ, Satisfies cs ![zStar] ∧ ∀ z : ℚ, Satisfies cs ![z] → z ≤ zStar := by
  rcases hne with ⟨z₀, hz₀⟩
  rcases hbdd with ⟨U, hU⟩
  let negL := cs.filter fun c => decide (c.1 0 < 0)
  have hneg_ne : negL.toFinset.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hnoneg : ∀ c ∈ cs, 0 ≤ c.1 0 := by
      intro c hc
      by_contra hlt
      push Not at hlt
      have hmem : c ∈ negL.toFinset := List.mem_toFinset.mpr (by simp [negL, hc, hlt])
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
    let z₁ := max z₀ (U + 1)
    have hz₁ : Satisfies cs ![z₁] := by
      intro c hc
      have h0 := hz₀ c hc
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at h0 ⊢
      have hle : c.1 0 * z₀ ≤ c.1 0 * z₁ :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (hnoneg c hc)
      linarith
    have := hU z₁ hz₁
    linarith [le_max_right z₀ (U + 1)]
  let ubound (c : LinCon 1) : ℚ := c.2 / c.1 0
  let zStar := (negL.toFinset.image ubound).min' (hneg_ne.image ubound)
  have hz₀_le : z₀ ≤ zStar := by
    refine Finset.le_min' _ _ _ fun v hv => ?_
    rcases Finset.mem_image.mp hv with ⟨c, hc, rfl⟩
    have hc' : c ∈ cs ∧ c.1 0 < 0 := by simpa [negL] using List.mem_toFinset.mp hc
    have h0 := hz₀ c hc'.1
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at h0
    dsimp [ubound]
    rw [le_div_iff_of_neg hc'.2]
    linarith
  refine ⟨zStar, ?_, ?_⟩
  · intro c hc
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
    rcases lt_trichotomy (c.1 0) 0 with hlt | heq | hgt
    · have hmem : c ∈ negL.toFinset := List.mem_toFinset.mpr (by simp [negL, hc, hlt])
      have hle : zStar ≤ c.2 / c.1 0 := Finset.min'_le _ _ (Finset.mem_image_of_mem ubound hmem)
      have h1 := mul_le_mul_of_nonpos_left hle hlt.le
      rw [mul_div_cancel₀ _ (ne_of_lt hlt)] at h1
      linarith
    · have h0 := hz₀ c hc
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero, heq, zero_mul] at h0 ⊢
      exact h0
    · have h0 := hz₀ c hc
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at h0
      have h1 := mul_le_mul_of_nonneg_left hz₀_le hgt.le
      linarith
  · intro z hz
    refine Finset.le_min' _ _ _ fun v hv => ?_
    rcases Finset.mem_image.mp hv with ⟨c, hc, rfl⟩
    have hc' : c ∈ cs ∧ c.1 0 < 0 := by simpa [negL] using List.mem_toFinset.mp hc
    have h0 := hz c hc'.1
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at h0
    dsimp [ubound]
    rw [le_div_iff_of_neg hc'.2]
    linarith

/-- **Exact rational LP attainment.** Any linear functional `c` bounded above on a nonempty
rational polyhedron `{x : α → ℚ | ∀ i, b i ≤ ∑ e, a i e * x e}` attains its maximum at some
rational point `xStar` of the polyhedron. -/
theorem lp_max_exists {α ι : Type*} [Fintype α] [Fintype ι]
    (a : ι → α → ℚ) (b : ι → ℚ) (c : α → ℚ)
    (hne : ∃ x : α → ℚ, ∀ i : ι, b i ≤ ∑ e : α, a i e * x e)
    (hbdd : ∃ U : ℚ, ∀ x : α → ℚ, (∀ i : ι, b i ≤ ∑ e : α, a i e * x e) →
      ∑ e : α, c e * x e ≤ U) :
    ∃ xStar : α → ℚ, (∀ i : ι, b i ≤ ∑ e : α, a i e * xStar e) ∧
      ∀ x : α → ℚ, (∀ i : ι, b i ≤ ∑ e : α, a i e * x e) →
        ∑ e : α, c e * x e ≤ ∑ e : α, c e * xStar e := by
  let eα := Fintype.equivFin α
  let eι := Fintype.equivFin ι
  let n := Fintype.card α
  let origCs : List (LinCon (n + 1)) :=
    List.ofFn fun k : Fin (Fintype.card ι) =>
      (Fin.snoc (α := fun _ => ℚ) (fun j => a (eι.symm k) (eα.symm j)) 0, b (eι.symm k))
  let objLo : LinCon (n + 1) := (Fin.snoc (α := fun _ => ℚ) (fun j => c (eα.symm j)) (-1), 0)
  let objHi : LinCon (n + 1) := (Fin.snoc (α := fun _ => ℚ) (fun j => -c (eα.symm j)) 1, 0)
  let allCs : List (LinCon (n + 1)) := objLo :: objHi :: origCs
  have hsat_iff : ∀ (y : Fin n → ℚ) (z : ℚ),
      Satisfies allCs (Fin.snoc (α := fun _ => ℚ) y z) ↔
        (∀ i : ι, b i ≤ ∑ e : α, a i e * y (eα e)) ∧ z = ∑ e : α, c e * y (eα e) := by
    intro y z
    have hsum_snoc : ∀ (v : Fin n → ℚ) (s : ℚ),
        ∑ j : Fin (n + 1), Fin.snoc (α := fun _ => ℚ) v s j *
            Fin.snoc (α := fun _ => ℚ) y z j =
          (∑ j : Fin n, v j * y j) + s * z := by
      intro v s
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc]
    have hsum_c : ∑ j : Fin n, c (eα.symm j) * y j = ∑ e : α, c e * y (eα e) :=
      Fintype.sum_equiv eα.symm _ _ fun j => by simp
    have hsum_nc : ∑ j : Fin n, (-c (eα.symm j)) * y j = -(∑ e : α, c e * y (eα e)) := by
      rw [← hsum_c, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    constructor
    · intro hs
      have hlo := hs objLo (by simp [allCs])
      have hhi := hs objHi (by simp [allCs])
      rw [hsum_snoc, hsum_c] at hlo
      rw [hsum_snoc, hsum_nc] at hhi
      refine ⟨fun i => ?_, by linarith⟩
      have hmem : (Fin.snoc (α := fun _ => ℚ) (fun j => a i (eα.symm j)) 0, b i) ∈ allCs := by
        simp only [allCs, List.mem_cons]
        right; right
        refine List.mem_ofFn.mpr ⟨eι i, ?_⟩
        simp only [Equiv.symm_apply_apply]
        rfl
      have hi := hs _ hmem
      rw [hsum_snoc] at hi
      have hsum_a : ∑ j : Fin n, a i (eα.symm j) * y j = ∑ e : α, a i e * y (eα e) :=
        Fintype.sum_equiv eα.symm _ _ fun j => by simp
      linarith
    · rintro ⟨ha, hz⟩ d hd
      simp only [allCs, List.mem_cons] at hd
      rcases hd with rfl | rfl | hd'
      · rw [hsum_snoc, hsum_c]; dsimp [objLo]; linarith
      · rw [hsum_snoc, hsum_nc]; dsimp [objHi]; linarith
      · rcases List.mem_ofFn.mp hd' with ⟨k, rfl⟩
        rw [hsum_snoc]
        have hsum_a : ∑ j : Fin n, a (eι.symm k) (eα.symm j) * y j =
            ∑ e : α, a (eι.symm k) e * y (eα e) :=
          Fintype.sum_equiv eα.symm _ _ fun j => by simp
        linarith [ha (eι.symm k)]
  have hne1 : ∃ z : ℚ, Satisfies (fmElimAll allCs) ![z] := by
    rcases hne with ⟨x, hx⟩
    refine ⟨∑ e, c e * x e, (fmElimAll_iff allCs _).mp ⟨fun j => x (eα.symm j), ?_⟩⟩
    exact (hsat_iff _ _).mpr ⟨fun i => by simpa using hx i, by simp⟩
  have hbdd1 : ∃ U : ℚ, ∀ z : ℚ, Satisfies (fmElimAll allCs) ![z] → z ≤ U := by
    rcases hbdd with ⟨U, hU⟩
    refine ⟨U, fun z hz => ?_⟩
    obtain ⟨y, hy⟩ := (fmElimAll_iff allCs z).mpr hz
    rcases (hsat_iff y z).mp hy with ⟨ha, rfl⟩
    exact hU (fun e => y (eα e)) ha
  obtain ⟨zStar, hzSat, hzMax⟩ := max_exists_1d (fmElimAll allCs) hne1 hbdd1
  obtain ⟨yStar, hyStar⟩ := (fmElimAll_iff allCs zStar).mpr hzSat
  rcases (hsat_iff yStar zStar).mp hyStar with ⟨haStar, hzEq⟩
  refine ⟨fun e => yStar (eα e), haStar, fun x hx => ?_⟩
  rw [← hzEq]
  refine hzMax (∑ e, c e * x e) ((fmElimAll_iff allCs _).mp ⟨fun j => x (eα.symm j), ?_⟩)
  exact (hsat_iff _ _).mpr ⟨fun i => by simpa using hx i, by simp⟩

/-- **Lexicographic maximization on a bounded rational polytope.**
Given a nonempty bounded rational polytope `P = {x : α → ℚ | ∀ i, b i ≤ ∑ e, a i e * x e}` and
a primary linear objective `c : α → ℚ`, there exists `xStar ∈ P` such that:
1. `xStar` maximizes `c` on `P`;
2. `xStar` is an extreme point (corner) of `P`: if `x₁, x₂ ∈ P` satisfy `∀ e, 2 * xStar e = x₁ e + x₂ e`,
   then `x₁ = xStar` and `x₂ = xStar`.

This avoids choosing a generic positive weight vector in Buch's saturation proof: maximizing
`∑_{v ∈ Inner n} h v` first and tie-breaking lexicographically on all coordinates yields a hive
with no increasable subset that is simultaneously an extreme point of its fiber polytope. -/
theorem lex_max_corner_exists.{u, v} {α : Type u} {ι : Type v}
    [Fintype α] [Fintype ι] [DecidableEq α]
    (a : ι → α → ℚ) (b : ι → ℚ) (c : α → ℚ)
    (hne : ∃ x : α → ℚ, ∀ i : ι, b i ≤ ∑ e : α, a i e * x e)
    (hbdd : ∃ L U : ℚ, ∀ x : α → ℚ, (∀ i : ι, b i ≤ ∑ e : α, a i e * x e) →
      ∀ e : α, L ≤ x e ∧ x e ≤ U) :
    ∃ xStar : α → ℚ,
      (∀ i : ι, b i ≤ ∑ e : α, a i e * xStar e) ∧
      (∀ x : α → ℚ, (∀ i : ι, b i ≤ ∑ e : α, a i e * x e) →
        ∑ e : α, c e * x e ≤ ∑ e : α, c e * xStar e) ∧
      (∀ x₁ x₂ : α → ℚ,
        (∀ i : ι, b i ≤ ∑ e : α, a i e * x₁ e) →
        (∀ i : ι, b i ≤ ∑ e : α, a i e * x₂ e) →
        (∀ e : α, 2 * xStar e = x₁ e + x₂ e) →
        x₁ = xStar ∧ x₂ = xStar) := by
  have haux : ∀ (fs : List (α → ℚ)) {κ : Type v} [Fintype κ]
      (a' : κ → α → ℚ) (b' : κ → ℚ),
      (∃ x : α → ℚ, ∀ i : κ, b' i ≤ ∑ e : α, a' i e * x e) →
      (∃ L U : ℚ, ∀ x : α → ℚ, (∀ i : κ, b' i ≤ ∑ e : α, a' i e * x e) →
        ∀ e : α, L ≤ x e ∧ x e ≤ U) →
      ∃ xStar : α → ℚ,
        (∀ i : κ, b' i ≤ ∑ e : α, a' i e * xStar e) ∧
        ∀ x : α → ℚ, (∀ i : κ, b' i ≤ ∑ e : α, a' i e * x e) →
          (∀ f ∈ fs, ∑ e, f e * x e = ∑ e, f e * xStar e) ∨
          (∃ (k : ℕ) (hk : k < fs.length),
            (∀ j : ℕ, (hj : j < k) →
              ∑ e, fs[j] e * x e = ∑ e, fs[j] e * xStar e) ∧
            ∑ e, fs[k] e * x e < ∑ e, fs[k] e * xStar e) := by
    intro fs
    induction fs with
    | nil =>
      intro κ _ a' b' ⟨x₀, hx₀⟩ _
      exact ⟨x₀, hx₀, fun _ _ => Or.inl (by simp)⟩
    | cons f rest ih =>
      intro κ _ a' b' hne' hbdd'
      rcases hbdd' with ⟨L, U, hLU⟩
      have hfbdd : ∃ M : ℚ, ∀ x : α → ℚ, (∀ i : κ, b' i ≤ ∑ e : α, a' i e * x e) →
          ∑ e : α, f e * x e ≤ M := by
        refine ⟨∑ e : α, |f e| * max |L| |U|, fun x hx => Finset.sum_le_sum fun e _ => ?_⟩
        have hxe := hLU x hx e
        have habs : |x e| ≤ max |L| |U| := abs_le.mpr
          ⟨by linarith [neg_abs_le L, le_max_left |L| |U|],
           by linarith [le_abs_self U, le_max_right |L| |U|]⟩
        calc f e * x e ≤ |f e * x e| := le_abs_self _
          _ = |f e| * |x e| := abs_mul _ _
          _ ≤ |f e| * max |L| |U| := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      obtain ⟨x₀, hx₀, hmax₀⟩ := lp_max_exists a' b' f hne' hfbdd
      let M := ∑ e, f e * x₀ e
      let a'' : Option (Option κ) → α → ℚ := fun
        | none => f
        | some none => fun e => -f e
        | some (some i) => a' i
      let b'' : Option (Option κ) → ℚ := fun
        | none => M
        | some none => -M
        | some (some i) => b' i
      have hsat'' : ∀ x : α → ℚ, (∀ i, b'' i ≤ ∑ e, a'' i e * x e) ↔
          (∀ i : κ, b' i ≤ ∑ e, a' i e * x e) ∧ ∑ e, f e * x e = M := by
        intro x
        constructor
        · intro hx
          have h1 : M ≤ ∑ e, f e * x e := hx none
          have h2 : -M ≤ ∑ e, (-f e) * x e := hx (some none)
          have hsum : ∑ e, (-f e) * x e = -(∑ e, f e * x e) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun e _ => by ring
          exact ⟨fun i => hx (some (some i)), by linarith⟩
        · rintro ⟨hx, heq⟩ o
          rcases o with _ | _ | i
          · exact heq.ge
          · change -M ≤ ∑ e, (-f e) * x e
            have hsum : ∑ e, (-f e) * x e = -(∑ e, f e * x e) := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun e _ => by ring
            linarith
          · exact hx i
      have hne'' : ∃ x : α → ℚ, ∀ i, b'' i ≤ ∑ e, a'' i e * x e :=
        ⟨x₀, (hsat'' x₀).mpr ⟨hx₀, rfl⟩⟩
      have hbdd'' : ∃ L U : ℚ, ∀ x : α → ℚ, (∀ i, b'' i ≤ ∑ e, a'' i e * x e) →
          ∀ e, L ≤ x e ∧ x e ≤ U :=
        ⟨L, U, fun x hx => hLU x ((hsat'' x).mp hx).1⟩
      obtain ⟨xStar, hxStar'', hlex⟩ := ih a'' b'' hne'' hbdd''
      have hxStar' := (hsat'' xStar).mp hxStar''
      refine ⟨xStar, hxStar'.1, fun x hx => ?_⟩
      have hfle : ∑ e, f e * x e ≤ ∑ e, f e * xStar e := by
        rw [hxStar'.2]; exact hmax₀ x hx
      rcases lt_or_eq_of_le hfle with hlt | heq
      · exact Or.inr ⟨0, by simp, fun j hj => (Nat.not_lt_zero j hj).elim, hlt⟩
      · have hx'' : ∀ i, b'' i ≤ ∑ e, a'' i e * x e :=
          (hsat'' x).mpr ⟨hx, heq.trans hxStar'.2⟩
        rcases hlex x hx'' with hall | ⟨k, hk, hprev, hlt⟩
        · refine Or.inl fun g hg => ?_
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact heq
          · exact hall g hg'
        · refine Or.inr ⟨k + 1, Nat.succ_lt_succ hk, fun j hj => ?_, hlt⟩
          rcases j with _ | j
          · exact heq
          · exact hprev j (Nat.lt_of_succ_lt_succ hj)
  let coordFs : List (α → ℚ) := (Finset.univ.toList).map fun e₀ e => if e = e₀ then 1 else 0
  let fs : List (α → ℚ) := c :: coordFs
  obtain ⟨xStar, hxStar, hlex⟩ := haux fs a b hne hbdd
  refine ⟨xStar, hxStar, ?_, ?_⟩
  · intro x hx
    rcases hlex x hx with hall | ⟨k, hk, hprev, hlt⟩
    · exact (hall c (by simp [fs])).le
    · rcases k with _ | k
      · exact hlt.le
      · exact (hprev 0 (Nat.zero_lt_succ k)).le
  · intro x₁ x₂ hx₁ hx₂ hmid
    have hEq : ∀ f ∈ fs, ∑ e, f e * x₁ e = ∑ e, f e * xStar e ∧
        ∑ e, f e * x₂ e = ∑ e, f e * xStar e := by
      have hmidF : ∀ f : α → ℚ, 2 * ∑ e, f e * xStar e =
          (∑ e, f e * x₁ e) + (∑ e, f e * x₂ e) := by
        intro f
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => by
          calc 2 * (f e * xStar e) = f e * (2 * xStar e) := by ring
            _ = f e * (x₁ e + x₂ e) := by rw [hmid e]
            _ = f e * x₁ e + f e * x₂ e := by ring
      have hstep : ∀ k (hk : k < fs.length),
          ∑ e, fs[k] e * x₁ e = ∑ e, fs[k] e * xStar e ∧
          ∑ e, fs[k] e * x₂ e = ∑ e, fs[k] e * xStar e := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro hk
          have hle1 : ∑ e, fs[k] e * x₁ e ≤ ∑ e, fs[k] e * xStar e := by
            rcases hlex x₁ hx₁ with hall | ⟨k₁, hk₁, hprev₁, hlt₁⟩
            · exact (hall _ (List.getElem_mem _)).le
            · rcases lt_trichotomy k₁ k with hlt | rfl | hgt
              · exact False.elim ((ne_of_lt hlt₁) (ih k₁ hlt hk₁).1)
              · exact hlt₁.le
              · exact (hprev₁ k hgt).le
          have hle2 : ∑ e, fs[k] e * x₂ e ≤ ∑ e, fs[k] e * xStar e := by
            rcases hlex x₂ hx₂ with hall | ⟨k₂, hk₂, hprev₂, hlt₂⟩
            · exact (hall _ (List.getElem_mem _)).le
            · rcases lt_trichotomy k₂ k with hlt | rfl | hgt
              · exact False.elim ((ne_of_lt hlt₂) (ih k₂ hlt hk₂).2)
              · exact hlt₂.le
              · exact (hprev₂ k hgt).le
          have hm := hmidF fs[k]
          exact ⟨by linarith, by linarith⟩
      intro f hf
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
      exact hstep k hk
    have hcoord : ∀ e₀ : α, x₁ e₀ = xStar e₀ ∧ x₂ e₀ = xStar e₀ := by
      intro e₀
      have hmem : (fun e : α => if e = e₀ then (1 : ℚ) else 0) ∈ fs := by
        simp only [fs, coordFs, List.mem_cons, List.mem_map]
        exact Or.inr ⟨e₀, Finset.mem_toList.mpr (Finset.mem_univ e₀), rfl⟩
      have h := hEq _ hmem
      simpa using h
    exact ⟨funext fun e => (hcoord e).1, funext fun e => (hcoord e).2⟩

end Hive
