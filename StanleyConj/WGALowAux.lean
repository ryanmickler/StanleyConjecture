import StanleyConj.WGALowDefs
import StanleyConj.GenTCMaps

/-!
# Lowest forms: lemmas for Lemma 4.4 (a) of the window germ note

Proves the lemmas for part (a) of Lemma 4.4 (`lem:low`) of `window_germ_algebraic.tex` (version of
8 December 2026, ours, unpublished, called the note below; statement lines 601–603, proof lines
616–627). The statement `LowFormAdd` is in `WGALowDefs.lean` and the theorem in `WGALow.lean`.

* `exists_of_mem_tangentConeIdeal`: an element `q` of `in(I)` has, for every `k`, its part of
  degree `k` equal to the part of degree `k` of an element of `I` with no term of degree less than
  `k` (note lines 594–597). This is one direction of `StairTC.mem_tangentConeIdeal_iff`, here
  without the hypothesis that the set of variables is finite.
* `homogeneousComponent_add_mul`: the part of degree `j + d` of a product of polynomials with no
  terms of degree less than `j` and `d`.
* `homogeneousComponent_mem_sup`: the induction of the proof of Lemma 4.4 (a).
-/

open MvPolynomial

namespace UnionCorr

namespace WGA

open StairTC StairTC.FreeAux

noncomputable section

namespace Low

variable {σ : Type*}

/-- An element `q` of the tangent cone ideal of `I` has, in every degree `k`, the same part of
degree `k` as an element of `I ∩ degGe k`. -/
theorem exists_of_mem_tangentConeIdeal (I : Ideal (MvPolynomial σ ℂ)) {q : MvPolynomial σ ℂ}
    (hq : q ∈ tangentConeIdeal I) (k : ℕ) :
    ∃ a ∈ I, a ∈ (degGe k : Ideal (MvPolynomial σ ℂ)) ∧
      homogeneousComponent k a = homogeneousComponent k q := by
  classical
  let P : MvPolynomial σ ℂ → Prop := fun f => ∀ k : ℕ, ∃ a ∈ I,
    a ∈ (degGe k : Ideal (MvPolynomial σ ℂ)) ∧ homogeneousComponent k a = homogeneousComponent k f
  have hadd : ∀ f g, P f → P g → P (f + g) := by
    intro f g hf hg k
    obtain ⟨a, haI, haD, ha⟩ := hf k
    obtain ⟨b, hbI, hbD, hb⟩ := hg k
    exact ⟨a + b, I.add_mem haI hbI, Ideal.add_mem _ haD hbD, by rw [map_add, map_add, ha, hb]⟩
  have hzero : P 0 := fun k => ⟨0, I.zero_mem, Ideal.zero_mem _, rfl⟩
  have hC : ∀ (c : ℂ) f, P f → P (C c * f) := by
    intro c f hf k
    obtain ⟨a, haI, haD, ha⟩ := hf k
    exact ⟨C c * a, I.mul_mem_left _ haI, Ideal.mul_mem_left _ _ haD, by
      rw [homogeneousComponent_C_mul, homogeneousComponent_C_mul, ha]⟩
  have hX : ∀ (n : σ) f, P f → P (X n * f) := by
    intro n f hf k
    cases k with
    | zero =>
      exact ⟨0, I.zero_mem, Ideal.zero_mem _, by rw [homogeneousComponent_zero_X_mul, map_zero]⟩
    | succ j =>
      obtain ⟨a, haI, haD, ha⟩ := hf j
      refine ⟨X n * a, I.mul_mem_left _ haI, ?_, by
        rw [homogeneousComponent_succ_X_mul, homogeneousComponent_succ_X_mul, ha]⟩
      have h := mul_mem_degGe (X_mem_degGe_one n) haD
      rwa [add_comm] at h
  have hmul : ∀ c f, P f → P (c * f) := by
    intro c
    refine MvPolynomial.induction_on (motive := fun c => ∀ f, P f → P (c * f)) c
      (fun a => hC a) ?_ ?_
    · intro p q hp hq f hf
      rw [add_mul]
      exact hadd _ _ (hp f hf) (hq f hf)
    · intro p n hp f hf
      rw [mul_assoc]
      exact hp _ (hX n f hf)
  have hlow : ∀ g ∈ I, P (lowForm g) := by
    intro g hg k
    by_cases hk : k = lowDeg g
    · rw [hk]
      refine ⟨g, hg, mem_degGe_lowDeg g, ?_⟩
      rw [lowForm, homogeneousComponent_of_mem (homogeneousComponent_mem _ _), if_pos rfl]
    · refine ⟨0, I.zero_mem, Ideal.zero_mem _, ?_⟩
      rw [lowForm, homogeneousComponent_of_mem (homogeneousComponent_mem _ _), if_neg hk,
        map_zero]
  have hP : P q := by
    refine Submodule.span_induction (p := fun x _ => P x) ?_ hzero
      (fun x y _ _ => hadd x y) ?_ hq
    · rintro x ⟨g, hg, rfl⟩
      exact hlow g hg
    · intro c x _ hx
      exact hmul c x hx
  exact hP k

/-- For `h ∈ degGe j` and `f ∈ degGe d`, the part of degree `j + d` of `h f` is the product of the
part of degree `j` of `h` and the part of degree `d` of `f`. -/
theorem homogeneousComponent_add_mul {j d : ℕ} {h f : MvPolynomial σ ℂ}
    (hh : h ∈ (degGe j : Ideal (MvPolynomial σ ℂ)))
    (hf : f ∈ (degGe d : Ideal (MvPolynomial σ ℂ))) :
    homogeneousComponent (j + d) (h * f) =
      homogeneousComponent j h * homogeneousComponent d f := by
  have h1 := sub_homogeneousComponent_mem hh
  have h2 := sub_homogeneousComponent_mem hf
  have e : h * f = homogeneousComponent j h * homogeneousComponent d f +
      ((h - homogeneousComponent j h) * f +
        homogeneousComponent j h * (f - homogeneousComponent d f)) := by ring
  have m1 : (h - homogeneousComponent j h) * f ∈
      (degGe (j + d + 1) : Ideal (MvPolynomial σ ℂ)) := by
    have := mul_mem_degGe h1 hf
    rwa [show j + 1 + d = j + d + 1 by omega] at this
  have m2 : homogeneousComponent j h * (f - homogeneousComponent d f) ∈
      (degGe (j + d + 1) : Ideal (MvPolynomial σ ℂ)) := by
    have := mul_mem_degGe (mem_degGe_of_isHomogeneous (homogeneousComponent_isHomogeneous j h)) h2
    rwa [← add_assoc] at this
  have m3 : homogeneousComponent j h * homogeneousComponent d f ∈
      homogeneousSubmodule σ ℂ (j + d) :=
    (homogeneousComponent_isHomogeneous j h).mul (homogeneousComponent_isHomogeneous d f)
  conv_lhs => rw [e]
  rw [map_add, homogeneousComponent_eq_zero_of_mem_degGe (add_mem m1 m2), add_zero,
    homogeneousComponent_of_mem m3, if_pos rfl]

/-- The induction of the proof of Lemma 4.4 (a) of the window germ note (lines 616–627). Let
`in(f)` be a nonzerodivisor modulo `in(I)`, let `a ∈ I`, let `h` have no term of degree less than
`j`, and let `a + h f` have no term of degree less than `k`. Then the part of degree `k` of
`a + h f` lies in `in(I) + (in(f))`. The induction is on a bound `n` for `k - (j + ord f)`. -/
theorem homogeneousComponent_mem_sup (I : Ideal (MvPolynomial σ ℂ)) (f : MvPolynomial σ ℂ)
    (hreg : IsNonzerodivisorMod (tangentConeIdeal I) (lowForm f)) (n : ℕ) :
    ∀ (a h : MvPolynomial σ ℂ) (j k : ℕ), a ∈ I →
      h ∈ (degGe j : Ideal (MvPolynomial σ ℂ)) →
      a + h * f ∈ (degGe k : Ideal (MvPolynomial σ ℂ)) → k < j + lowDeg f + n →
      homogeneousComponent k (a + h * f) ∈ tangentConeIdeal I ⊔ Ideal.span {lowForm f} := by
  have hfd := mem_degGe_lowDeg f
  -- `a` has no term of degree less than `e` when `e ≤ k` and `e ≤ j + ord f`
  have ha_mem : ∀ (a h : MvPolynomial σ ℂ) (j k e : ℕ),
      h ∈ (degGe j : Ideal (MvPolynomial σ ℂ)) →
      a + h * f ∈ (degGe k : Ideal (MvPolynomial σ ℂ)) → e ≤ k → e ≤ j + lowDeg f →
      a ∈ (degGe e : Ideal (MvPolynomial σ ℂ)) := by
    intro a h j k e hh hg h1 h2
    have h3 : a = (a + h * f) - h * f := by ring
    rw [h3]
    exact sub_mem (mem_degGe_of_le h1 hg) (mem_degGe_of_le h2 (mul_mem_degGe hh hfd))
  -- the case `k < j + ord f`: the part of degree `k` is that of `a`
  have case1 : ∀ (a h : MvPolynomial σ ℂ) (j k : ℕ), a ∈ I →
      h ∈ (degGe j : Ideal (MvPolynomial σ ℂ)) →
      a + h * f ∈ (degGe k : Ideal (MvPolynomial σ ℂ)) → k < j + lowDeg f →
      homogeneousComponent k (a + h * f) ∈ tangentConeIdeal I ⊔ Ideal.span {lowForm f} := by
    intro a h j k ha hh hg hk
    have hak := ha_mem a h j k k hh hg le_rfl hk.le
    have hhf : h * f ∈ (degGe (k + 1) : Ideal (MvPolynomial σ ℂ)) :=
      mem_degGe_of_le hk (mul_mem_degGe hh hfd)
    rw [map_add, homogeneousComponent_eq_zero_of_mem_degGe hhf, add_zero]
    exact Ideal.mem_sup_left (homogeneousComponent_mem_tangentConeIdeal I ha hak)
  induction n with
  | zero =>
    intro a h j k ha hh hg hk
    exact case1 a h j k ha hh hg (by omega)
  | succ n ih =>
    intro a h j k ha hh hg hk
    rcases lt_trichotomy k (j + lowDeg f) with hlt | heq | hgt
    · exact case1 a h j k ha hh hg hlt
    · -- the part of degree `k` is that of `a` plus `in(h) in(f)`
      have hak := ha_mem a h j k k hh hg le_rfl heq.le
      rw [map_add, heq, homogeneousComponent_add_mul hh hfd, ← heq]
      exact add_mem (Ideal.mem_sup_left (homogeneousComponent_mem_tangentConeIdeal I ha hak))
        (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
    · -- the part of degree `j + ord f` vanishes, and `h` is changed by an element of `I`
      have hae := ha_mem a h j k (j + lowDeg f) hh hg hgt.le le_rfl
      have h0 : homogeneousComponent (j + lowDeg f) (a + h * f) = 0 :=
        homogeneousComponent_eq_zero_of_mem_degGe (mem_degGe_of_le hgt hg)
      rw [map_add, homogeneousComponent_add_mul hh hfd] at h0
      have h1 : lowForm f * homogeneousComponent j h ∈ tangentConeIdeal I := by
        have h2 : lowForm f * homogeneousComponent j h =
            -homogeneousComponent (j + lowDeg f) a := by
          rw [eq_neg_iff_add_eq_zero, add_comm, mul_comm]
          exact h0
        rw [h2]
        exact neg_mem (homogeneousComponent_mem_tangentConeIdeal I ha hae)
      obtain ⟨a', ha'I, ha'D, ha'⟩ := exists_of_mem_tangentConeIdeal I (hreg _ h1) j
      rw [homogeneousComponent_of_mem (homogeneousComponent_mem _ _), if_pos rfl] at ha'
      have hh' : h - a' ∈ (degGe (j + 1) : Ideal (MvPolynomial σ ℂ)) := by
        have h3 : h - a' = (h - homogeneousComponent j h) - (a' - homogeneousComponent j a') := by
          rw [ha']; ring
        rw [h3]
        exact sub_mem (sub_homogeneousComponent_mem hh) (sub_homogeneousComponent_mem ha'D)
      have h4 : a + h * f = (a + a' * f) + (h - a') * f := by ring
      rw [h4]
      rw [h4] at hg
      exact ih (a + a' * f) (h - a') (j + 1) k (I.add_mem ha (I.mul_mem_right _ ha'I)) hh' hg
        (by omega)

end Low

end

end WGA

end UnionCorr
