import StanleyConj.HookRibbonInitialTrace

/-!
# Compatible ideals and sums of initial ideals

Codex, `bdd_circular_facets.md` §2, Lemma 3 at 52e4bc7 (unpublished).
For two trace-stable ideals we resolve a cancellation of leading terms
directly. Taking the trace of a mixed product produces the common
leading exponent in the intersection. This argument does not require a
Hilbert function calculation.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset MvPolynomial
open scoped MonomialOrder

variable {E K : Type} [Field K] {m : MonomialOrder E} {S : Finset E}

/-- No nonzero member of the ideal leads on the support S. -/
def AvoidsPlane (m : MonomialOrder E) (S : Finset E) (I : Ideal (MvPolynomial E K)) : Prop :=
  ∀ f ∈ I, f ≠ 0 → ¬ (m.degree f).support ⊆ S

/-- If leading exponents can be realized in the intersection, then
one can subtract a common member to lower the first degree. -/
theorem cancel_common_degree {I J : Ideal (MvPolynomial E K)}
    {g t : MvPolynomial E K} (ht : t ∈ I ⊓ J) (hnt : t ≠ 0)
    (he : m.degree t = m.degree g) (hp : 0 ≺[m] m.degree g) :
    ∃ u ∈ I ⊓ J, m.degree (g-u) ≺[m] m.degree g := by
  let a := m.leadingCoeff g / m.leadingCoeff t
  have hn := m.leadingCoeff_ne_zero_iff.mpr hnt
  refine ⟨C a * t,Ideal.mul_mem_left _ _ ht,?_⟩
  apply lt_of_le_of_ne
  · apply m.degree_sub_le.trans
    apply sup_le le_rfl
    apply m.degree_mul_le.trans
    rw [m.degree_C,zero_add,he]
  · intro h
    have he' := m.toSyn.injective h
    have hz : coeff (m.degree (g - C a * t)) (g - C a * t) = 0 := by
      rw [he',coeff_sub,coeff_C_mul,← he]
      change coeff (m.degree t) g - a * m.leadingCoeff t = 0
      unfold a
      rw [he,div_mul_cancel₀ _ hn]
      exact sub_self _
    have hz' := m.coeff_degree_eq_zero_iff.mp hz
    rw [hz',m.degree_zero] at he'
    exact hp.ne (congrArg m.toSyn he')

/-- An intersection with all common leading exponents suffices to
preserve the standard monomials supported on S under addition. -/
theorem AvoidsPlane.sup_of_common {I J : Ideal (MvPolynomial E K)}
    (hi : AvoidsPlane m S I) (hj : AvoidsPlane m S J)
    (hc : ∀ g ∈ I, ∀ h ∈ J, g ≠ 0 → h ≠ 0 → m.degree h = m.degree g →
      ∃ t ∈ I ⊓ J, t ≠ 0 ∧ m.degree t = m.degree g) :
    AvoidsPlane m S (I ⊔ J) := by
  intro f hf hn hs
  suffices ∀ c : m.syn, ∀ g ∈ I, m.toSyn (m.degree g) = c → f - g ∈ J → False by
    obtain ⟨g,hg,h,hh,rfl⟩ := Submodule.mem_sup.mp hf
    exact this _ g hg rfl (by simpa using hh : g + h - g ∈ J)
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro g hg he hh
    subst c
    by_cases hz : g = 0
    · rw [hz,sub_zero] at hh
      exact hj _ hh hn hs
    have hp : 0 ≺[m] m.degree g := by
      apply lt_of_le_of_ne (m.toSyn_monotone (show 0 ≤ m.degree g from bot_le))
      intro he
      exact hi _ hg hz (by rw [← m.toSyn.injective he]; simp)
    rcases lt_trichotomy (m.toSyn (m.degree g)) (m.toSyn (m.degree f)) with h|h|h
    · have he := m.degree_sub_of_lt (f := f) h
      exact hj _ hh (sub_ne_zero.mpr fun e => h.ne (congrArg (fun u => m.toSyn (m.degree u)) e.symm))
        (by rwa [he])
    · exact hi _ hg hz (by rwa [m.toSyn.injective h])
    · have he : m.degree (f-g) = m.degree g := by
        rw [← neg_sub g f,m.degree_neg,m.degree_sub_of_lt h]
      have hn' : f-g ≠ 0 := sub_ne_zero.mpr fun e => h.ne (congrArg (fun u => m.toSyn (m.degree u)) e)
      obtain ⟨t,ht,hnt,he'⟩ := hc g hg _ hh hz hn' he
      obtain ⟨u,hu,hlt⟩ := cancel_common_degree ht hnt he' hp
      exact ih _ hlt _ (I.sub_mem hg hu.1) rfl (by rw [show f - (g-u) = f-g+u by abel]; exact J.add_mem hh hu.2)

variable {q : ℕ} [Fact q.Prime] {b : E →₀ ℕ} {F : MvPolynomial E (ZMod q)}
  {I J : Ideal (MvPolynomial E (ZMod q))}

/-- Compatibility with the trace after multiplication by F to
the power q−1. -/
def TraceStable (b : E →₀ ℕ) (F : MvPolynomial E (ZMod q))
    (I : Ideal (MvPolynomial E (ZMod q))) : Prop :=
  ∀ f ∈ I, primeTrace b (F^(q-1) * f) ∈ I

/-- The sum is compatible with the same trace. -/
theorem TraceStable.sup (hi : TraceStable b F I) (hj : TraceStable b F J) :
    TraceStable b F (I ⊔ J) := by
  intro f hf
  obtain ⟨g,hg,h,hh,rfl⟩ := Submodule.mem_sup.mp hf
  rw [mul_add,primeTrace_add]
  exact Submodule.mem_sup.mpr ⟨_,hi _ hg,_,hj _ hh,rfl⟩

/-- The product with one copy of g and q−1 copies of h, followed
by the trace, gives a member of the intersection with their common
leading exponent. -/
theorem TraceStable.common (hi : TraceStable b F I) (hj : TraceStable b F J)
    (hf : F ≠ 0) (hb : (q-1) • m.degree F = b)
    (g) (hgi : g ∈ I) (h) (hhj : h ∈ J) (hg : g ≠ 0) (hh : h ≠ 0)
    (he : m.degree h = m.degree g) :
    ∃ t ∈ I ⊓ J, t ≠ 0 ∧ m.degree t = m.degree g := by
  have hq := (Fact.out : Nat.Prime q).two_le
  have hn := mul_ne_zero hg (pow_ne_zero (q-1) hh)
  refine ⟨_,⟨hi _ (I.mul_mem_right (h^(q-1)) hgi),
    hj _ (J.mul_mem_left g (J.pow_mem_of_mem hhj _ (by omega)))⟩,
    primeTrace_degree m (mul_ne_zero (pow_ne_zero _ hf) hn) ?_⟩
  rw [m.degree_mul (pow_ne_zero _ hf) hn,m.degree_pow,hb,m.degree_mul hg
    (pow_ne_zero _ hh),m.degree_pow,he,add_comm b,add_comm (m.degree g),← succ_nsmul,
    Nat.sub_add_cancel (by omega : 1 ≤ q)]

/-- A sum of two compatible ideals preserves the common standard
monomials on S. -/
theorem AvoidsPlane.sup (ai : AvoidsPlane m S I) (aj : AvoidsPlane m S J)
    (hi : TraceStable b F I) (hj : TraceStable b F J)
    (hf : F ≠ 0) (hb : (q-1) • m.degree F = b) : AvoidsPlane m S (I ⊔ J) :=
  ai.sup_of_common aj (hi.common hj hf hb)

end SymFun.HookRibbon.Circular
