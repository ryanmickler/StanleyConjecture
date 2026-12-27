import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Tactic

/-!
# Exponent extraction over the prime field

Codex, `bdd_circular_facets.md` §2, Lemma 3 at 52e4bc7 (unpublished). We
use the trace on the residue class b modulo q. The application takes b
constant with value q−1. Keeping b arbitrary below q separates the trace
calculation from the geometry of the maximal diagonals.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset MvPolynomial
open scoped MonomialOrder

variable {E : Type} {q : ℕ} [Fact q.Prime] {b : E →₀ ℕ}

/-- The exponents read by the trace with residue b are distinct. -/
theorem traceIndex_injective (q : ℕ) [Fact q.Prime] (b : E →₀ ℕ) :
    Function.Injective (fun d : E →₀ ℕ => q • d + b) :=
  fun _ _ h => nsmul_right_injective (Fact.out : Nat.Prime q).ne_zero (add_right_cancel h)

/-- Read the coefficients at q times each exponent plus b. -/
def primeTrace (b : E →₀ ℕ) (f : MvPolynomial E (ZMod q)) : MvPolynomial E (ZMod q) :=
  ∑ d ∈ f.support.preimage (fun d => q • d + b) (traceIndex_injective q b).injOn,
    monomial d (coeff (q • d + b) f)

/-- The trace reads exactly one coefficient at each exponent. -/
theorem coeff_primeTrace (b d : E →₀ ℕ) (f : MvPolynomial E (ZMod q)) :
    coeff d (primeTrace b f) = coeff (q • d + b) f := by
  classical
  rw [primeTrace,coeff_sum,sum_eq_single d]
  · simp
  · intro e _ h
    simp [coeff_monomial,h]
  · intro h
    simp only [mem_preimage,mem_support_iff,not_not] at h
    simp [h]

/-- Trace is additive on the whole polynomial ring. -/
theorem primeTrace_add (b : E →₀ ℕ) (f g : MvPolynomial E (ZMod q)) :
    primeTrace b (f+g) = primeTrace b f + primeTrace b g := by
  ext
  simp only [coeff_primeTrace,coeff_add]

omit [Fact q.Prime] in
/-- A q-fold multiple fits the index of the trace exactly when
the unscaled exponent fits the output exponent. -/
theorem traceIndex_le (hb : ∀ i, b i < q) (e d : E →₀ ℕ) :
    q • e ≤ q • d + b ↔ e ≤ d := by
  constructor
  · intro h i
    have hh := h i
    simp only [Finsupp.smul_apply,smul_eq_mul,Finsupp.add_apply] at hh
    by_contra! hn
    have hl := Nat.mul_le_mul_left q (show d i + 1 ≤ e i from hn)
    rw [mul_add,mul_one] at hl
    have := hb i
    omega
  · intro h
    exact le_add_right (nsmul_le_nsmul_right h q)

/-- Frobenius linearity over the prime field. -/
theorem primeTrace_pow_mul (hb : ∀ i, b i < q) (f g : MvPolynomial E (ZMod q)) :
    primeTrace b (f ^ q * g) = f * primeTrace b g := by
  classical
  rw [← expand_zmod]
  induction f using MvPolynomial.induction_on' with
  | add f h hf hh => rw [map_add,add_mul,primeTrace_add,hf,hh,add_mul]
  | monomial e c =>
    ext d
    rw [expand_monomial,coeff_primeTrace,coeff_monomial_mul',coeff_monomial_mul']
    simp only [traceIndex_le hb]
    split
    next h =>
      have he : q • d + b - q • e = q • (d - e) + b := by
        symm
        apply eq_tsub_of_add_eq
        rw [add_right_comm,← smul_add,tsub_add_cancel_of_le h]
      rw [he,coeff_primeTrace]
    next => rfl

/-- The leading exponent divides by q after removing b whenever
the top term is in the requested residue class. -/
theorem primeTrace_degree (m : MonomialOrder E) {f : MvPolynomial E (ZMod q)}
    {d : E →₀ ℕ} (hf : f ≠ 0) (h : m.degree f = q • d + b) :
    primeTrace b f ≠ 0 ∧ m.degree (primeTrace b f) = d := by
  have hs : d ∈ (primeTrace b f).support := by
    rw [mem_support_iff,coeff_primeTrace,← h]
    exact m.coeff_degree_ne_zero_iff.mpr hf
  refine ⟨fun he => by simp [he] at hs, m.toSyn.injective
    (le_antisymm (m.degree_le_iff.mpr ?_) (m.le_degree hs))⟩
  intro e he
  rw [mem_support_iff,coeff_primeTrace,← mem_support_iff] at he
  have hh := m.le_degree he
  rw [h,map_add,map_add,map_nsmul,map_nsmul,add_le_add_iff_right] at hh
  exact (nsmul_le_nsmul_iff_right (Fact.out : Nat.Prime q).ne_zero).mp hh

end SymFun.HookRibbon.Circular
