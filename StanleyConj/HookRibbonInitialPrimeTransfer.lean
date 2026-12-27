import StanleyConj.HookRibbonInitialTraceSum
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Transfer of a standard support to characteristic zero

Codex, `bdd_circular_facets.md` §2, final paragraph of Lemma 3 at
52e4bc7 (unpublished). We only need to specialize one leading relation.
Apply a rational linear functional that takes the leading coefficient to
one and clear denominators inside the integral ideal.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset MvPolynomial
open scoped MonomialOrder

variable {E : Type} {I : Ideal (MvPolynomial E ℤ)} {φ : ℂ →ₗ[ℚ] ℚ}
  {f g : MvPolynomial E ℂ} {S : Finset E} {m : MonomialOrder E}

/-- The image of the integral ideal after extending the coefficients. -/
def integerExtension (I : Ideal (MvPolynomial E ℤ)) (R : Type) [CommRing R] :=
  I.map (MvPolynomial.map (Int.castRingHom R))

/-- The result of applying φ to coefficients can be brought into
the integral ideal by clearing a single positive denominator. -/
def clearsIn (I : Ideal (MvPolynomial E ℤ)) (φ : ℂ →ₗ[ℚ] ℚ) (f : MvPolynomial E ℂ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ h ∈ I, ∀ e, ((coeff e h : ℤ) : ℚ) = n * φ (coeff e f)

/-- Multiplying the two denominators works for a sum. -/
theorem clearsIn.add (hf : clearsIn I φ f) (hg : clearsIn I φ g) : clearsIn I φ (f+g) := by
  obtain ⟨n,hn,u,hu,he⟩ := hf
  obtain ⟨k,hk,v,hv,he'⟩ := hg
  refine ⟨n*k,mul_pos hn hk,C (k : ℤ) * u + C (n : ℤ) * v,
    I.add_mem (I.mul_mem_left _ hu) (I.mul_mem_left _ hv),fun d => ?_⟩
  rw [coeff_add,coeff_C_mul,coeff_C_mul,Int.cast_add,Int.cast_mul,Int.cast_mul,he,he',
    coeff_add,map_add,Int.cast_natCast,Int.cast_natCast,Nat.cast_mul]
  ring

/-- Clear denominators in any multiple of an integral generator. -/
theorem clearsIn.multiple (φ : ℂ →ₗ[ℚ] ℚ) {P : MvPolynomial E ℤ} (hp : P ∈ I)
    (u : MvPolynomial E ℂ) :
    clearsIn I φ (MvPolynomial.map (Int.castRingHom ℂ) P * u) := by
  classical
  induction u using MvPolynomial.induction_on' with
  | add a b ha hb => rw [mul_add]; exact ha.add hb
  | monomial d c =>
    refine ⟨(φ c).den,(φ c).den_pos,P * monomial d (φ c).num,I.mul_mem_right _ hp,fun e => ?_⟩
    rw [coeff_mul_monomial',coeff_mul_monomial']
    split
    next =>
      rw [coeff_map,Int.coe_castRingHom,Int.cast_mul,← Rat.den_mul_eq_num]
      have hs (z : ℤ) : φ (↑z * c) = z * φ c := by
        simpa only [zsmul_eq_mul] using map_zsmul φ z c
      rw [hs]
      ring
    next => simp

/-- Arbitrary ideal membership over the complex numbers descends
coefficientwise, with one common denominator. -/
theorem clearsIn_of_extension (φ : ℂ →ₗ[ℚ] ℚ) (hf : f ∈ integerExtension I ℂ) :
    clearsIn I φ f := by
  change f ∈ Submodule.span (MvPolynomial E ℂ)
    (MvPolynomial.map (Int.castRingHom ℂ) '' (I : Set (MvPolynomial E ℤ))) at hf
  suffices ∀ u, clearsIn I φ (f*u) by simpa using this 1
  induction hf using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨P,hp,rfl⟩ := ha
    exact clearsIn.multiple φ hp
  | zero => exact fun u => ⟨1,one_pos,0,I.zero_mem,fun d => by simp⟩
  | add x y _ _ hx hy =>
    intro u
    rw [add_mul]
    exact (hx u).add (hy u)
  | smul a x _ hx =>
    intro u
    rw [smul_eq_mul,mul_comm a x,mul_assoc]
    exact hx _

/-- Any complex leading exponent already occurs over an arbitrarily large prime
field. The specialized polynomial may lose lower terms. -/
theorem leading_relation_mod_prime (bound : ℕ) (m : MonomialOrder E)
    (hf : f ∈ integerExtension I ℂ) (hn : f ≠ 0) :
    ∃ q : ℕ, q.Prime ∧ bound < q ∧ ∃ h ∈ integerExtension I (ZMod q),
      h ≠ 0 ∧ m.degree h = m.degree f := by
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (m.coeff_degree_ne_zero_iff.mpr hn)
  obtain ⟨n,hpos,P,hP,he⟩ := clearsIn_of_extension φ hf
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (bound+n+1)
  let g := MvPolynomial.map (Int.castRingHom (ZMod q)) P
  have he' : coeff (m.degree f) P = n := by
    have h := he (m.degree f)
    rw [hφ,mul_one] at h
    exact_mod_cast h
  have hg : m.degree f ∈ g.support := by
    unfold g
    rw [mem_support_iff,coeff_map,he']
    change ((n : ℤ) : ZMod q) ≠ 0
    rw [Int.cast_natCast]
    exact fun hz => (Nat.not_dvd_of_pos_of_lt hpos (show n < q by omega)) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  refine ⟨q,hprime,by omega,g,Ideal.mem_map_of_mem _ hP,fun hz => by simp [hz] at hg,
    m.toSyn.injective (le_antisymm (m.degree_le_iff.mpr ?_) (m.le_degree hg))⟩
  intro e h
  apply m.le_degree
  rw [mem_support_iff] at h ⊢
  intro hz
  have h0 : coeff e P = 0 := by
    have h' := he e
    rw [hz,map_zero,mul_zero] at h'
    exact_mod_cast h'
  exact h (by simp [g,coeff_map,h0])

/-- Standard monomials supported on S transfer from all sufficiently large prime
fields to the complex extension of the integral ideal. -/
theorem avoidsPlane_complex (bound : ℕ)
    (h : ∀ q : ℕ, ∀ [_inst : Fact q.Prime], bound < q → AvoidsPlane m S (integerExtension I (ZMod q))) :
    AvoidsPlane m S (integerExtension I ℂ) := by
  intro f hf hn hs
  obtain ⟨q,hq,hb,g,hg,hne,he⟩ := leading_relation_mod_prime bound m hf hn
  let _ : Fact q.Prime := ⟨hq⟩
  exact h q hb g hg hne (by rwa [he])

end SymFun.HookRibbon.Circular
