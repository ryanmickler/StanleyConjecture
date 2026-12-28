import StanleyConj.GenKTTJetExp
import StanleyConj.GenKTTFlowOrbit

/-!
# Descent of the exponential to jets along the collision

Let `H` be a polynomial field that agrees with the velocity at every point of the collision path. We
prove that its time-`s` exponential at the point of parameter `a` depends only on the jet at the
point of parameter `a + s`. This gives an algebra homomorphism from the jets at `a + s` to the jets
at `a`, which is the direction of pullback of functions. We assume that the iterated derivatives of
each polynomial eventually vanish in the jet algebra at `a`.

The proof compares two finite sums with a common cutoff: the Taylor formula on the path
(`GenKTTFlowOrbit`) and the sum defining the exponential (`GenKTTJetExp`).
-/

namespace UnionCorr.KTT

open MvPolynomial StanleySmooth.Horn

variable {T : Triple} (H : T.V → MvPolynomial T.V ℂ) (z : T.V → ℂ)
    (hvel : ∀ t : ℂ, eval (T.collision z t) ∘ H = velocityAt z t)
    (a s : ℂ) {m : ℕ}
    (hz : ∀ f : MvPolynomial T.V ℂ, ∃ N : ℕ, ∀ n ≥ N,
      (Flow.along H)^[n] f ∈ WGA.ptIdeal (T.collision z a) ^ m)

include hvel

/-- The time-`s` exponential at parameter `a` maps the ideal of the point at parameter `a + s` into
the image of the ideal of the point at parameter `a`. If a polynomial vanishes at `a + s`, then by
the Taylor formula on the path the finite sum representing its exponential vanishes at `a`. -/
theorem jetExp_map_ptIdeal_le :
    (WGA.ptIdeal (T.collision z (a + s))).map (jetExp (T.collision z a) m H hz s) ≤
      (WGA.ptIdeal (T.collision z a)).map
        (Ideal.Quotient.mk (WGA.ptIdeal (T.collision z a) ^ m)) := by
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  rw [Ideal.mem_comap]
  obtain ⟨N, hN⟩ := eval_collision_add_eq_sum_along H z hvel f a
  obtain ⟨M, hM⟩ := jetExp_eq_sum_eventually (T.collision z a) m H hz f
  let g := ∑ i ∈ Finset.range (max N M),
    (s ^ i / (i.factorial : ℂ)) • ((Flow.along H)^[i] f)
  have hg : g ∈ WGA.ptIdeal (T.collision z a) := by
    rw [WGA.mem_ptIdeal]
    simpa only [g, ← C_mul', map_sum, map_mul, eval_C] using
      (hN _ (le_max_left N M) s).symm.trans (WGA.mem_ptIdeal.mp hf)
  have he : Ideal.Quotient.mk (WGA.ptIdeal (T.collision z a) ^ m) g =
      jetExp (T.collision z a) m H hz s f := by
    rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, hM _ (le_max_right N M) s]
    simp only [g, map_sum, map_smul, Ideal.Quotient.mkₐ_eq_mk]
  rw [← he]
  exact Ideal.mem_map_of_mem _ hg

/-- **Descent to jets.** Suppose that the field agrees with the velocity on the whole collision
path, and that the iterated derivatives of each polynomial eventually vanish in the jet algebra of
order `m` at parameter `a`. Then the time-`s` exponential at `a` descends to an algebra homomorphism
from the jet algebra of order `m` at parameter `a + s` to the jet algebra of order `m` at parameter
`a`. -/
theorem jetExp_descend :
    ∃ L : (MvPolynomial T.V ℂ ⧸ WGA.ptIdeal (T.collision z (a + s)) ^ m) →ₐ[ℂ]
        (MvPolynomial T.V ℂ ⧸ WGA.ptIdeal (T.collision z a) ^ m),
      ∀ f, L (Ideal.Quotient.mk _ f) = jetExp (T.collision z a) m H hz s f := by
  have hp := Ideal.pow_right_mono (jetExp_map_ptIdeal_le H z hvel a s hz) m
  rw [← Ideal.map_pow, ← Ideal.map_pow, Ideal.map_quotient_self] at hp
  have hk := (Ideal.map_eq_bot_iff_le_ker _).mp (bot_unique hp)
  exact ⟨Ideal.Quotient.liftₐ _ (jetExp (T.collision z a) m H hz s)
    (fun _ hf => RingHom.mem_ker.mp (hk hf)), fun _ => rfl⟩

end UnionCorr.KTT
