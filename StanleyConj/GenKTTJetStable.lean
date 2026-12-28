import StanleyConj.GenKTTJetExp

/-!
# Stable ideals and truncation of jet exponentials

We prove two properties of the exponential of `GenKTTJetExp`. If differentiation along the field
maps an ideal into itself, then the exponential maps this ideal into its image in the jet algebra.
The exponentials at different orders agree under truncation. Both follow from the formula of the
exponential as a finite sum. `GenKTTJetTransport` applies them to the union ideal along the
collision path.
-/

noncomputable section
namespace UnionCorr.KTT

open StanleySmooth.Horn MvPolynomial

variable {σ : Type} [Fintype σ] (p : σ → ℂ) (m n : ℕ) (H : σ → MvPolynomial σ ℂ)
  (hp : ∀ f : MvPolynomial σ ℂ, ∃ N : ℕ, ∀ k ≥ N, (Flow.along H)^[k] f ∈ WGA.ptIdeal p ^ m)
  (hn : ∀ f : MvPolynomial σ ℂ, ∃ N : ℕ, ∀ k ≥ N, (Flow.along H)^[k] f ∈ WGA.ptIdeal p ^ n)

local notation "Jm" => (MvPolynomial σ ℂ ⧸ WGA.ptIdeal p ^ m)
local notation "Jn" => (MvPolynomial σ ℂ ⧸ WGA.ptIdeal p ^ n)

/-- If differentiation along `H` maps the ideal `I` into itself, then the time-`s` exponential of
every element of `I` lies in the image of `I` in the jet algebra of order `m` at `p`. The field need
not preserve the ideal of the point `p`. -/
theorem jetExp_mem_map (s : ℂ) (I : Ideal (MvPolynomial σ ℂ)) (hs : Flow.Stable H I)
    {f : MvPolynomial σ ℂ} (hf : f ∈ I) :
    jetExp p m H hp s f ∈ I.map (Ideal.Quotient.mk (WGA.ptIdeal p ^ m)) := by
  have hI : Set.MapsTo (Flow.along H) (I : Set _) I := fun {_} hg => hs _ hg
  obtain ⟨N, hN⟩ := jetExp_eq_sum_eventually p m H hp f
  rw [hN N le_rfl s]
  refine Ideal.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _ ?_
  exact Ideal.mem_map_of_mem _ (hI.iterate i hf)

/-- Let `L` be an algebra homomorphism from the jet algebra of order `n` to that of order `m` at the
same point `p`, and suppose that `L` sends the class of each coordinate to the class of the same
coordinate. Then `L` sends the time-`s` exponential at order `n` to the one at order `m`. No
inequality between `m` and `n` is assumed. -/
theorem jetExp_natural (s : ℂ) (L : Jn →ₐ[ℂ] Jm)
    (hL : ∀ i : σ, L (Ideal.Quotient.mk (WGA.ptIdeal p ^ n) (X i)) =
      Ideal.Quotient.mk (WGA.ptIdeal p ^ m) (X i)) (f : MvPolynomial σ ℂ) :
    L (jetExp p n H hn s f) = jetExp p m H hp s f := by
  have he : L.comp (Ideal.Quotient.mkₐ ℂ (WGA.ptIdeal p ^ n)) =
      Ideal.Quotient.mkₐ ℂ (WGA.ptIdeal p ^ m) :=
    MvPolynomial.algHom_ext hL
  have hq (g : MvPolynomial σ ℂ) : L (Ideal.Quotient.mk (WGA.ptIdeal p ^ n) g) =
      Ideal.Quotient.mk (WGA.ptIdeal p ^ m) g := AlgHom.congr_fun he g
  obtain ⟨N, hN⟩ := jetExp_eq_sum_eventually p n H hn f
  obtain ⟨M, hM⟩ := jetExp_eq_sum_eventually p m H hp f
  rw [hN (max N M) (le_max_left _ _) s, hM (max N M) (le_max_right _ _) s, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hq]

/-- For `m ≤ n`, the canonical quotient map to order `m` sends the
exponential at order `n` to the exponential at order `m`. -/
theorem jetExp_factor (hmn : m ≤ n) (s : ℂ) (f : MvPolynomial σ ℂ) :
    Ideal.Quotient.factorₐ ℂ (Ideal.pow_le_pow_right (I := WGA.ptIdeal p) hmn)
      (jetExp p n H hn s f) = jetExp p m H hp s f :=
  jetExp_natural p m n H hp hn s _ (fun _ => rfl) f

end UnionCorr.KTT
