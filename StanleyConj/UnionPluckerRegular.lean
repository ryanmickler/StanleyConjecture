import StanleyConj.UnionPluckerCharacter
import StanleyConj.UnionPluckerDistinct

/-!
# The traces of all permutations

This is the fourth part of step 4 of the proof in `notes/grojnowski_union/grassmannian_section.md`.
On the ordered algebra at a complex point, the average over all permutations of the labels is a
projection onto the scalars. So the sum of the traces of all permutations is `N!`
(`sum_trace_relabel`), where `N` is the number of labels. At distinct points only the identity
contributes. By `trace_relabel_of_distinct`, over every local complex algebra the identity has trace
`N!` and every other permutation has trace zero.
-/

open MvPolynomial
namespace UnionCorr.Plucker
open Isospectral
noncomputable section

set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 6
set_option backward.isDefEq.respectTransparency false

variable {lam : YoungDiagram} {ι : Type} [Fintype ι]

open Classical in
/-- At a complex chart point, the sum of the traces of all permutations of the labels on the ordered
algebra is the number of permutations. -/
theorem sum_trace_relabel (hc : Fintype.card ι = Fintype.card (Cell lam))
    (p : ChartRing lam →ₐ[ℂ] ℂ) :
    (∑ g : Equiv.Perm ι, LinearMap.trace ℂ _ (orderedSpectrumFibreRelabel g p).toLinearMap)
      = ((Fintype.card ι).factorial : ℂ) := by
  classical
  let A := MvPolynomial (ι × Fin 2) ℂ ⧸ orderedSpectrumFibreIdeal lam ι p
  let : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr
    (orderedSpectrumFibreIdeal_ne_top_of_card p hc)
  let : Module.Finite ℂ A := orderedSpectrumFibre_finite (ι := ι) p
  let i := Algebra.linearMap ℂ A
  obtain ⟨l, hl⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (algebraMap ℂ A).injective)
  have hl' (c : ℂ) : l (i c) = c := DFunLike.congr_fun hl c
  let n := Fintype.card (Equiv.Perm ι)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let F : A →ₗ[ℂ] A := (n : ℂ)⁻¹ • ∑ g : Equiv.Perm ι, (orderedSpectrumFibreRelabel g p).toLinearMap
  have heval (x : A) : F x = (n : ℂ)⁻¹ • ∑ g : Equiv.Perm ι, orderedSpectrumFibreRelabel g p x := by
    unfold F
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    rfl
  have hF : i.comp (l.comp F) = F := by
    apply LinearMap.ext
    intro x
    obtain ⟨c, hc⟩ := orderedSpectrumFibre_average_eq_scalar (ι := ι) p x
    have he : i c = F x := by
      rw [heval]
      exact hc
    simp only [LinearMap.comp_apply, ← he, hl']
  have hi : (l.comp F).comp i = LinearMap.id := by
    apply LinearMap.ext
    intro c
    have he : F (i c) = i c := by
      simp only [heval, i, A, Algebra.linearMap_apply, AlgEquiv.commutes, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      rw [show (n : ℂ)⁻¹ * (Fintype.card (Equiv.Perm ι) : ℂ) = 1 from inv_mul_cancel₀ hn, one_smul]
    simp only [LinearMap.comp_apply, he, hl', LinearMap.id_apply]
  have ht : LinearMap.trace ℂ A F = 1 := by
    rw [← hF, LinearMap.trace_comp_comm', hi, LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
  simp only [F, map_smul, map_sum, smul_eq_mul] at ht
  rw [← Fintype.card_perm]
  exact ((inv_mul_eq_one₀ hn).mp ht).symm


variable [Nonempty ι] {S : Type} [CommRing S] [Algebra ℂ S] [IsLocalRing S]

/-- Over every local complex algebra, a permutation of the labels other than the identity has trace
zero on the ordered algebra. -/
theorem trace_relabel_zero (hc : Fintype.card ι = Fintype.card (Cell lam))
    (g : Equiv.Perm ι) (hg : g ≠ 1) (p : ChartRing lam →ₐ[ℂ] S) :
    LinearMap.trace S _ (orderedSpectrumFibreRelabel g p).toLinearMap = 0 := by
  simpa only [Nat.cast_zero] using trace_relabel_of_distinct hc g 0
    (fun q P hi hs => by
      rw [Nat.cast_zero]
      exact trace_relabel_eq_zero_of_distinct hc q P hi hs g hg) p

/-- Over every local complex algebra, the identity has trace `N!` on the ordered algebra, where `N`
is the number of labels. -/
theorem trace_relabel_one (hc : Fintype.card ι = Fintype.card (Cell lam))
    (p : ChartRing lam →ₐ[ℂ] S) :
    LinearMap.trace S _ (orderedSpectrumFibreRelabel (1 : Equiv.Perm ι) p).toLinearMap =
      ((Fintype.card ι).factorial : S) := by
  classical
  apply trace_relabel_of_distinct hc
  intro q P hi hs
  have h := sum_trace_relabel hc q
  rw [Finset.sum_eq_single 1] at h
  · exact h
  · exact fun g _ hg => trace_relabel_eq_zero_of_distinct hc q P hi hs g hg
  · simp

end
end UnionCorr.Plucker
