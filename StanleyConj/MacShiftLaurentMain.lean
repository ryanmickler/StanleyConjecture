import StanleyConj.MacShiftLaurent
import StanleyConj.KnopIntegrality
import StanleyConj.KnopTopPart

/-!
# Theorem 3 of congruences.tex: the Laurent shift isomorphism

This file states and proves Theorem 3 of Mickler's congruences paper
(`mickler_2606_17822v3_thm_3_laurent_shift_iff`): `Σ_ρ a_ρ J_ρ ∈ Λ_{[q±,t±]}` if and only if
`Σ_ρ a_ρ J#_ρ ∈ Λ*_{[q±,t±]}`, where `J_ρ` and `J#_ρ` are the integral Macdonald and integral
shifted Macdonald functions and `Λ_{[q±,t±]}`, `Λ*_{[q±,t±]}` are the (shifted) symmetric functions
with coefficients in `ℚ[q^±, t^±]`. The proof and the lemmas it needs are described in
`MacShiftLaurent.lean`. The theorem is used in `MacSkewDuality.lean`.

Inputs, both proved:
* (K1) `bendali_daddario_2404_03904v2_thm_4_1_shifted_mac_top_part`: the top homogeneous part of
  `J#_μ` is `J_μ(Y)`, proved in `KnopTopPart.lean` (`shiftedMacJ_top_holds`).
* (K2) `knop_q_alg_9603028v1_prop_5_3_integrality`: Knop's integrality, proved in
  `KnopIntegrality.lean` (`knop_q_alg_9603028v1_prop_5_3_integrality_holds`).

**Sources.**
* R. Mickler, *Congruences of shifted Jack Littlewood–Richardson coefficients*, arXiv:2606.17822v3,
  Theorem 3 (`thm:mac-laurent`).
* H. Ben Dali and M. D'Adderio, arXiv:2404.03904v2, Theorem 4.1 (attributed there to Okounkov, with
  Knop and Sahi).
* F. Knop, arXiv:q-alg/9603028v1, §5.
-/

open MvPolynomial SymFun

noncomputable section

namespace MacCongruence

/-! ## The top-degree identification, proved -/

/-- **(K1) Top-degree identification.** For the Macdonald family `P` and the integral shifted
Macdonald functions `J#`, the homogeneous component of degree `|μ|` of `J#_μ` is `J_μ`.

Source: Ben Dali–D'Adderio, arXiv:2404.03904v2, Theorem 4.1, last sentence (the theorem is
attributed there to Okounkov, see also Knop and Sahi): the top homogeneous part of `J*_μ` is
`J_μ(v_1, t^{-1} v_2, t^{-2} v_3, …)`. Their `J*_μ` is shifted symmetric of degree `|μ|`, with
`J*_μ(μ) = (-1)^{|μ|} q^{n(μ')} t^{-2n(μ)} j_μ` and `J*_μ(λ) = 0` for `μ ⊄ λ`. This is the
condition `IsShiftedMacJ.diag` (`uFactor μ * macNorm macQ macT μ`), so their `J*_μ` is `Js μ` by
`isShiftedMacJ_unique`. Rows are numbered from `0`: `Y_i = x_i t^{-i}` is their `v_{i+1} t^{-i}`.
The Lean statement is their last sentence, written in the variables `p°_k`.
Proof: `shiftedMacJ_top_holds` (`KnopTopPart.lean`), through Knop's interpolation polynomial. -/
theorem bendali_daddario_2404_03904v2_thm_4_1_shifted_mac_top_part {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js) (μ : YoungDiagram) :
    weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) μ.size (Js μ) = macJ macQ macT P μ :=
  KnopTopPart.shiftedMacJ_top_holds hP hJs μ

/-! ## Knop's integrality, proved -/

/-- **(K2) Knop's integrality.** Let `f` be a symmetric polynomial in `Y_0, …, Y_{N-1}` over
`ℚ(q,t)`, homogeneous of degree `d`, with coefficients in `ℚ[q^±, t^±]`. Let `g` be a symmetric
polynomial of total degree at most `d` whose homogeneous component of degree `d` is `f`, and which
vanishes at `(q^{μ_i} t^{-i})_{i<N}` for every partition `μ` with `ℓ(μ) ≤ N` and `|μ| < d`. Then
every coefficient of `g` lies in `ℚ[q^±, t^±]`.

Source: F. Knop, arXiv:q-alg/9603028v1, §5, Theorem 5.1, Corollary 5.2(b) and the proof of
Proposition 5.3. The printed Proposition 5.3 is the integrality in `ℤ[q^±, t^±]` of the normalized
`𝓟_λ`. The Lean statement is the step of its proof for a general `f`: `g = Ψ(f)`, and the operators
`Z_i` preserve `ℚ[q^±, t^±]`. The exponents are corrected: Knop prints `t^{binom(n,2)}`, `q^d` and
`M = q^{binom(d,2)}`, and the correct values are `t^{-binom(n,2)}`, `q^{-d}` and `q^{-binom(d,2)}`.
The hypothesis that `f` is symmetric is not needed. Proof: `KnopIntegrality.lean`. -/
theorem knop_q_alg_9603028v1_prop_5_3_integrality {N d : ℕ} {f g : MvPolynomial (Fin N) QQt}
    (hf_symm : f.IsSymmetric) (hf_hom : f.IsHomogeneous d)
    (hf_laurent : ∀ m, coeff m f ∈ laurentQt)
    (hg_symm : g.IsSymmetric) (hg_deg : g.totalDegree ≤ d)
    (hg_top : homogeneousComponent d g = f)
    (hg_van : ∀ μ : YoungDiagram, μ.length ≤ N → μ.size < d →
      eval (fun i : Fin N => macQ ^ μ.rowLen i * macT ^ (-((i : ℕ) : ℤ))) g = 0) :
    ∀ m, coeff m g ∈ laurentQt :=
  knop_q_alg_9603028v1_prop_5_3_integrality_holds hf_symm hf_hom hf_laurent hg_symm hg_deg hg_top hg_van

/-! ## Shifted symmetric functions determined by their top part -/

/-- Let `F ∈ Λ*` have degree at most `d`, with Laurent homogeneous component of degree `d`, and
vanish at `q^μ` for every `μ` with `|μ| < d`. Then `F ∈ Λ*_{[q±,t±]}`. In `d` variables,
`φ_d(F)` is the polynomial `g` of (K2) for `f = toPoly d` of the top part. -/
theorem isLaurentSF_of_top {F : SymFun QQt} {d : ℕ} (hF : DegLE F d)
    (htop : IsLaurentSF (weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) d F))
    (hvan : ∀ μ : YoungDiagram, μ.size < d → shiftedEval μ F = 0) : IsLaurentSF F := by
  have hTF : DegLE (constShift (rhoPowerSum d) F) d := degLE_constShift _ hF
  have hg := knop_q_alg_9603028v1_prop_5_3_integrality (N := d) (d := d)
    (f := toPoly d (weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) d F))
    (g := toPoly d (constShift (rhoPowerSum d) F))
    (ShiftedInterp.isSymmetric_toPoly d _)
    (isHomogeneous_toPoly d (weightedHomogeneousComponent_isWeightedHomogeneous d F))
    (toPoly_mem_laurentPoly d htop)
    (ShiftedInterp.isSymmetric_toPoly d _) (ShiftedInterp.totalDegree_toPoly_le hTF)
    (by rw [← toPoly_weightedHomogeneousComponent, weightedHomogeneousComponent_constShift _ hF])
    (fun μ hμ hμd => by
      rw [← hvan μ hμd, ← eval_knopPoint hμ]
      rfl)
  have hT : IsLaurentSF (constShift (rhoPowerSum d) F) := isLaurentSF_of_toPoly hTF hg
  rw [← constShift_neg_constShift (rhoPowerSum d) F]
  exact constShift_mem_laurentPoly (fun k => neg_mem (rhoPowerSum_mem d k)) hT

/-! ## Theorem 3 -/

/-- The degree-`d` part of `Σ_{ρ ∈ s} a_ρ J_ρ` is `Σ_{ρ ∈ s, |ρ| = d} a_ρ J_ρ`. -/
theorem weightedHomogeneousComponent_sum_macJ {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (s : Finset YoungDiagram) (a : YoungDiagram → QQt) (d : ℕ) :
    weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) d (∑ ρ ∈ s, a ρ • macJ macQ macT P ρ) =
      ∑ ρ ∈ s.filter (fun ρ => ρ.size = d), a ρ • macJ macQ macT P ρ := by
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [map_smul]
  split_ifs with h
  · rw [← h, IsWeightedHomogeneous.weightedHomogeneousComponent_same (isHomogeneous_macJ hP ρ)]
  · rw [IsWeightedHomogeneous.weightedHomogeneousComponent_ne d (isHomogeneous_macJ hP ρ)
      (Ne.symm h), smul_zero]

/-- Theorem 3, forward direction, in one degree: if every `ρ ∈ s` has `|ρ| = d` and
`Σ_{ρ ∈ s} a_ρ J_ρ` is Laurent, so is `Σ_{ρ ∈ s} a_ρ J#_ρ`. -/
theorem shift_isLaurent_of_size_eq {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js) (s : Finset YoungDiagram)
    (a : YoungDiagram → QQt) (d : ℕ) (hs : ∀ ρ ∈ s, ρ.size = d)
    (h : IsLaurentSF (∑ ρ ∈ s, a ρ • macJ macQ macT P ρ)) :
    IsLaurentSF (∑ ρ ∈ s, a ρ • Js ρ) := by
  refine isLaurentSF_of_top (d := d) ?_ ?_ ?_
  · rw [ShiftedInterp.degLE_iff_mem]
    refine Submodule.sum_mem _ fun ρ hρ => Submodule.smul_mem _ _ ?_
    rw [← ShiftedInterp.degLE_iff_mem, ← hs ρ hρ]
    exact hJs.deg ρ
  · have e : weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) d (∑ ρ ∈ s, a ρ • Js ρ) =
        ∑ ρ ∈ s, a ρ • macJ macQ macT P ρ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      rw [map_smul, ← hs ρ hρ, bendali_daddario_2404_03904v2_thm_4_1_shifted_mac_top_part hP hJs ρ]
    rw [e]
    exact h
  · intro μ hμ
    rw [map_sum]
    refine Finset.sum_eq_zero fun ρ hρ => ?_
    rw [map_smul, hJs.vanish ρ μ (fun hμρ => by rw [hμρ, hs ρ hρ] at hμ; exact lt_irrefl d hμ)
      (by rw [hs ρ hρ]; exact hμ.le), smul_zero]

/-- Theorem 3 of congruences.tex, forward direction: for a finite set `s` of partitions and
coefficients `a_ρ`, if `Σ_{ρ ∈ s} a_ρ J_ρ ∈ Λ_{[q±,t±]}`, then
`Σ_{ρ ∈ s} a_ρ J#_ρ ∈ Λ*_{[q±,t±]}`. -/
theorem shift_isLaurent_forward {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js) (s : Finset YoungDiagram)
    (a : YoungDiagram → QQt) (h : IsLaurentSF (∑ ρ ∈ s, a ρ • macJ macQ macT P ρ)) :
    IsLaurentSF (∑ ρ ∈ s, a ρ • Js ρ) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := YoungDiagram.size) (t := s.image YoungDiagram.size)
    (fun ρ hρ => Finset.mem_image_of_mem _ hρ)]
  refine isLaurentSF_iff.mpr (sum_mem fun d _ => isLaurentSF_iff.mp ?_)
  refine shift_isLaurent_of_size_eq hP hJs _ a d (fun ρ hρ => (Finset.mem_filter.mp hρ).2) ?_
  rw [← weightedHomogeneousComponent_sum_macJ hP]
  exact isLaurentSF_weightedHomogeneousComponent h d

/-- Theorem 3 of congruences.tex, converse direction: for every `D` and every finite set `s` of
partitions with `|ρ| < D` for all `ρ ∈ s`, if `Σ_{ρ ∈ s} a_ρ J#_ρ ∈ Λ*_{[q±,t±]}`, then
`Σ_{ρ ∈ s} a_ρ J_ρ ∈ Λ_{[q±,t±]}`. -/
theorem shift_isLaurent_converse {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js) (a : YoungDiagram → QQt) :
    ∀ (D : ℕ) (s : Finset YoungDiagram), (∀ ρ ∈ s, ρ.size < D) →
      IsLaurentSF (∑ ρ ∈ s, a ρ • Js ρ) → IsLaurentSF (∑ ρ ∈ s, a ρ • macJ macQ macT P ρ) := by
  classical
  intro D
  induction D with
  | zero =>
    intro s hs _
    rw [Finset.sum_eq_zero fun ρ hρ => absurd (hs ρ hρ) (Nat.not_lt_zero _)]
    exact zero_mem (laurentPoly ℕ+)
  | succ D ih =>
    intro s hs h
    have htop : IsLaurentSF
        (∑ ρ ∈ s.filter (fun ρ => ρ.size = D), a ρ • macJ macQ macT P ρ) := by
      have e : weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) D (∑ ρ ∈ s, a ρ • Js ρ) =
          ∑ ρ ∈ s.filter (fun ρ => ρ.size = D), a ρ • macJ macQ macT P ρ := by
        rw [map_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        rw [map_smul]
        split_ifs with hρD
        · rw [← hρD, bendali_daddario_2404_03904v2_thm_4_1_shifted_mac_top_part hP hJs ρ]
        · have hlt : ρ.size < D := by
            have := hs ρ hρ
            omega
          rw [weightedHomogeneousComponent_eq_zero_of_degLE (hJs.deg ρ) hlt, smul_zero]
      rw [← e]
      exact isLaurentSF_weightedHomogeneousComponent h D
    have h1 := shift_isLaurent_forward hP hJs _ a htop
    have h2 : IsLaurentSF (∑ ρ ∈ s.filter (fun ρ => ¬ ρ.size = D), a ρ • Js ρ) := by
      have e : ∑ ρ ∈ s.filter (fun ρ => ¬ ρ.size = D), a ρ • Js ρ =
          ∑ ρ ∈ s, a ρ • Js ρ - ∑ ρ ∈ s.filter (fun ρ => ρ.size = D), a ρ • Js ρ := by
        rw [← Finset.sum_filter_add_sum_filter_not s (fun ρ => ρ.size = D)]
        abel
      rw [e]
      exact sub_mem (isLaurentSF_iff.mp h) (isLaurentSF_iff.mp h1)
    have h3 := ih _ (fun ρ hρ => by
      obtain ⟨hρs, hρD⟩ := Finset.mem_filter.mp hρ
      have := hs ρ hρs
      omega) h2
    rw [← Finset.sum_filter_add_sum_filter_not s (fun ρ => ρ.size = D)]
    exact add_mem (isLaurentSF_iff.mp htop) (isLaurentSF_iff.mp h3)

/-- **Theorem 3 of congruences.tex (Laurent shift isomorphism).**
`Σ_ρ a_ρ J_ρ ∈ Λ_{[q±,t±]}` if and only if `Σ_ρ a_ρ J#_ρ ∈ Λ*_{[q±,t±]}`. -/
theorem mickler_2606_17822v3_thm_3_laurent_shift_iff {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js) (s : Finset YoungDiagram)
    (a : YoungDiagram → QQt) :
    IsLaurentSF (∑ ρ ∈ s, a ρ • macJ macQ macT P ρ) ↔ IsLaurentSF (∑ ρ ∈ s, a ρ • Js ρ) :=
  ⟨shift_isLaurent_forward hP hJs s a,
    shift_isLaurent_converse hP hJs a (s.sup YoungDiagram.size + 1) s
      fun _ hρ => Nat.lt_succ_of_le (Finset.le_sup hρ)⟩

end MacCongruence
