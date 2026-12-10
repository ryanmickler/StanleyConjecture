import StanleyConj.GeoClassWalls

/-!
# The reverse walls of the multidegrees `𝒞(𝒩)` and `𝒞(𝒫)`

This file proves the reverse walls of the multidegrees by taking the parts of lowest degree of
the reverse walls (KW4) of the `K`-polynomials (`kwall_N_reverse`, `kwall_P_reverse`). The method is
`positivity_notes.md` (`stanley/hidden_structure_2/`, version of 10 December 2026), §17,
Remark 17.5, ours and unpublished. For `n = m + 1 ≥ 3` and the box `(a, c)`, modulo `t_ac - β`,
`𝒞(𝒩_{m+1}) ≡ ∏_{cross} t_ij · ι(𝒞(𝒩_m))`, and the same for `𝒫`, where the cross is the boxes in
row `a` or column `c`, and `ι = rename (skipVar a c)` sends the variables of the lattice of size `m`
to those of the lattice without row `a` and column `c`.

Method. By (KW4) and `kPush_eq_altSum_of_kSumAt`, the image of `𝒦(𝒫_{m+1})` under
`ρ = projW (t_ac - β) (col c)` is `altSum` over the cross applied to the image of `𝒦(𝒫_m)` under
`ρ ∘ skipW a c`. The moments of the latter are the images under
`linMap (ρ ∘ skipW a c) = linMap ρ ∘ ι` (`linMap_comp_skipW`) of the moments of `𝒦(𝒫_m)`, which
vanish below `m² + 1` (`kMoment_P`). By `mom_altSum` with the `2m + 1` boxes of the cross, the
image of the moment of `𝒦(𝒫_{m+1})` at `(m+1)² + 1` is the image of the product, and
`linMap_projW_mem_span` gives the congruence.

Notation of `GeoVarieties.lean`: the weight group `Wt n` is free on `row_i`, `col_j` and `β`,
`t_ij = row_i + col_j`, and `𝒞(𝒩_n)`, `𝒞(𝒫_n)` are the multidegrees of the varieties `𝒩` and `𝒫`
of size `n`.
-/

open MvPolynomial

namespace Geo

noncomputable section

namespace ClassWallsReverse

theorem skipVar_eq_skipBasis {m : ℕ} (a c : Fin (m + 1)) : skipVar a c = skipBasis a c := by
  funext b
  cases b <;> rfl

/-- The embedding `skipW a c` of `Wt m` into `Wt (m + 1)` sends each basis element `b` of `Wt m`
to the basis element `skipVar a c b`. -/
theorem skipW_single {m : ℕ} (a c : Fin (m + 1)) (b : GBasis m) :
    skipW a c (Finsupp.single b 1) = Finsupp.single (skipVar a c b) 1 := by
  rw [skipVar_eq_skipBasis]
  simp [skipW, Finsupp.mapDomain_single]

/-- The cross of `(a, c)` has `2m + 1` boxes. -/
theorem card_cross {m : ℕ} (a c : Fin (m + 1)) :
    (Finset.univ.filter (InCross a c)).card = 2 * m + 1 := by
  have h : Finset.univ.filter (InCross a c) =
      (Finset.univ.filter (fun b : Fin (m + 1) × Fin (m + 1) => b.1 = a)) ∪
        (Finset.univ.filter (fun b : Fin (m + 1) × Fin (m + 1) => b.2 = c)) := by
    ext b; simp [InCross]
  rw [h]
  have := Finset.card_union_add_card_inter
    (Finset.univ.filter (fun b : Fin (m + 1) × Fin (m + 1) => b.1 = a))
    (Finset.univ.filter (fun b : Fin (m + 1) × Fin (m + 1) => b.2 = c))
  have h1 : (Finset.univ.filter (fun b : Fin (m + 1) × Fin (m + 1) => b.1 = a)).card = m + 1 := by
    have : Finset.univ.filter (fun b : Fin (m + 1) × Fin (m + 1) => b.1 = a) =
        ({a} : Finset (Fin (m + 1))) ×ˢ Finset.univ := by
      ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, and_true]
    rw [this, Finset.card_product]; simp
  have h2 : (Finset.univ.filter (fun b : Fin (m + 1) × Fin (m + 1) => b.2 = c)).card = m + 1 := by
    have : Finset.univ.filter (fun b : Fin (m + 1) × Fin (m + 1) => b.2 = c) =
        Finset.univ ×ˢ ({c} : Finset (Fin (m + 1))) := by
      ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton]
    rw [this, Finset.card_product]; simp
  have h3 : (Finset.univ.filter (fun b : Fin (m + 1) × Fin (m + 1) => b.1 = a)) ∩
      (Finset.univ.filter (fun b : Fin (m + 1) × Fin (m + 1) => b.2 = c)) = {(a, c)} := by
    ext b; simp [Prod.ext_iff]
  rw [h1, h2, h3, Finset.card_singleton] at this
  omega

/-- The cross as written in (KW4). -/
theorem cross_eq {m : ℕ} (a c : Fin (m + 1)) :
    Finset.univ.filter (InCross a c) =
      Finset.univ.filter (fun b : Fin (m + 1) × Fin (m + 1) => b.1 = a ∨ b.2 = c) := by
  ext b; simp [InCross]

/-- The image of a finitely supported `K`-polynomial has finite support. -/
theorem kPush_support_finite {G σ M : Type*} [Fintype σ] [DecidableEq σ] [AddCommGroup M]
    (ρ : (G →₀ ℤ) →+ M) (w : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ))
    (hfin : (Function.support (kPoly w I)).Finite) :
    (Function.support (kPush ρ w I)).Finite := by
  classical
  refine (hfin.image ρ).subset fun δ hδ => ?_
  by_contra h
  apply hδ
  unfold kPush
  apply finsum_eq_zero_of_forall_eq_zero
  intro γ
  rw [finsum_eq_if]
  split_ifs with hγ
  · by_contra h'
    exact h ⟨γ, h', hγ⟩
  · rfl

/-- `(-1)^{N+k}/(N+k)! · (-1)^k (N+k)!/N! = (-1)^N/N!`. -/
theorem scalar_id (N k : ℕ) :
    ((-1 : ℚ) ^ (N + k) / ((N + k).factorial : ℚ)) *
        ((-1 : ℚ) ^ k * ((N + k).descFactorial k : ℚ)) =
      (-1 : ℚ) ^ N / (N.factorial : ℚ) := by
  have hfact : ((N.factorial : ℚ)) * ((N + k).descFactorial k : ℚ) = (N + k).factorial := by
    have := Nat.factorial_mul_descFactorial (n := N + k) (k := k) (by omega)
    rw [Nat.add_sub_cancel] at this
    exact_mod_cast this
  have hsign : (-1 : ℚ) ^ (N + k) * (-1) ^ k = (-1) ^ N := by
    rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  have hN : (N.factorial : ℚ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  have hD : ((N + k).descFactorial k : ℚ) ≠ 0 := by
    have : (N + k).descFactorial k ≠ 0 := fun h => by
      have := Nat.descFactorial_eq_zero_iff_lt.mp h
      omega
    exact_mod_cast this
  rw [← hfact, ← hsign]
  field_simp

end ClassWallsReverse

open ClassWallsReverse

/-- `linMap (ρ ∘ skipW a c) = linMap ρ ∘ ι`. -/
theorem linMap_comp_skipW {m : ℕ} (ρ : Wt (m + 1) →+ Wt (m + 1)) (a c : Fin (m + 1)) :
    linMap (ρ.comp (skipW a c)) = (linMap ρ).comp (rename (skipVar a c)) := by
  apply MvPolynomial.algHom_ext
  intro b
  simp only [linMap, AlgHom.comp_apply, aeval_X, rename_X, AddMonoidHom.comp_apply, skipW_single]

/-- **Reverse wall for `𝒞(𝒩)`.** For `n = m + 1 ≥ 3`, modulo `t_ac - β`,
`𝒞(𝒩_{m+1}) ≡ ∏_{cross} t_ij · ι(𝒞(𝒩_m))`. -/
theorem classN_reverse_wall {m : ℕ} (hm : 2 ≤ m) (a c : Fin (m + 1)) :
    classN (m + 1) - (∏ b ∈ Finset.univ.filter (InCross a c), lin (tt b.1 b.2)) *
        rename (skipVar a c) (classN m) ∈ Ideal.span {lin (tt a c - bet)} := by
  classical
  have hm1 : 2 ≤ m + 1 := by omega
  set ρ : Wt (m + 1) →+ Wt (m + 1) := projW (tt a c - bet) (.col c)
  set s := Finset.univ.filter (InCross a c) with hs
  set w' : Fin (m + 1) × Fin (m + 1) → Wt (m + 1) := fun b => ρ (tt b.1 b.2)
  set g := kPush (ρ.comp (skipW a c)) wN (Nideal m)
  have hfin : (Function.support (kPoly wN (Nideal m))).Finite :=
    kPoly_support_finite _ wN_positive _ Nideal_homogeneous
  have hfin1 : (Function.support (kPoly wN (Nideal (m + 1)))).Finite :=
    kPoly_support_finite _ wN_positive _ Nideal_homogeneous
  have hgfin : (Function.support g).Finite := kPush_support_finite _ _ _ hfin
  -- (KW4) as an identity of functions
  have hK : kPush ρ wN (Nideal (m + 1)) = altSum w' s g := by
    refine kPush_eq_altSum_of_kSumAt ρ wN wN_positive (Nideal (m + 1)) Nideal_homogeneous
      w' s g hgfin ?_
    rw [kwall_N_reverse hm a c, KWReverse.kSumAt_eq _ _ _ hfin, hs, cross_eq]
  have hmomg : ∀ j, mom g j = linMap ρ (rename (skipVar a c) (kMoment wN (Nideal m) j)) := by
    intro j
    rw [← AlgHom.comp_apply, ← linMap_comp_skipW, kMoment_eq_mom]
    exact mom_push _ _ hfin j
  obtain ⟨hNm0, hNm⟩ := kMoment_N m hm
  obtain ⟨hNm10, hNm1⟩ := kMoment_N (m + 1) hm1
  have hc : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
  rw [hc] at hNm10 hNm1
  have hg0 : ∀ i < m ^ 2, mom g i = 0 := fun i hi => by
    rw [hmomg, hNm0 i hi, map_zero, map_zero]
  have halt := (mom_altSum w' s g hgfin (m ^ 2) hg0).2
  have hpush : ∀ k, mom (kPush ρ wN (Nideal (m + 1))) k =
      linMap ρ (kMoment wN (Nideal (m + 1)) k) := fun k => mom_push _ _ hfin1 k
  rw [hs, card_cross, ← hs, ← hK, hpush] at halt
  apply linMap_projW_mem_span (tt a c - bet) (.col c)
  rw [map_sub, map_mul, map_prod, classN, classN, mdeg_eq_of_moments _ _ _ hNm10 hNm1,
    mdeg_eq_of_moments _ _ _ hNm0 hNm, map_smul, halt, map_smul, map_smul, ← hmomg]
  simp_rw [linMap_lin]
  rw [smul_smul, scalar_id, mul_smul_comm, sub_self]

/-- **Reverse wall for `𝒞(𝒫)`.** For `n = m + 1 ≥ 3`, modulo `t_ac - β`,
`𝒞(𝒫_{m+1}) ≡ ∏_{cross} t_ij · ι(𝒞(𝒫_m))`. -/
theorem classP_reverse_wall {m : ℕ} (hm : 2 ≤ m) (a c : Fin (m + 1)) :
    classP (m + 1) - (∏ b ∈ Finset.univ.filter (InCross a c), lin (tt b.1 b.2)) *
        rename (skipVar a c) (classP m) ∈ Ideal.span {lin (tt a c - bet)} := by
  classical
  have hm1 : 2 ≤ m + 1 := by omega
  set ρ : Wt (m + 1) →+ Wt (m + 1) := projW (tt a c - bet) (.col c)
  set s := Finset.univ.filter (InCross a c) with hs
  set w' : Fin (m + 1) × Fin (m + 1) → Wt (m + 1) := fun b => ρ (tt b.1 b.2)
  set g := kPush (ρ.comp (skipW a c)) wP (Pideal m)
  have hfin : (Function.support (kPoly wP (Pideal m))).Finite :=
    kPoly_support_finite _ (wP_positive hm) _ Pideal_homogeneous
  have hfin1 : (Function.support (kPoly wP (Pideal (m + 1)))).Finite :=
    kPoly_support_finite _ (wP_positive hm1) _ Pideal_homogeneous
  have hgfin : (Function.support g).Finite := kPush_support_finite _ _ _ hfin
  -- (KW4) as an identity of functions
  have hK : kPush ρ wP (Pideal (m + 1)) = altSum w' s g := by
    refine kPush_eq_altSum_of_kSumAt ρ wP (wP_positive hm1) (Pideal (m + 1)) Pideal_homogeneous
      w' s g hgfin ?_
    rw [kwall_P_reverse hm a c, KWReverse.kSumAt_eq _ _ _ hfin, hs, cross_eq]
  have hmomg : ∀ j, mom g j = linMap ρ (rename (skipVar a c) (kMoment wP (Pideal m) j)) := by
    intro j
    rw [← AlgHom.comp_apply, ← linMap_comp_skipW, kMoment_eq_mom]
    exact mom_push _ _ hfin j
  obtain ⟨hPm0, hPm⟩ := kMoment_P m hm
  obtain ⟨hPm10, hPm1⟩ := kMoment_P (m + 1) hm1
  have hc : (m + 1) ^ 2 + 1 = m ^ 2 + 1 + (2 * m + 1) := by ring
  rw [hc] at hPm10 hPm1
  have hg0 : ∀ i < m ^ 2 + 1, mom g i = 0 := fun i hi => by
    rw [hmomg, hPm0 i hi, map_zero, map_zero]
  have halt := (mom_altSum w' s g hgfin (m ^ 2 + 1) hg0).2
  have hpush : ∀ k, mom (kPush ρ wP (Pideal (m + 1))) k =
      linMap ρ (kMoment wP (Pideal (m + 1)) k) := fun k => mom_push _ _ hfin1 k
  rw [hs, card_cross, ← hs, ← hK, hpush] at halt
  apply linMap_projW_mem_span (tt a c - bet) (.col c)
  rw [map_sub, map_mul, map_prod, classP, classP, mdeg_eq_of_moments _ _ _ hPm10 hPm1,
    mdeg_eq_of_moments _ _ _ hPm0 hPm, map_smul, halt, map_smul, map_smul, ← hmomg]
  simp_rw [linMap_lin]
  rw [smul_smul, scalar_id, mul_smul_comm, sub_self]

end

end Geo
