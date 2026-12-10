import StanleyConj.GeoClassWallsReverse
import StanleyConj.GeoTheorem1

/-!
# The identification `𝒞(𝒫) = ε P_C`

This file identifies the class `𝒞(𝒫)` with the polynomial `ε P_C` by the walls of both sides. It
is the second half of Proposition `geo:prop:P` of the draft, proved by walls instead of the
fixed-point formula, and it gives the nonnegativity of `P_C`.

**Sources.** Ours and unpublished. The draft is `geo_section_draft.tex` (version of 5 December 2026,
in `stanley/hidden_structure_2/` of the worktree `subdivision-content-extraction-5ccead`), the draft
section "Stanley non-negativity via geometry".

The notation (`𝒫`, `t_ij = row_i + col_j`,
`β`, `hookLp`, `𝔤^J_n`) is that of `GeoVarieties.lean` and `GeoPolynomials.lean`. The sign is
`ε = (-1)^{C(n,2)}` (`eps`), and `P_C = ∏_b hookU_b · (hookLp 𝔤^J_n - hookLp + β)` (`PC`,
`GeoPolynomials.lean`). In the unsigned form of `GeoJackPoly.lean` it
reads `𝒞(𝒫) = PuF n`, where `PuF n = ∏_{i,j} t_ij · (hookLp 𝔤^J_n - hookLp + β)` (and
`P_C = ε PuF n`, `PC_eq_eps_mul`).

* `n = 2` (`classP_two`, `PuF_two`): `𝒦(𝒫_2) = ∏_{i,j} (1 - e^{β - t_ij}) · (1 - e^{t_00 + t_11})`
  (`kPoly_Pideal_two`), so `𝒞(𝒫_2) = ∏_{i,j} (β - t_ij) · (t_00 + t_11)`, and this is `PuF 2`.
* `n = m + 1 ≥ 3` (`classP_eq_of_PuF`): let `p` be the polynomial with image `PuF n`. The
  difference `𝒞(𝒫) - p` is homogeneous of degree `n² + 1` (`classP_isHomogeneous`,
  `exists_poly_PuF`). By the lattice walls and the pivot wall of both sides
  (`classP_lattice_wall`, `classP_pivot_wall`, `WuF_lattice_wall`, `PuF_lattice_wall`,
  `PuF_pivot_wall`) it lies in `(t_ij)` for every box and in `(hookLp)`. By the reverse walls of
  both sides at the box `(0, 0)` and the case `m`, it lies in `(t_00 - β)`. These `n² + 2` linear
  forms are pairwise non-proportional, so the difference is `0` (`eq_zero_of_mem_span_of_lt`).

With Theorem 1 (`classP_nonneg`) this proves `PCNonneg n` (`PC_nonneg`).
-/

open MvPolynomial

namespace Geo

noncomputable section

namespace Identification

/-- The linear form of a nonzero `γ` is nonzero: its coefficient on `X v` is `γ v`. -/
theorem lin_ne_zero {G : Type*} [DecidableEq G] {γ : G →₀ ℤ} (h : γ ≠ 0) : lin γ ≠ 0 := by
  obtain ⟨v, hv⟩ := Finsupp.ne_iff.mp h
  intro h0
  have := JackPoly.coeff_lin γ v
  rw [h0, coeff_zero] at this
  exact hv (by simpa using (by exact_mod_cast this.symm : γ v = 0))

/-- The `(m + 1)² + 2` linear forms `t_00 - β`, `hookLp (m + 1)` and `t_ij`, indexed by
`Option (Option (Fin (m + 1) × Fin (m + 1)))`. -/
def ellRev {m : ℕ} :
    Option (Option (Fin (m + 1) × Fin (m + 1))) → MvPolynomial (GBasis (m + 1)) ℚ
  | none => lin (tt 0 0 - bet)
  | some none => lin (hookLp (m + 1))
  | some (some b) => lin (tt b.1 b.2)

open JackPoly in
/-- The forms `ellRev` are nonzero and pairwise non-proportional for `m ≥ 1`: `tt_hookLp_pairwise`,
the `β`-coefficient of `t_00 - β` against `t_ij`, and its row-`1` coefficient against `hookLp`. -/
theorem ellRev_pairwise {m : ℕ} (hm : 1 ≤ m) :
    (∀ o, ellRev (m := m) o ≠ 0) ∧
      ∀ o o', o ≠ o' → ∀ c : ℚ, ellRev (m := m) o ≠ C c * ellRev o' := by
  have hpw := tt_hookLp_pairwise (n := m + 1) (by omega)
  have h01 : (0 : Fin (m + 1)) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  refine ⟨fun o => ?_, fun o o' hoo c h => ?_⟩
  · rcases o with _ | o
    · exact JackWalls.lin_tt_sub_bet_ne_zero 0 0
    · rcases o with _ | b
      · exact hpw.1 none
      · exact hpw.1 (some b)
  · have hc := fun v => congrArg (coeff (Finsupp.single v 1)) h
    simp only [coeff_C_mul] at hc
    rcases o with _ | o <;> rcases o' with _ | o'
    · exact hoo rfl
    · rcases o' with _ | b'
      · have h1 := hc (.row ⟨1, by omega⟩)
        have h2 := hc .beta
        simp [ellRev, coeff_lin, tt_apply_row, hookLp_apply_row, tt_apply_beta,
          hookLp_apply_beta, Finsupp.sub_apply, bet, h01] at h1 h2
        rw [← h1, zero_mul] at h2
        exact one_ne_zero h2
      · have h2 := hc .beta
        simp [ellRev, coeff_lin, tt_apply_beta, Finsupp.sub_apply, bet] at h2
    · rcases o with _ | b
      · have h1 := hc (.row ⟨1, by omega⟩)
        simp [ellRev, coeff_lin, tt_apply_row, hookLp_apply_row, Finsupp.sub_apply, bet, h01] at h1
      · have h1 := hc (.row b.1)
        have h2 := hc .beta
        simp [ellRev, coeff_lin, tt_apply_row, tt_apply_beta, Finsupp.sub_apply, bet] at h1 h2
        rw [h2, ite_self] at h1
        exact one_ne_zero h1
    · rcases o with _ | b <;> rcases o' with _ | b'
      · exact hoo rfl
      · exact hpw.2 none (some b') (by simp) c h
      · exact hpw.2 (some b) none (by simp) c h
      · exact hpw.2 (some b) (some b') (fun e => hoo (by rw [e])) c h

end Identification

open Identification

/-- `𝒞(𝒫_2) = ∏_{i,j} (β - t_ij) · (t_00 + t_11)`. -/
theorem classP_two :
    classP 2 = (∏ m ∈ coordsB2, lin (wP m)) * lin (tt 0 0 + tt 1 1 : Wt 2) := by
  set v : Wt 2 := tt 0 0 + tt 1 1 with hv
  set δ0 : Wt 2 → ℤ := fun γ => if γ = 0 then 1 else 0 with hδ0
  have hδ0f : (Function.support δ0).Finite :=
    (Set.finite_singleton (0 : Wt 2)).subset fun γ hγ => by
      by_contra h
      exact hγ (by simp [hδ0, Set.mem_singleton_iff.not.mp h])
  have hk5 : kStep5 = dOp v δ0 := by
    funext γ
    simp only [kStep5, dOp, hδ0, hv, sub_eq_zero]
  obtain ⟨h1l, h1⟩ := mom_dOp v δ0 hδ0f 0 (fun i hi => absurd hi (Nat.not_lt_zero i))
  have hm0 : mom δ0 0 = 1 := by rw [hδ0, mom_delta]; simp
  rw [← hk5] at h1l h1
  rw [hm0] at h1
  obtain ⟨hlow, htop⟩ := mom_altSum wP coordsB2 kStep5 kStep5_support 1 h1l
  have hcard : coordsB2.card = 4 := rfl
  rw [hcard] at hlow htop
  have hK : ∀ k, kMoment wP (Pideal 2) k = mom (altSum wP coordsB2 kStep5) k := fun k => by
    rw [kMoment_eq_mom, kPoly_Pideal_two]
  have h5 : kMoment wP (Pideal 2) 5 = (-120 : ℚ) • ((∏ m ∈ coordsB2, lin (wP m)) * lin v) := by
    rw [hK, htop, h1]
    simp [Nat.descFactorial]
    norm_num
  have hne : kMoment wP (Pideal 2) 5 ≠ 0 := by
    rw [h5]
    refine smul_ne_zero (by norm_num) (mul_ne_zero ?_ (lin_ne_zero zero_ne_tt_two.symm))
    rw [Finset.prod_ne_zero_iff]
    intro m hm
    simp only [coordsB2, Finset.mem_insert, Finset.mem_singleton] at hm
    refine lin_ne_zero fun h => ?_
    have := congrArg (· GBasis.beta) h
    rcases hm with rfl | rfl | rfl | rfl <;>
      simp [wP, bet, tt, row, col, Finsupp.single_apply] at this
  rw [classP, mdeg_eq_of_moments wP (Pideal 2) 5 (fun k hk => by rw [hK]; exact hlow k hk) hne,
    h5, smul_smul]
  norm_num [Nat.factorial]

/-- `PuF 2 = ∏_{i,j} (β - t_ij) · (t_00 + t_11)`. -/
theorem PuF_two :
    algebraMap _ (SymFrac 2) ((∏ m ∈ coordsB2, lin (wP m)) * lin (tt 0 0 + tt 1 1 : Wt 2)) =
      PuF 2 := by
  have e0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hnz : ∀ i j : Fin 2, algebraMap (MvPolynomial (GBasis 2) ℚ) (SymFrac 2) (X (.row i)) +
      algebraMap (MvPolynomial (GBasis 2) ℚ) (SymFrac 2) (X (.col j)) ≠ 0 := fun i j => by
    have := JackWalls.alg_ne_zero (JackWalls.lin_tt_ne_zero i j)
    rwa [JackWalls.lin_tt, map_add] at this
  have hc : algebraMap (MvPolynomial (GBasis 2) ℚ) (SymFrac 2) (X (.col 0)) -
      algebraMap (MvPolynomial (GBasis 2) ℚ) (SymFrac 2) (X (.col 1)) ≠ 0 := by
    rw [← map_sub]
    exact JackWalls.alg_ne_zero (JackWalls.ne_zero_of_eval_pt (by simp [JackWalls.pt]))
  have hc' : algebraMap (MvPolynomial (GBasis 2) ℚ) (SymFrac 2) (X (.col 1)) -
      algebraMap (MvPolynomial (GBasis 2) ℚ) (SymFrac 2) (X (.col 0)) ≠ 0 := by
    rw [← neg_sub]; exact neg_ne_zero.mpr hc
  have h00 := hnz 0 0
  have h01 := hnz 0 1
  have h10 := hnz 1 0
  have h11 := hnz 1 1
  simp only [PuF, gJ, linF, coordsB2, wP, hookLp_two, Fin.sum_univ_two, Fin.prod_univ_two,
    Fintype.prod_prod_type, e0, e1, Finset.prod_singleton]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  simp only [JackPoly.lin_add, JackPoly.lin_sub, JackWalls.lin_tt, JackWalls.lin_col,
    JackWalls.lin_bet, map_add, map_sub, map_mul]
  field_simp
  ring

variable {n : ℕ}

/-- **`𝒞(𝒫) = PuF n`**, for the polynomial `p` with image `PuF n`. -/
theorem classP_eq_of_PuF (hn : 2 ≤ n) (p : MvPolynomial (GBasis n) ℚ)
    (hp : algebraMap _ (SymFrac n) p = PuF n) : classP n = p := by
  induction n, hn using Nat.le_induction with
  | base =>
    apply IsFractionRing.injective (MvPolynomial (GBasis 2) ℚ) (SymFrac 2)
    rw [hp, classP_two, PuF_two]
  | succ m hm ih =>
    obtain ⟨p', -, hp'⟩ := exists_poly_PuF m
    have hcm : classP m = p' := ih p' hp'
    obtain ⟨q, -, hq⟩ := exists_poly_WuF (m + 1)
    obtain ⟨p0, hp0h, hp0⟩ := exists_poly_PuF (m + 1)
    have hpp0 : p = p0 := IsFractionRing.injective (MvPolynomial (GBasis (m + 1)) ℚ)
      (SymFrac (m + 1)) (hp.trans hp0.symm)
    have hm2 : 2 ≤ m + 1 := by omega
    rw [← sub_eq_zero]
    have hD : (classP (m + 1) - p).IsHomogeneous ((m + 1) ^ 2 + 1) :=
      (classP_isHomogeneous (m + 1) hm2).sub (hpp0 ▸ hp0h)
    refine eq_zero_of_mem_span_of_lt Finset.univ ellRev
      (fun o _ => by rcases o with _ | _ | b <;> exact JackPoly.lin_isHomogeneous _)
      (fun o _ => (ellRev_pairwise (by omega)).1 o)
      (fun o _ o' _ hoo => (ellRev_pairwise (by omega)).2 o o' hoo)
      _ _ hD (by simp [Fintype.card_option, sq]) ?_
    intro o _
    rcases o with _ | _ | ⟨a, c⟩
    · -- the reverse walls at the box `(0, 0)`
      have h1 := classP_reverse_wall hm 0 0
      have h2 := PuF_reverse_wall 0 0 p p' hp hp'
      rw [hcm] at h1
      have := Ideal.sub_mem _ h1 h2
      simp only [ellRev]
      convert this using 1
      ring
    · -- the pivot walls
      have h1 := classP_pivot_wall hm2
      have h2 := PuF_pivot_wall p q hp hq
      have := Ideal.sub_mem _ h1 h2
      simp only [ellRev]
      convert this using 1
      ring
    · -- the lattice walls at the box `(a, c)`
      have h1 := classP_lattice_wall hm2 a c
      have h2 := WuF_lattice_wall a c q hq
      have h3 := PuF_lattice_wall a c p q hp hq
      have := Ideal.sub_mem _
        (Ideal.sub_mem _ h1 (Ideal.mul_mem_left _ (lin (hookLp (m + 1))) h2)) h3
      simp only [ellRev]
      convert this using 1
      ring

/-- **The identification `𝒞(𝒫) = ε P_C`** (Prop. `geo:prop:P` of the draft). For `n ≥ 2`, the
image of the class `𝒞(𝒫)` in `SymFrac n` is `ε P_C`, with `ε = (-1)^{C(n,2)}` and `P_C` the
polynomial `PC n` of `GeoPolynomials.lean`. -/
theorem classP_eq_eps_PC (hn : 2 ≤ n) :
    algebraMap _ (SymFrac n) (classP n) = (eps n : SymFrac n) * PC n := by
  obtain ⟨p, -, hp⟩ := exists_poly_PuF n
  rw [classP_eq_of_PuF hn p hp, hp, PC_eq_eps_mul, ← mul_assoc, ← Int.cast_mul,
    Theorem1.eps_mul_eps, Int.cast_one, one_mul]

/-- **Nonnegativity of `P_C`** (Theorem `geo:thm:main`(i) of the draft, for `P_C`). For `n ≥ 2`,
`P_C` is a combination, with coefficients in `ℕ`, of products of the hooks of
`C(n+1,2) - 1` distinct positive and `C(n,2) + 2` distinct negative coordinates of `𝕍'`
(`PCNonneg n`). It follows from `classP_nonneg` (Theorem 1 (i) of `GeoTheorem1.lean`) and
`classP_eq_eps_PC`. -/
theorem PC_nonneg (hn : 2 ≤ n) : PCNonneg n := by
  obtain ⟨c, hc, heq⟩ := classP_nonneg hn
  refine ⟨c, hc, ?_⟩
  rw [← heq, Algebra.smul_def, map_mul, classP_eq_eps_PC hn, map_intCast, map_intCast, ← mul_assoc,
    ← Int.cast_mul, Theorem1.eps_mul_eps, Int.cast_one, one_mul]

end

end Geo
