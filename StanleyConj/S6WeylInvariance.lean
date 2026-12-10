import StanleyConj.ZetaTarget
import StanleyConj.S6GeomClass
import StanleyConj.UnionYnDetColon3

/-!
# `S_6 × ℤ_2` fixes the class `[𝒫]` at `n = 3`, and the factor `P_C` of the Jack link

For `ν = (2, 1^k)` and a strip `λ/μ` in three columns, this file proves that the geometric Weyl
group `S_6 × ℤ_2` fixes the class `[𝒫]` of the cone at `n = 3` (statement (I2)), hence the
factor `P_C` of the Jack link `jackLink` (`ZetaTarget.lean`) and the ratio of `g_T` to the
linear factor `F^J_T O^J` (statement (I3) for `n = 3`). It does not fix the linear factor itself,
and nothing in this file is stated about that factor. No other file uses these results.

**Sources.** Ours, unpublished: `stanley/hidden_structure_2/positivity_notes.md`, Proposition 14.2
(§14, dated 5 December 2026 in the file, a polynomial identity checked symbolically there, not
refereed) and Proposition 58.3 with Theorem 58.4 (b) (§58, dated 8 December 2026 in the file,
refereed).

* `weylImage s b k`: the image of the character `θ(e_k)` (`S6.theta`) under the element `(s, b)`
  of `S_6 × ℤ_2`.
* `classP3_map_eq`: two algebra maps from `ℚ[Wt 3]` that differ by an element of `S_6 × ℤ_2` on
  the six characters `θ(e_k)` agree on `classP 3`.
* (I2) `ClassPWeylInvariance`, proved as `classPWeylInvariance`.
* (I3) for `n = 3`: `PCat3WeylInvariance` and `JackRatio3WeylInvariance`, proved as
  `pCat3WeylInvariance` and `jackRatio3WeylInvariance`.

Status. Every theorem of this file is proved here from theorems of the library. They rest on
`YnClassEq 3`, derived here from `detColon3` (`UnionYnDetColon3.lean`, proved with no `sorry`),
and `jackRatio3WeylInvariance` rests also on `jackLink` (`ZetaTarget.lean`). By `#sorry_deps`
(9 December 2026):
* `classPWeylInvariance` and `pCat3WeylInvariance` reach no `sorry`.
* `jackRatio3WeylInvariance` rests, through `jackLink`, on nine results left as `sorry`
  (`detColon n` for general `n` is proved, `UnionYnDetColonN.lean`):
  - `WGA.stacks_033b_lem_smooth_over_reduced_is_reduced_holds`,
    `WGA.stacks_00mg_lem_flat_quotient_regular_sequence_holds`,
    `WGA.stacks_00tf_lem_smooth_at_prime_of_flat_and_smooth_fibre_holds`,
    `WGA.stacks_00ts_lem_part_1_imp_4_smooth_principal_open_of_regular_local_holds`
    (`WGAFlatStacks.lean`);
  - `WGA.gangopadhyay_rasul_sebastian_2209_09003v2_thm_3_8_nested_pairs_in_charts_irreducible_holds`
    (`WGANested.lean`);
  - `Geo.knutson_miller2005_thm_d_positivity_multidegree_prime`,
    `Geo.knutson_miller2005_thm_i_7_1_additivity_multidegree` (`GeoExternal.lean`);
  - `nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi_holds` and
    `costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes_holds`
    (`UnionJackTheorem.lean`).

  The docstring of each gives its source. For the Gangopadhyay–Rasul–Sebastian, Nakajima and
  Costello–Grojnowski results it also says which step from the source to the Lean statement is
  ours.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace WeylInv

noncomputable section

/-! ## (I2): `S_6 × ℤ_2` at `n = 3` -/

section Weyl3

/-- `YnClassEq 3`: `𝒦(Y_3) = 𝒦(𝒫)` and `[Y_3] = [𝒫]` (`UnionGerm.lean`). Proved from
`detColon3` (`UnionYnDetColon3.lean`, proved with no `sorry` by highest weight vectors for
`GL_3 × GL_3`). -/
theorem ynClassEq3 : YnClassEq 3 := ynClassEq_of_detColon 3 le_rfl detColon3

/-- `classP 3` is `classG` at `x̂_k ↦ θ(e_k)/3` (`YnClassEq 3` and `S6.classFromGL6`). -/
theorem classP3_eq : classP 3 =
    aeval (fun k : Fin 6 => C (1 / 3 : ℚ) * Geo.lin (S6.theta (Finsupp.single k 1))) S6.classG := by
  rw [classP, ← ynClassEq3.2]
  exact S6.classFromGL6

/-- `θ(Σ_k e_k) = 3 β`: the six characters `θ(e_k)/3` sum to `β`. -/
theorem theta_sum : ∑ k : Fin 6, S6.theta (Finsupp.single k 1) = (3 : ℤ) • (bet : Wt 3) := by
  have h1 : ∑ k : Fin 6, (Finsupp.single k 1 : Fin 6 →₀ ℤ) =
      S6.plWt .ap + S6.plWt (.c .Bp) := by
    simp only [S6.plWt, S6.plSet, Fin.sum_univ_six]
    simp
    abel
  rw [← map_sum S6.theta, h1, map_add, (S6.torusIdentification).1, (S6.torusIdentification).1,
    ← smul_add]
  congr 1
  show hookLp 3 + bet + -hookLp 3 = bet
  abel

/-- **The action of `S_6 × ℤ_2` on the six characters `θ(e_k)`.** The image of `θ(e_k)` under the
element `(s, b)` is `θ(e_{s k})` for `b = false`, and `β - θ(e_{s k})` for `b = true`. With
`x̂_k = θ(e_k)/3` (`positivity_notes.md` §14) this is `x̂_k ↦ x̂_{s k}`, respectively
`x̂_k ↦ β/3 - x̂_{s k}`. On the twenty weights `w_J` (the sums of three `x̂_k`) the second is
`w_J ↦ β - w_{s(J)}`, the complement map of Proposition 14.2 after the permutation `s`. -/
def weylImage (s : Equiv.Perm (Fin 6)) (b : Bool) (k : Fin 6) : Wt 3 :=
  if b then bet - S6.theta (Finsupp.single (s k) 1) else S6.theta (Finsupp.single (s k) 1)

/-- **Two algebra maps that differ by an element of `S_6 × ℤ_2` agree on `classP 3`** (proved
here). Let `Φ`, `Ψ` be algebra maps from `ℚ[Wt 3]` to a commutative `ℚ`-algebra with
`Φ (lin θ(e_k)) = Ψ (lin (weylImage s b k))` for every `k`. Then `Φ (classP 3) = Ψ (classP 3)`.
From `classP3_eq`, `S6.s6Invariance` and `S6.complementInvariance`. -/
theorem classP3_map_eq {A : Type*} [CommRing A] [Algebra ℚ A]
    (Φ Ψ : MvPolynomial (GBasis 3) ℚ →ₐ[ℚ] A) (s : Equiv.Perm (Fin 6)) (b : Bool)
    (h : ∀ k, Φ (Geo.lin (S6.theta (Finsupp.single k 1))) = Ψ (Geo.lin (weylImage s b k))) :
    Φ (classP 3) = Ψ (classP 3) := by
  rw [classP3_eq, comp_aeval_apply, comp_aeval_apply]
  set g : Fin 6 → A := fun i => Ψ (C (1 / 3 : ℚ) * Geo.lin (S6.theta (Finsupp.single i 1)))
    with hg
  have hgi : ∀ i, g i = algebraMap ℚ A (1 / 3) * Ψ (Geo.lin (S6.theta (Finsupp.single i 1))) :=
    fun i => by simp only [hg, map_mul, algHom_C]
  cases b with
  | false =>
    have hf : (fun i => Φ (C (1 / 3 : ℚ) * Geo.lin (S6.theta (Finsupp.single i 1)))) = g ∘ s := by
      funext i
      simp only [Function.comp, map_mul, algHom_C, h, weylImage, Bool.false_eq_true,
        ↓reduceIte, hgi]
    rw [hf, ← aeval_rename, S6.s6Invariance s]
  | true =>
    have hsum : ∑ l : Fin 6, g l = Ψ (Geo.lin bet) := by
      simp only [hgi, ← Finset.mul_sum, ← map_sum]
      rw [← JackWalls.lin_sum, theta_sum, JackWalls.lin_zsmul, map_mul, algHom_C, ← mul_assoc,
        ← map_mul]
      norm_num
    have hf : (fun i => Φ (C (1 / 3 : ℚ) * Geo.lin (S6.theta (Finsupp.single i 1)))) =
        (fun k => aeval g (C (1 / 3 : ℚ) * (∑ l : Fin 6, X l) - X k)) ∘ s := by
      funext i
      simp only [Function.comp, map_mul, algHom_C, h, weylImage, ↓reduceIte, map_sub, map_sum,
        aeval_X, JackPoly.lin_sub]
      rw [hsum, hgi]
      ring
    rw [hf, ← aeval_rename, S6.s6Invariance s]
    have := comp_aeval_apply (aeval g)
      (f := fun k : Fin 6 => C (1 / 3 : ℚ) * (∑ l : Fin 6, X l) - X k) S6.classG
    rw [S6.complementInvariance] at this
    exact this.symm

/-- **(I2), `S_6 × ℤ_2` fixes `[𝒫]` at `n = 3`** (`positivity_notes.md` Proposition 14.2, and
Proposition 58.3 with Theorem 58.4 (b)). The six characters `θ(e_k)/3` of `S6.theta` (the `x̂_k`
of the notes) span the subspace of `Wt 3 ⊗ ℚ` that contains the twenty weights `wY m`. Every
algebra endomorphism `Φ` of `ℚ[Wt 3]` that acts on them as an element `(s, b)` of `S_6 × ℤ_2`
(`Φ (lin θ(e_k)) = lin (weylImage s b k)`) fixes `classP 3`. The statement does not choose the
action of `Φ` on a complement of that subspace, since `classP 3` is a polynomial in the
`lin θ(e_k)` (`classP3_eq`).
Status: proved here (`classPWeylInvariance`), from `classFromGL6`, `s6Invariance`,
`complementInvariance` and `YnClassEq 3` of the library. `YnClassEq 3` is proved from `detColon3`
and reaches no `sorry`. Not proved here: that such a `Φ` exists for every
`(s, b)`. By `S6.linMap_theta_injective` the six forms `lin θ(e_k)` are linearly independent, so
one exists, but that deduction is not formalized. -/
def ClassPWeylInvariance : Prop :=
  ∀ (s : Equiv.Perm (Fin 6)) (b : Bool)
    (Φ : MvPolynomial (GBasis 3) ℚ →ₐ[ℚ] MvPolynomial (GBasis 3) ℚ),
    (∀ k, Φ (Geo.lin (S6.theta (Finsupp.single k 1))) = Geo.lin (weylImage s b k)) →
    Φ (classP 3) = classP 3

/-- Proof of `ClassPWeylInvariance` (I2): `classP3_map_eq` with `Ψ` the identity. -/
theorem classPWeylInvariance : ClassPWeylInvariance := fun s b Φ h =>
  classP3_map_eq Φ (AlgHom.id ℚ _) s b h

end Weyl3

/-! ## (I3): the factor `PCat` of the Jack link, `n = 3` -/

section Level3

open Zeta SymFun

/-- **(I3), `n = 3`: `P_C` at the zeta characters is invariant under `S_6 × ℤ_2`.** For two
triples whose strips have three columns and whose zeta characters satisfy
`zetaHom μ' λ' (θ(e_k)) = zetaHom μ λ (weylImage s b k)` for every `k`, the factor `PCat` of
`JackLink` is the same. The statement is about this factor only: the other factors `extProdJ`
and `obsJ` of `JackLink` are not claimed to be invariant.
Status: proved here (`pCat3WeylInvariance`) from `classP3_map_eq`. It rests on `YnClassEq 3`, see
the module docstring. -/
def PCat3WeylInvariance : Prop :=
  ∀ (μ lam μ' lam' : YoungDiagram) (hn : (KTT.stripCols μ lam).card = 3)
    (hn' : (KTT.stripCols μ' lam').card = 3) (s : Equiv.Perm (Fin 6)) (b : Bool),
    (∀ k, zetaHom μ' lam' hn' (S6.theta (Finsupp.single k 1)) =
      zetaHom μ lam hn (weylImage s b k)) →
    PCat μ' lam' hn' = PCat μ lam hn

/-- Proof of `PCat3WeylInvariance` (I3 for `PCat`): `classP3_map_eq` applied to the two maps
`linMap (zetaHom …)` of the zeta characters. -/
theorem pCat3WeylInvariance : PCat3WeylInvariance := by
  intro μ lam μ' lam' hn hn' s b hz
  rw [PCat, PCat, classP3_map_eq (linMap (zetaHom μ' lam' hn')) (linMap (zetaHom μ lam hn)) s b
    (fun k => by rw [linMap_lin, linMap_lin, hz])]

/-- **(I3), `n = 3`, for `g_T / (F^J_T O^J)`.** For two L-shaped triples as in
`PCat3WeylInvariance`, `g_{T'} · F^J_T O^J = g_T · F^J_{T'} O^J`.
Status: proved here (`jackRatio3WeylInvariance`) from `classP3_map_eq` and the library's
`jackLink`. It rests on the cited statements listed in the module docstring. -/
def JackRatio3WeylInvariance : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ (μ lam μ' lam' : YoungDiagram) (k k' : ℕ) (hn : (KTT.stripCols μ lam).card = 3)
      (hn' : (KTT.stripCols μ' lam').card = 3) (s : Equiv.Perm (Fin 6)) (b : Bool),
      LShaped μ lam k → LShaped μ' lam' k' →
      (∀ j, zetaHom μ' lam' hn' (S6.theta (Finsupp.single j 1)) =
        zetaHom μ lam hn (weylImage s b j)) →
      SymFun.jackPair jackAlpha P μ' (hook21 k') lam' * (extProdJ μ lam hn k * obsJ μ lam hn k) =
        SymFun.jackPair jackAlpha P μ (hook21 k) lam *
          (extProdJ μ' lam' hn' k' * obsJ μ' lam' hn' k')

/-- Proof of `JackRatio3WeylInvariance` (I3 for `g_T / (F^J_T O^J)`): `jackLink` at both triples
and `pCat3WeylInvariance`. -/
theorem jackRatio3WeylInvariance : JackRatio3WeylInvariance := by
  intro P hP μ lam μ' lam' k k' hn hn' s b hL hL' hz
  rw [jackLink P hP μ' lam' k' 3 hn' hL', jackLink P hP μ lam k 3 hn hL,
    pCat3WeylInvariance μ lam μ' lam' hn hn' s b hz]
  ring

end Level3

end

end WeylInv

end UnionCorr
