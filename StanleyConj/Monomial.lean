import Mathlib.Data.Fin.Tuple.Sort
import StanleyConj.Injectivity

/-!
# Monomial coefficients determine a homogeneous symmetric function

* `SymFun.eq_zero_of_monCoeff`: if `f` is homogeneous of degree `n` and the coefficient of
  `m_μ` in `f` (read in `n` variables) is `0` for every partition `μ` of length at most `n`,
  then `f = 0`. The polynomial `toPoly n f` is symmetric, so its coefficient at an exponent
  vector equals its coefficient at the decreasing rearrangement, which is the exponent vector
  of a partition; then `SymFun.toPoly_eq_zero_of_homogeneous` applies.
* `SymFun.finite_monSupport`: only finitely many partitions `μ` of length at most `N` have a
  nonzero coefficient of `m_μ` in `f`.

Both statements are elementary and are used through `Uniqueness.lean` by `MonomialBasis.lean`. No
source is used.
-/

open MvPolynomial

noncomputable section

namespace YoungDiagram

/-- The partition with rows `d 0 ≥ d 1 ≥ ⋯ ≥ d (N - 1)`. -/
def ofAntitone {N : ℕ} (d : Fin N → ℕ) (hd : Antitone d) : YoungDiagram where
  cells := Finset.univ.biUnion fun i : Fin N => {(i : ℕ)} ×ˢ Finset.range (d i)
  isLowerSet := by
    intro a b hab ha
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Finset.coe_product, Finset.coe_singleton, Finset.coe_range, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_Iio] at ha ⊢
    obtain ⟨i, hi1, hi2⟩ := ha
    have h1 : b.1 ≤ a.1 := hab.1
    have h2 : b.2 ≤ a.2 := hab.2
    have hbN : b.1 < N := by have := i.isLt; omega
    refine ⟨⟨b.1, hbN⟩, rfl, ?_⟩
    have hmono := hd (show (⟨b.1, hbN⟩ : Fin N) ≤ i from by
      show b.1 ≤ (i : ℕ)
      omega)
    omega

theorem mem_ofAntitone {N : ℕ} {d : Fin N → ℕ} {hd : Antitone d} {r c : ℕ} :
    (r, c) ∈ ofAntitone d hd ↔ ∃ h : r < N, c < d ⟨r, h⟩ := by
  show (r, c) ∈ (Finset.univ.biUnion fun i : Fin N => {(i : ℕ)} ×ˢ Finset.range (d i)) ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_range]
  constructor
  · rintro ⟨i, rfl, hc⟩
    exact ⟨i.isLt, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨⟨r, h⟩, rfl, hc⟩

private theorem eq_of_lt_iff {a b : ℕ} (h : ∀ c, c < a ↔ c < b) : a = b :=
  le_antisymm (not_lt.1 fun hba => lt_irrefl _ ((h b).1 hba))
    (not_lt.1 fun hab => lt_irrefl _ ((h a).2 hab))

/-- For `i < N`, row `i` of the partition with rows `d 0 ≥ ⋯ ≥ d (N - 1)` has length `d i`. -/
theorem rowLen_ofAntitone {N : ℕ} (d : Fin N → ℕ) (hd : Antitone d) (i : Fin N) :
    (ofAntitone d hd).rowLen i = d i := by
  refine eq_of_lt_iff fun c => ?_
  rw [← mem_iff_lt_rowLen, mem_ofAntitone]
  exact ⟨fun ⟨_, hc⟩ => hc, fun hc => ⟨i.isLt, hc⟩⟩

/-- The partition with rows `d 0 ≥ ⋯ ≥ d (N - 1)` has at most `N` rows. -/
theorem length_ofAntitone_le {N : ℕ} (d : Fin N → ℕ) (hd : Antitone d) :
    (ofAntitone d hd).length ≤ N := by
  by_contra h
  push_neg at h
  have hmem : (N, 0) ∈ ofAntitone d hd := mem_iff_lt_colLen.2 h
  obtain ⟨hN, _⟩ := mem_ofAntitone.1 hmem
  exact lt_irrefl _ hN

/-- The exponent vector in `N` variables of the partition with rows `d 0 ≥ ⋯ ≥ d (N - 1)` is
`d`. -/
theorem expVec_ofAntitone {N : ℕ} (d : Fin N → ℕ) (hd : Antitone d) :
    SymFun.expVec (ofAntitone d hd) N = Finsupp.equivFunOnFinite.symm d := by
  ext i
  simp [SymFun.expVec, rowLen_ofAntitone]

/-- Row `i` of `μ` is empty when `ℓ(μ) ≤ i` (rows numbered from `0`). -/
theorem rowLen_eq_zero_of_length_le {μ : YoungDiagram} {i : ℕ} (h : μ.length ≤ i) :
    μ.rowLen i = 0 := by
  by_contra hne
  have hmem : (i, 0) ∈ μ := mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne)
  have := mem_iff_lt_colLen.1 hmem
  unfold length at h
  omega

/-- Partitions of length at most `N` are determined by their exponent vectors in `N`
variables. -/
theorem expVec_injOn {N : ℕ} {μ ν : YoungDiagram} (hμ : μ.length ≤ N) (hν : ν.length ≤ N)
    (h : SymFun.expVec μ N = SymFun.expVec ν N) : μ = ν := by
  have hrow : ∀ i, μ.rowLen i = ν.rowLen i := by
    intro i
    by_cases hi : i < N
    · have := congrArg (fun e => e ⟨i, hi⟩) h
      simpa [SymFun.expVec] using this
    · push_neg at hi
      rw [rowLen_eq_zero_of_length_le (hμ.trans hi), rowLen_eq_zero_of_length_le (hν.trans hi)]
  ext ⟨i, j⟩
  show (i, j) ∈ μ ↔ (i, j) ∈ ν
  rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, hrow]

end YoungDiagram

namespace SymFun

variable {F : Type*} [Field F]

/-- `toPoly N f` is a symmetric polynomial. -/
theorem toPoly_isSymmetric (N : ℕ) (f : SymFun F) : (toPoly N f).IsSymmetric := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [show toPoly N (C a) = C a by simp [toPoly]]
    exact IsSymmetric.C a
  | add p r hp hr =>
    rw [map_add]
    exact hp.add hr
  | mul_X p k hp =>
    rw [map_mul]
    refine hp.mul ?_
    rw [show toPoly N (X k : SymFun F) = psum (Fin N) F k by simp [toPoly]]
    exact psum_isSymmetric _ _ _

theorem coeff_toPoly_mapDomain (N : ℕ) (f : SymFun F) (σ : Equiv.Perm (Fin N))
    (d : Fin N →₀ ℕ) : coeff (d.mapDomain σ) (toPoly N f) = coeff d (toPoly N f) := by
  conv_lhs => rw [← toPoly_isSymmetric N f σ]
  exact coeff_rename_mapDomain σ σ.injective _ d

/-- If every monomial coefficient `monCoeff N μ f` with `ℓ(μ) ≤ N` vanishes, then
`toPoly N f = 0`. -/
theorem toPoly_eq_zero_of_monCoeff (N : ℕ) {f : SymFun F}
    (h : ∀ μ : YoungDiagram, μ.length ≤ N → monCoeff N μ f = 0) : toPoly N f = 0 := by
  ext d
  rw [coeff_zero]
  set σ := Tuple.sort (fun i => OrderDual.toDual (d i))
  have hanti : Antitone (fun i => d (σ i)) :=
    monotone_toDual_comp_iff.1 (Tuple.monotone_sort (fun i => OrderDual.toDual (d i)))
  have hd : d = (expVec (YoungDiagram.ofAntitone (fun i => d (σ i)) hanti) N).mapDomain σ := by
    ext j
    obtain ⟨a, rfl⟩ := σ.surjective j
    rw [Finsupp.mapDomain_apply σ.injective, YoungDiagram.expVec_ofAntitone]
    simp
  rw [hd, coeff_toPoly_mapDomain]
  exact h _ (YoungDiagram.length_ofAntitone_le _ _)

/-- A homogeneous symmetric function of degree `n` whose monomial coefficients
`monCoeff n μ f` all vanish is `0`. -/
theorem eq_zero_of_monCoeff [CharZero F] {n : ℕ} {f : SymFun F} (hf : IsHomogeneous f n)
    (h : ∀ μ : YoungDiagram, μ.length ≤ n → monCoeff n μ f = 0) : f = 0 :=
  toPoly_eq_zero_of_homogeneous le_rfl hf (toPoly_eq_zero_of_monCoeff n h)

/-- Only finitely many partitions of length at most `N` have a nonzero monomial
coefficient in `f`. -/
theorem finite_monSupport (N : ℕ) (f : SymFun F) :
    {μ : YoungDiagram | μ.length ≤ N ∧ monCoeff N μ f ≠ 0}.Finite := by
  apply Set.Finite.of_finite_image (f := fun μ => expVec μ N)
  · apply (toPoly N f).support.finite_toSet.subset
    rintro d ⟨μ, ⟨_, hμ⟩, rfl⟩
    exact mem_support_iff.2 hμ
  · rintro μ ⟨hμ, _⟩ ν ⟨hν, _⟩ h
    exact YoungDiagram.expVec_injOn hμ hν h

end SymFun
