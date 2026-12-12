import StanleyConj.Schur
import EnumerativeCombinatorics.SymmetricFunction.Basis.PowerSum
import EnumerativeCombinatorics.SymmetricFunction.Omega.PowerSum
import EnumerativeCombinatorics.SymmetricFunction.JacobiTrudi
import EnumerativeCombinatorics.SymmetricFunction.ScalarProduct

/-!
# The Schur and Hall conventions over ℚ

The power-sum coordinates of `SymFun ℚ` and the symmetric series of
`EnumerativeCombinatorics` agree on complete functions by Newton's recurrence,
hence on Schur functions by Jacobi–Trudi. On the power-sum basis both Hall
forms are diagonal with the same entries. Thus the classical LR coefficient
defined by tableaux has the Hall formula used by the Jack and Macdonald
specializations.

References are to R. P. Stanley, *Enumerative Combinatorics*, Vol. 2 (1999),
Chapter 7. The imported proofs are in Axiom Math's
[EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics/tree/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction).
-/

noncomputable section

open EnumerativeCombinatorics MvPolynomial

namespace YoungDiagram

/-- Dominance of diagrams agrees with dominance of partitions of a fixed size.
The size equality in `DomLE` is automatic for two partitions of `n`. -/
theorem domLE_youngDiagramOf_iff {n : ℕ} (μ ν : n.Partition) :
    (youngDiagramOf μ).DomLE (youngDiagramOf ν) ↔ DominanceLE μ ν := by
  simp only [DomLE, size, card_cells_youngDiagramOf, rowLen_youngDiagramOf, DominanceLE, true_and]

/-- On a cell of the diagram, Stanley's hook length (§7.21, p. 373) counts
the cell itself in addition to its arm and leg. -/
theorem hookLength_eq_arm_add_leg {μ : YoungDiagram} {u : ℕ × ℕ} (hu : u ∈ μ) :
    hookLength μ u = μ.arm u + μ.leg u + 1 := by
  have hr := mem_iff_lt_rowLen.mp hu
  have hc := mem_iff_lt_colLen.mp hu
  unfold hookLength arm leg
  omega

end YoungDiagram

/-- Every row of the empty diagram has length zero. -/
theorem SchurFacts.rowLen_bot (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 :=
  Nat.eq_zero_of_not_pos fun h => YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.mpr h)

namespace PowType

/-- The partition with `ρ k` parts of size `k`, together with its degree. -/
def partitionEquiv : PowType ≃ Par :=
  Multiset.toFinsupp.symm.toEquiv.trans parEquivMultisetPNat.symm

/-- The common diagonal entry of the Hall form in the two partition conventions.
Both products have a factor `k ^ m * m!` for each distinct part of multiplicity `m`. -/
theorem zee_partitionEquiv (ρ : PowType) :
    EnumerativeCombinatorics.zee (partitionEquiv ρ).2 = ρ.zee := by
  change EnumerativeCombinatorics.zee (parEquivMultisetPNat.symm ρ.toMultiset).2 = _
  rw [EnumerativeCombinatorics.zee, parts_parEquivMultisetPNat_symm, Multiset.toFinset_map,
    Finsupp.toFinset_toMultiset, Finset.prod_image PNat.coe_injective.injOn]
  simp only [Multiset.count_map_eq_count' _ _ PNat.coe_injective, Finsupp.count_toMultiset]
  rfl

end PowType

namespace SymFun

/-- The algebra equivalence of Stanley, Corollary 7.7.2, p. 298, from power-sum
polynomials over ℚ to symmetric series of bounded degree. -/
def powerSumEquiv : SymFun ℚ ≃ₐ[ℚ] symmetricFunctions ℚ :=
  exists_algEquiv_psumFun.choose

/-- The generator indexed by the positive integer `k` is the sum of the
`k`-th powers of the individual variables. -/
theorem powerSumEquiv_p (k : ℕ+) :
    (powerSumEquiv (p k) : MvPowerSeries ℕ ℚ) = psumFun ℚ k :=
  exists_algEquiv_psumFun.choose_spec k

/-- Realize power-sum polynomials as series, forgetting the symmetry proof. -/
def toSeries : SymFun ℚ →ₐ[ℚ] MvPowerSeries ℕ ℚ :=
  (symmetricFunctions ℚ).val.comp powerSumEquiv.toAlgHom

/-- A power-sum monomial becomes the product over the multiset of parts. -/
theorem toSeries_pMon (ρ : PowType) :
    toSeries (pMon ρ) = psumPartFun ℚ (PowType.partitionEquiv ρ).2 := by
  have hx (i : ℕ+) : toSeries (X i) = psumFun ℚ i := powerSumEquiv_p i
  change toSeries (pMon ρ) = psumPartFun ℚ (parEquivMultisetPNat.symm ρ.toMultiset).2
  rw [pMon, monomial_eq, C_1, one_mul, psumPartFun, parts_parEquivMultisetPNat_symm,
    Multiset.map_map, Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _]
  simp only [Finsupp.prod, map_prod, map_pow, hx, Function.comp_apply]

/-- Newton's identity (Stanley, §7.7, pp. 300–301) identifies the complete
functions by induction, since every positive degree is invertible over ℚ. -/
theorem toSeries_hFun (n : ℕ) : toSeries (hFun n) = hsymmFun ℚ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [hFun, map_one, hsymmFun_zero]
    | succ n =>
      rw [hFun, map_smul, map_sum]
      have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      apply (inv_smul_eq_iff₀ hn).2
      rw [Nat.cast_smul_eq_nsmul, nsmul_hsymmFun_eq_sum_psumFun_mul, Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ih _ (by omega), show n + 1 - (i.val + 1) = n - i.val by omega]
      exact congrArg (· * hsymmFun ℚ (n - i.val)) (powerSumEquiv_p (Nat.succPNat i))

/-- The two Jacobi–Trudi conventions both set negative complete indices to zero. -/
theorem toSeries_hInt (k : ℤ) : toSeries (hInt k) = hsymmInt ℚ k := by
  simp only [hInt, hsymmInt, apply_ite toSeries, map_zero, toSeries_hFun]

/-- The Jacobi–Trudi determinant in power sums maps to the generating series
of semistandard tableaux. Apply Stanley, Theorem 7.16.1, (7.68), p. 342, with
empty inner shape and as many rows as the length of the outer shape. -/
theorem toSeries_schur (lam : YoungDiagram) :
    toSeries (schur lam) = schurFun ℚ lam := by
  rw [← skewSchurFun_bot, skewSchurFun_eq_det_hsymmInt ℚ lam ⊥
    (show lam.colLen 0 ≤ lam.length from le_rfl) bot_le, schur, AlgHom.map_det]
  congr 1
  ext i j : 1
  simp [toSeries_hInt, SchurFacts.rowLen_bot]

/-- The Hall scalar product on the power-sum monomials is diagonal by
Stanley, Proposition 7.9.3, (7.34), p. 306. -/
theorem hallInner_toSeries_pMon (ρ σ : PowType) :
    hallInner ℚ (toSeries (pMon ρ)) (toSeries (pMon σ)) =
      if ρ = σ then (ρ.zee : ℚ) else 0 := by
  rw [toSeries_pMon, toSeries_pMon,
    hallInner_psumPartFun (PowType.partitionEquiv ρ) (PowType.partitionEquiv σ)]
  simp only [Equiv.apply_eq_iff_eq, PowType.zee_partitionEquiv]

/-- The power-sum equivalence preserves the Hall scalar product on all
symmetric functions over ℚ, including sums of different degrees. -/
theorem hallInner_toSeries (f g : SymFun ℚ) :
    hallInner ℚ (toSeries f) (toSeries g) = hallForm f g := by
  obtain ⟨B,hB⟩ := exists_bilinForm_hallInner ℚ
  have hb (ρ σ : PowType) :
      B (powerSumEquiv (pMon ρ)) (powerSumEquiv (pMon σ)) =
        if ρ = σ then (ρ.zee : ℚ) else 0 := by
    rw [hB]
    exact hallInner_toSeries_pMon ρ σ
  have expand (p : SymFun ℚ) :
      powerSumEquiv p = ∑ ρ ∈ p.support, coeff ρ p • powerSumEquiv (pMon ρ) := by
    conv_lhs => rw [p.as_sum, map_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← map_smul, pMon, smul_monomial, smul_eq_mul, mul_one]
  rw [← show B (powerSumEquiv f) (powerSumEquiv g) = hallInner ℚ (toSeries f) (toSeries g)
      from hB _ _, expand f, map_sum, LinearMap.sum_apply, expand g, hallForm, diagForm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp only [map_smul, LinearMap.smul_apply, map_sum, hb, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, mul_assoc]
  split_ifs with h
  · exact mul_left_comm _ _ _
  · rw [notMem_support_iff.mp h, zero_mul, mul_zero]

end SymFun

/-- The Schur product coefficient (Stanley, (7.64), p. 338) is the pairing
in our power-sum coordinates. Symmetry of the Hall form puts the output last. -/
theorem lrCoeff_eq_hallForm (μ ν lam : YoungDiagram) :
    _root_.lrCoeff μ ν lam = SymFun.hallForm (SymFun.schur μ * SymFun.schur ν) (SymFun.schur lam) := by
  rw [← SymFun.hallInner_toSeries, map_mul, SymFun.toSeries_schur, SymFun.toSeries_schur,
    SymFun.toSeries_schur, hallInner_comm ℚ]
  · rfl
  · exact (symmetricFunctions ℚ).mul_mem (schurFun_mem _) (schurFun_mem _)
  · exact schurFun_mem _
