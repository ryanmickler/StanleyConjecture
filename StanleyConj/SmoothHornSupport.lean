import StanleyConj.HiveHorn
import StanleyConj.SmoothHornDensity
import StanleyConj.UnionFibreIncidence
import StanleyConj.Monomial

/-!
# Schur support of the monomial union points

In §1 of `notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026) the Horn inequalities
give the reverse support implication. The Horn criterion follows here from the
hive and puzzle proofs. The incidence and inequality arguments are independent of
the K-theoretic product theorem.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Horn

variable {μ ν lam : YoungDiagram} {k n : ℕ}

/-- Inverting Fulton's equation (10) gives distinct row numbers in strictly
decreasing order. The source's one-based row is `rows k α i + 1`. -/
theorem rows_strictAnti (k : ℕ) (α : YoungDiagram) : StrictAnti (rows k α) := by
  intro i j hij
  have hlt : i.val < j.val := hij
  have := α.rowLen_anti i j hlt.le
  unfold rows
  omega

/-- The one-based list attached to a bounded index partition satisfies
Fulton's indexing conditions. -/
theorem indexPartition_rows (α : YoungDiagram) (ha : α.length ≤ k)
    (hb : ∀ i, rows k α i < n) :
    IndexPartition n (fun i => rows k α i + 1) α := by
  refine ⟨fun _ _ h => Nat.succ_lt_succ (rows_strictAnti k α h),
    fun i => ⟨Nat.succ_pos _, hb i⟩, ha, fun i => ?_⟩
  simp only [rows]
  omega

/-- Removing the one-based offset from the subset recovers the ordered
row numbers used for the determinant calculation. -/
theorem IndexPartition.positions {s : Fin k → ℕ} {α : YoungDiagram}
    (h : IndexPartition n s α) (i : Fin k) : s i - 1 = rows k α i := by
  rw [h.2.2.2 i, rows]
  omega

/-- **Horn's criterion.** For partitions of length at most a positive rank
and of matching sizes, the Littlewood–Richardson coefficient is positive
exactly when all the Horn subset inequalities hold.

**Source.** William Fulton, *Eigenvalues, invariant factors, highest weights,
and Schubert calculus*, Bull. Amer. Math. Soc. 37 (2000), 209–249,
[arXiv:math/9908012v3](https://arxiv.org/pdf/math/9908012v3), equation (10)
on p. 5, Theorem 11 on p. 14, equation (18) and Theorem 12 on p. 15.
Checked those passages in the versioned PDF on 11 December 2026. Theorem 11
uses Horn's recursive index sets. Theorem 12 identifies them with the sets
of (18), cut out by nonzero Littlewood–Richardson coefficients. These
multiplicities are nonnegative integers, so nonzero here means positive.

Each subset is listed in decreasing order, with entries still one-based.
`IndexPartition` uses (10) and bounds the subset by the common rank. The
three source partitions are `μ, ν, lam` with zeros appended. Size equality
is the trace hypothesis. `lrCoeff` uses the Schur inner product over the
rationals, so the integer multiplicities are read in ℚ. The summands
subtract one from the positions to access the zero-based rows.

**Proof.** We prove the combined criterion directly. Necessity uses the puzzle
slack identity. For sufficiency, a least positive quadratic shift of an
infeasible boundary gives a separating puzzle, contradicting the proper
subset tests. Hive saturation then gives an integer hive. -/
theorem fulton2000_thm_11_12_horn (hn : 0 < n)
    (hm : μ.length ≤ n) (hv : ν.length ≤ n) (hl : lam.length ≤ n)
    (hs : lam.size = μ.size + ν.size) :
    0 < lrCoeff μ ν lam ↔
      ∀ (k : ℕ), 0 < k → k < n → ∀ (I J K : Fin k → ℕ) (α β γ : YoungDiagram),
        IndexPartition n I α → IndexPartition n J β → IndexPartition n K γ →
          0 < lrCoeff α β γ →
            (∑ i, lam.rowLen (K i - 1)) ≤ (∑ i, μ.rowLen (I i - 1)) +
              (∑ i, ν.rowLen (J i - 1)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine ⟨horn_inequalities_of_lrCoeff_pos hm hv hl, fun h => ?_⟩
  exact (Hive.lrCoeff_pos_iff_nonempty_intHive hm hv hl).mpr
    (Hive.nonempty_intHive_of_ratHive
      (Hive.nonempty_ratHive_of_horn hm hv hl hs (horn_inequalities_iff_finset.mp h)))

/-- The Horn criterion in the indexing of the chart argument. All and only
the positive-rank proper subsets are tested. -/
theorem horn_criterion (hn : 0 < n)
    (hm : μ.length ≤ n) (hv : ν.length ≤ n) (hl : lam.length ≤ n)
    (hs : lam.size = μ.size + ν.size) :
    0 < lrCoeff μ ν lam ↔
      ∀ {k : ℕ} {α β γ : YoungDiagram}, Indices k n α β γ →
        width k lam γ ≤ width k μ α + width k ν β := by
  rw [fulton2000_thm_11_12_horn hn hm hv hl hs]
  constructor
  · rintro h k α β γ ⟨hk, hkn, ha, hb, hc, hI, hJ, hK, hp⟩
    simpa only [Nat.add_sub_cancel, width] using
      h k hk hkn _ _ _ α β γ (indexPartition_rows α ha hI)
        (indexPartition_rows β hb hJ) (indexPartition_rows γ hc hK) hp
  · intro h k hk hkn I J K α β γ hI hJ hK hp
    have hb {s : Fin k → ℕ} {δ : YoungDiagram} (hu : IndexPartition n s δ) (i : Fin k) :
        rows k δ i < n := by
      rw [← hu.positions]
      have := (hu.2.1 i).2
      omega
    simp only [hI.positions, hJ.positions, hK.positions]
    exact h (k := k) (α := α) (β := β) (γ := γ)
      ⟨hk, hkn, hI.2.2.1, hJ.2.2.1, hK.2.2.1, hb hI, hb hJ, hb hK, hp⟩

/-- Diagram containment bounds the length, including at the empty diagram. -/
theorem length_le_of_le (h : μ ≤ lam) : μ.length ≤ lam.length := by
  by_contra! hlt
  have hc : (lam.length, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hlt
  exact (lt_irrefl lam.length) (YoungDiagram.mem_iff_lt_colLen.mp (h hc))

/-- A diagram with no positive rows is empty. -/
theorem eq_bot_of_length_zero (h : μ.length = 0) : μ = ⊥ := by
  apply bot_unique
  intro c hc
  have hm : (0, 0) ∈ μ := μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hc
  have hp : 0 < μ.length := YoungDiagram.mem_iff_lt_colLen.mp hm
  omega

/-- At a monomial union point, size matching implies Schur positivity.
Containment brings both inputs into the rank of the output. The Horn
inequalities prove the assertion for positive rank, and rank zero gives
the unit coefficient. -/
theorem positive_of_onUnion (hs : lam.size = μ.size + ν.size) (hon : OnUnion μ ν lam) :
    0 < lrCoeff μ ν lam := by
  obtain ⟨hm, hv⟩ := Isospectral.diagrams_le_of_onUnion hs hon
  by_cases hn : 0 < lam.length
  · exact (horn_criterion hn (length_le_of_le hm) (length_le_of_le hv) le_rfl hs).mpr
      fun h => horn_inequality hs hon h
  · have he := eq_bot_of_length_zero (Nat.eq_zero_of_not_pos hn)
    subst lam
    have he₁ := bot_unique hm
    have he₂ := bot_unique hv
    subst μ ν
    rw [SchurFacts.lrCoeff_bot_left, if_pos rfl]
    exact zero_lt_one

end UnionCorr.StanleySmooth.Horn
