import StanleyConj.UnionMacTorExterior
import StanleyConj.UnionMacTorFinite

/-!
# The weightwise Euler characteristic of Koszul Tor

The two short exact sequences through cycles identify the alternating
sum of the Tor multiplicities with that of the Koszul terms. Only the
weight spaces of these terms need to be finite-dimensional.
-/

open Module MvPolynomial Geo
namespace UnionCorr.ConeTor
open MonSymm
noncomputable section
variable {σ L : Type} [Fintype σ] [DecidableEq σ] {I : Ideal (MvPolynomial σ ℂ)}
  {S : Subgroup (linSymm I)} {wt : σ → L →₀ ℤ} (D : DiagonalLattice S wt)

/-- Cycles as a representation of the diagonal subgroup. -/
abbrev zRep (S : Subgroup (linSymm I)) (n : ℕ) := (onCycles I n).pull S.subtype

/-- Boundaries as a representation of the diagonal subgroup. -/
abbrev bRep (S : Subgroup (linSymm I)) (n : ℕ) := (onBoundaries I n).pull S.subtype

/-- Koszul homology as a representation of the diagonal subgroup. -/
abbrev hRep (S : Subgroup (linSymm I)) (n : ℕ) := (onHomology I n).pull S.subtype

/-- Inclusion of cycles commutes with restriction to S. -/
theorem cycles_intertwine (S : Subgroup (linSymm I)) (n : ℕ) :
    Intertwines (zRep S n) (term S n) (cycles I n).subtype := fun _ _ => rfl

/-- The map onto the next boundaries commutes with restriction to S. -/
theorem bd_intertwine (S : Subgroup (linSymm I)) (n : ℕ) :
    Intertwines (term S n) (bRep S (n+1)) (ontoBoundaries I n) :=
  fun g x => Subtype.ext (d_equivariant I n g.val x)

/-- Homology projection commutes with restriction to S. -/
theorem proj_intertwine (S : Subgroup (linSymm I)) (n : ℕ) :
    Intertwines (zRep S n) (hRep S n) (projection I n) := fun _ _ => rfl

omit [Fintype σ] [DecidableEq σ] in
/-- Cycles are the kernel of the differential onto its image. -/
theorem cycles_exact (I : Ideal (MvPolynomial σ ℂ)) (n : ℕ) :
    (cycles I n).subtype.range = (ontoBoundaries I n).ker := by
  rw [Submodule.range_subtype]
  ext x
  rw [LinearMap.mem_ker, Subtype.ext_iff]
  rfl

omit [Fintype σ] [DecidableEq σ] in
/-- Boundaries inside cycles are the kernel of the homology projection. -/
theorem bd_exact (I : Ideal (MvPolynomial σ ℂ)) (n : ℕ) :
    (intoCycles I n).range = (projection I n).ker := by
  ext x
  rw [LinearMap.mem_ker, projection, proj_zero]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ (show intoCycles I n y ∈ cycleRelations I n from y.property),
    fun hx => ⟨⟨x.val, hx⟩, rfl⟩⟩

/-- The weight decomposition of the terms induces one on the cycles. -/
theorem split_cycles (n : ℕ) : (chars D).Splits (zRep S n) :=
  (chars D).split_kernel _ _ (cycles I n).subtype_injective (cycles_exact I n)
    (cycles_intertwine S n) (bd_intertwine S n) (split_term D n)

/-- Tor is a sum of weight spaces on restriction to S. -/
theorem split_homology (n : ℕ) : (chars D).Splits (hRep S n) :=
  (chars D).split_image _ (proj_intertwine S n) (split_cycles D n) (proj_surj _ _)

/-- In each weight the term counts the homology and the two adjacent
boundary spaces. This is the rank identity used for cancellation. -/
theorem mult_decomp (hp : IsPositiveGrading wt) (n : ℕ) (γ : L →₀ ℤ) :
    (chars D).mult (term S n) γ =
      ((chars D).mult (bRep S n) γ + (chars D).mult (hRep S n) γ) +
        (chars D).mult (bRep S (n+1)) γ := by
  have := finite_term D hp n γ
  have := (chars D).finite_sub _ (cycles_intertwine S n) (cycles I n).subtype_injective γ
  have hs : Function.Surjective (ontoBoundaries I n) := by
    rintro ⟨x, y, rfl⟩
    exact ⟨y, rfl⟩
  rw [(chars D).mult_exact _ _ (cycles I n).subtype_injective (cycles_exact I n)
    hs (cycles_intertwine S n) (bd_intertwine S n)
      (split_term D n) γ]
  have hi : Intertwines (bRep S n) (zRep S n) (intoCycles I n) := fun _ _ => rfl
  rw [(chars D).mult_exact _ _ (Submodule.inclusion_injective _) (bd_exact I n)
    (proj_surj _ _) hi (proj_intertwine S n) (split_cycles D n) γ]

/-- The alternating sum up to degree m cancels all interior boundary
dimensions. The upper boundary remains with positive sign. -/
theorem cancel_boundaries (m : ℕ) (b h : ℕ → ℤ) (hb : b 0 = 0) :
    (∑ n ∈ Finset.range (m+1), (-1 : ℤ) ^ (m-n) * (b n + h n + b (n+1))) =
      (∑ n ∈ Finset.range (m+1), (-1 : ℤ) ^ (m-n) * h n) + b (m+1) := by
  induction m with
  | zero => simp [hb]
  | succ m ih =>
    have step (f : ℕ → ℤ) :
        (∑ n ∈ Finset.range (m+1), (-1 : ℤ) ^ (m+1-n) * f n) =
          -(∑ n ∈ Finset.range (m+1), (-1 : ℤ) ^ (m-n) * f n) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Nat.succ_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hn)), pow_succ]
      ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (m+1), step, step,
      ih, Nat.sub_self, pow_zero]
    ring

/-- The alternating sum of Tor multiplicities equals the alternating sum
of shifted Hilbert functions. Both endpoint boundary spaces vanish. -/
theorem euler_mult (hp : IsPositiveGrading wt) (γ : L →₀ ℤ) :
    (∑ n ∈ Finset.range (Fintype.card σ + 1), (-1 : ℤ) ^ (Fintype.card σ - n) *
      (chars D).mult (hRep S n) γ) =
    ∑ n ∈ Finset.range (Fintype.card σ + 1), (-1 : ℤ) ^ (Fintype.card σ - n) *
      (chars D).mult (term S n) γ := by
  let b := fun n => ((chars D).mult (bRep S n) γ : ℤ)
  have bz (n : ℕ) (hn : n = 0 ∨ Fintype.card σ < n) : b n = 0 := by
    have : Subsingleton (boundaries I n) := by
      apply subsingleton_of_forall_eq 0
      rintro ⟨x, hx⟩
      apply Subtype.ext
      rcases hn with rfl | hn
      · exact (Submodule.mem_bot ..).mp hx
      · exact above_card I hn x
    simp [b, Characters.mult, Module.finrank_zero_of_subsingleton]
  simp_rw [mult_decomp D hp, Nat.cast_add]
  exact (by simpa only [bz _ (Or.inr (Nat.lt_succ_self _)), add_zero] using
    (cancel_boundaries (Fintype.card σ) b (fun n => (chars D).mult (hRep S n) γ)
      (bz 0 (Or.inl rfl))).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Summing first by the size of a tuple and then passing to its complement
enumerates each subset of the coordinate set exactly once. -/
theorem complement_sum (f : Finset σ → ℤ) :
    (∑ n ∈ Finset.range (Fintype.card σ + 1),
      ∑ u : Set.powersetCard σ n, f u.valᶜ) = ∑ u ∈ Finset.univ.powerset, f u := by
  have h : (∑ u ∈ Finset.univ.powerset, f uᶜ) = ∑ u ∈ Finset.univ.powerset, f u := by
    refine Finset.sum_bij (fun u _ => uᶜ) (fun _ _ => Finset.mem_powerset.mpr
      (Finset.subset_univ _)) (fun _ _ _ _ h => compl_injective h) ?_ (fun _ _ => rfl)
    exact fun u _ => ⟨uᶜ, Finset.mem_powerset.mpr (Finset.subset_univ _), compl_compl u⟩
  refine Eq.trans ?_ h
  rw [Finset.powerset_card_disjiUnion, Finset.sum_disjiUnion, Finset.card_univ]
  refine Finset.sum_congr rfl fun n _ => ?_
  refine Finset.sum_bij (fun u _ => u.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    (fun _ _ => rfl)
  · exact fun u _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, u.property⟩
  · exact fun u hu => ⟨⟨u, (Finset.mem_powersetCard.mp hu).2⟩, Finset.mem_univ _, rfl⟩

/-- The alternating multiplicity of each character in Koszul Tor equals
the corresponding coefficient of the K-polynomial of the scheme ideal. -/
theorem tor_mult_eq_kPoly (hp : IsPositiveGrading wt) (γ : L →₀ ℤ) :
    (∑ n ∈ Finset.range (Fintype.card σ + 1), (-1 : ℤ) ^ (Fintype.card σ - n) *
      (chars D).mult (hRep S n) γ) = kPoly wt I γ := by
  rw [euler_mult D hp, kPoly, ← complement_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mult_term D n γ hp, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.card_compl, show u.val.card = n from u.property]
  rfl

end
end UnionCorr.ConeTor
