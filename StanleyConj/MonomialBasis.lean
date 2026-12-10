import Mathlib.RingTheory.MvPolynomial.Homogeneous
import StanleyConj.Uniqueness
import StanleyConj.Homogeneity

/-!
# The monomial symmetric functions `m_λ`

For a partition `μ` and `N ≥ ℓ(μ)`, the monomial symmetric polynomial `m_μ(x_1, …, x_N)` is the
sum of the monomials `x^d` over the distinct rearrangements `d` of `(μ_1, …, μ_N)`
(Macdonald I (2.1)).

* `SymFun.orbit N μ` is the set of rearrangements of the exponent vector `(μ_1, …, μ_N)`.
* `SymFun.msymmPoly N μ` is the monomial symmetric polynomial `m_μ(x_1, …, x_N)`.
* `SymFun.monomialSF μ` is the monomial symmetric function `m_μ` in `Λ_F = F[p_1, p_2, …]`:
  an element, homogeneous of degree `|μ|`, with `toPoly |μ| m_μ = m_μ(x_1, …, x_{|μ|})`.
  By `SymFun.toPoly_injective_of_homogeneous` these two conditions determine it.
* `SymFun.monCoeff_monomialSF`: the coefficient of `m_ν` in `m_μ` is `δ_{νμ}`.
* `SymFun.eq_sum_monomialSF`: a homogeneous `f` of degree `n` equals
  `Σ_μ monCoeff n μ f · m_μ`, the sum over the partitions `μ` of length at most `n` with
  `monCoeff n μ f ≠ 0`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), I (2.1),
p. 18, for the definition of `m_λ`. The remaining statements are elementary.
-/

open MvPolynomial

noncomputable section

namespace YoungDiagram

/-- For `ℓ(μ) ≤ N`, `μ_1 + ⋯ + μ_N = |μ|`. -/
theorem sum_range_rowLen_of_length_le {μ : YoungDiagram} {N : ℕ} (h : μ.length ≤ N) :
    ∑ i ∈ Finset.range N, μ.rowLen i = μ.size := by
  rw [size_eq_sum_rowLen]
  symm
  apply Finset.sum_subset (Finset.range_subset_range.2 h)
  intro i _ hi
  rw [Finset.mem_range, not_lt] at hi
  exact rowLen_eq_zero_of_length_le hi

end YoungDiagram

namespace SymFun

variable {F : Type*} [Field F]

/-! ### Rearrangements of an exponent vector -/

/-- The degree of an exponent vector `d` in `N` variables is `d_0 + ⋯ + d_{N-1}`. -/
theorem degree_eq_sum_univ {N : ℕ} (d : Fin N →₀ ℕ) : d.degree = ∑ i, d i := by
  unfold Finsupp.degree
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  exact Finsupp.notMem_support_iff.1 hi

theorem degree_mapDomain_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (d : Fin N →₀ ℕ) :
    (d.mapDomain σ).degree = d.degree := by
  rw [degree_eq_sum_univ, degree_eq_sum_univ]
  simp only [Finsupp.mapDomain_equiv_apply]
  exact Equiv.sum_comp σ.symm (fun i => d i)

/-- For `ℓ(μ) ≤ N`, the exponent vector `(μ_1, …, μ_N)` has degree `|μ|`. -/
theorem degree_expVec {μ : YoungDiagram} {N : ℕ} (h : μ.length ≤ N) :
    (expVec μ N).degree = μ.size := by
  rw [degree_eq_sum_univ, ← YoungDiagram.sum_range_rowLen_of_length_le h,
    ← Fin.sum_univ_eq_sum_range]
  simp [expVec]

/-- The rearrangements `d ∘ σ⁻¹` of the exponent vector `d = (μ_1, …, μ_N)`, over all
permutations `σ` of the `N` variables. -/
def orbit (N : ℕ) (μ : YoungDiagram) : Finset (Fin N →₀ ℕ) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin N) => (expVec μ N).mapDomain σ

/-- `d` is in `orbit N μ` if and only if `d` is the exponent vector `(μ_1, …, μ_N)` with its
entries permuted by some permutation `σ` of the `N` variables. -/
theorem mem_orbit {N : ℕ} {μ : YoungDiagram} {d : Fin N →₀ ℕ} :
    d ∈ orbit N μ ↔ ∃ σ : Equiv.Perm (Fin N), (expVec μ N).mapDomain σ = d := by
  simp [orbit]

/-- The exponent vector `(μ_1, …, μ_N)` lies in its own set of rearrangements `orbit N μ`. -/
theorem expVec_mem_orbit (N : ℕ) (μ : YoungDiagram) : expVec μ N ∈ orbit N μ :=
  mem_orbit.2 ⟨1, by rw [Equiv.Perm.coe_one, Finsupp.mapDomain_id]⟩

/-- If `d ∈ orbit N μ`, then every permutation `τ` of the variables sends `d` into `orbit N μ`. -/
theorem mapDomain_mem_orbit {N : ℕ} {μ : YoungDiagram} {d : Fin N →₀ ℕ}
    (τ : Equiv.Perm (Fin N)) (hd : d ∈ orbit N μ) : d.mapDomain τ ∈ orbit N μ := by
  obtain ⟨σ, rfl⟩ := mem_orbit.1 hd
  exact mem_orbit.2 ⟨τ * σ, by rw [Equiv.Perm.coe_mul, Finsupp.mapDomain_comp]⟩

/-- For a permutation `τ` of the variables, `d` permuted by `τ` lies in `orbit N μ` if and only if
`d` does. -/
theorem mapDomain_mem_orbit_iff {N : ℕ} {μ : YoungDiagram} {d : Fin N →₀ ℕ}
    (τ : Equiv.Perm (Fin N)) : d.mapDomain τ ∈ orbit N μ ↔ d ∈ orbit N μ := by
  refine ⟨fun h => ?_, mapDomain_mem_orbit τ⟩
  have h' := mapDomain_mem_orbit τ⁻¹ h
  rwa [← Finsupp.mapDomain_comp, ← Equiv.Perm.coe_mul, inv_mul_cancel, Equiv.Perm.coe_one,
    Finsupp.mapDomain_id] at h'

/-- For `ℓ(μ) ≤ N`, every rearrangement of `(μ_1, …, μ_N)` has degree `|μ|`. -/
theorem degree_of_mem_orbit {N : ℕ} {μ : YoungDiagram} (hμ : μ.length ≤ N)
    {d : Fin N →₀ ℕ} (hd : d ∈ orbit N μ) : d.degree = μ.size := by
  obtain ⟨σ, rfl⟩ := mem_orbit.1 hd
  rw [degree_mapDomain_perm, degree_expVec hμ]

/-- Let `ℓ(μ), ℓ(ν) ≤ N`. If `(ν_1, …, ν_N)` is a rearrangement of `(μ_1, …, μ_N)`, then
`ν = μ`. -/
theorem eq_of_expVec_mem_orbit {N : ℕ} {μ ν : YoungDiagram} (hμ : μ.length ≤ N)
    (hν : ν.length ≤ N) (h : expVec ν N ∈ orbit N μ) : ν = μ := by
  obtain ⟨σ, hσ⟩ := mem_orbit.1 h
  have hrow : (fun i : Fin N => ν.rowLen i) = (fun i : Fin N => μ.rowLen i) ∘ σ.symm := by
    funext i
    have hi := congrArg (fun d : Fin N →₀ ℕ => d i) hσ
    simp only [Finsupp.mapDomain_equiv_apply] at hi
    simpa [expVec] using hi.symm
  have hperm : List.Perm (List.ofFn fun i : Fin N => ν.rowLen i)
      (List.ofFn fun i : Fin N => μ.rowLen i) := by
    rw [hrow]
    exact Equiv.Perm.ofFn_comp_perm σ.symm _
  have hsorted : ∀ lam : YoungDiagram,
      (List.ofFn (fun i : Fin N => lam.rowLen i)).SortedGE := by
    intro lam
    rw [List.sortedGE_ofFn_iff]
    intro i j hij
    exact lam.rowLen_anti _ _ hij
  have heq := List.ofFn_injective (List.Perm.eq_of_sortedGE (hsorted ν) (hsorted μ) hperm)
  apply YoungDiagram.expVec_injOn hν hμ
  ext i
  simpa [expVec] using congrFun heq i

/-! ### The monomial symmetric polynomials -/

/-- The monomial symmetric polynomial `m_μ(x_1, …, x_N) = Σ_d x^d`, the sum over the distinct
rearrangements `d` of `(μ_1, …, μ_N)` (Macdonald I (2.1)). -/
def msymmPoly (N : ℕ) (μ : YoungDiagram) : MvPolynomial (Fin N) F :=
  ∑ d ∈ orbit N μ, monomial d 1

/-- The coefficient of `x^d` in `m_μ(x_1, …, x_N)` is `1` if `d` is a rearrangement of
`(μ_1, …, μ_N)` and `0` otherwise. -/
theorem coeff_msymmPoly (N : ℕ) (μ : YoungDiagram) (d : Fin N →₀ ℕ) :
    coeff d (msymmPoly N μ : MvPolynomial (Fin N) F) = if d ∈ orbit N μ then 1 else 0 := by
  simp only [msymmPoly, coeff_sum, coeff_monomial]
  exact Finset.sum_ite_eq' _ _ _

/-- For every `N` and every partition `μ`, the polynomial `m_μ(x_1, …, x_N)` is symmetric. -/
theorem msymmPoly_isSymmetric (N : ℕ) (μ : YoungDiagram) :
    (msymmPoly N μ : MvPolynomial (Fin N) F).IsSymmetric := by
  intro e
  ext d
  obtain ⟨d', rfl⟩ : ∃ d' : Fin N →₀ ℕ, d = d'.mapDomain e :=
    ⟨d.mapDomain e.symm, by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]⟩
  rw [coeff_rename_mapDomain e e.injective, coeff_msymmPoly, coeff_msymmPoly]
  simp only [mapDomain_mem_orbit_iff]

/-- For `ℓ(μ) ≤ N`, `m_μ(x_1, …, x_N)` is homogeneous of degree `|μ|`. -/
theorem isHomogeneous_msymmPoly {N : ℕ} {μ : YoungDiagram} (hμ : μ.length ≤ N) :
    (msymmPoly N μ : MvPolynomial (Fin N) F).IsHomogeneous μ.size :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun _ hd =>
    isHomogeneous_monomial _ (degree_of_mem_orbit hμ hd)

/-! ### Degrees under `toPoly N` -/

/-- `toPoly N` sends `c p_ρ` to a homogeneous polynomial of degree `|ρ|`. -/
theorem isHomogeneous_toPoly_monomial (N : ℕ) (ρ : ℕ+ →₀ ℕ) (c : F) :
    (toPoly N (monomial ρ c)).IsHomogeneous (Finsupp.weight (fun k : ℕ+ => (k : ℕ)) ρ) := by
  unfold toPoly
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  refine MvPolynomial.IsHomogeneous.C_mul ?_ c
  refine MvPolynomial.IsHomogeneous.prod _ _ _ fun k _ => ?_
  have hp : (psum (Fin N) F (k : ℕ)).IsHomogeneous (k : ℕ) :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i _
  simpa [smul_eq_mul, mul_comm] using hp.pow (ρ k)

/-- `toPoly N` sends the weighted homogeneous component of degree `n` (with `p_k` of weight `k`)
to the homogeneous component of degree `n`. -/
theorem toPoly_weightedHomogeneousComponent (N n : ℕ) (f : SymFun F) :
    toPoly N (weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) n f) =
      homogeneousComponent n (toPoly N f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial ρ c =>
    rw [weightedHomogeneousComponent_of_mem
        ((mem_weightedHomogeneousSubmodule _ _ _ _).2
          (isWeightedHomogeneous_monomial _ ρ c rfl)),
      homogeneousComponent_of_mem
        ((mem_homogeneousSubmodule _ _).2 (isHomogeneous_toPoly_monomial N ρ c))]
    split_ifs <;> simp
  | add p q hp hq => simp only [map_add, hp, hq]

/-- If `f` is homogeneous of degree `n` (with `p_k` of degree `k`), then `toPoly N f` is
homogeneous of degree `n`. -/
theorem isHomogeneous_toPoly (N : ℕ) {f : SymFun F} {n : ℕ} (hf : IsHomogeneous f n) :
    (toPoly N f).IsHomogeneous n := by
  rw [← IsWeightedHomogeneous.weightedHomogeneousComponent_same hf,
    toPoly_weightedHomogeneousComponent]
  exact homogeneousComponent_isHomogeneous n _

/-- A symmetric polynomial in `N` variables, homogeneous of degree `n`, is `toPoly N f` for
some `f ∈ Λ_F` homogeneous of degree `n`. -/
theorem exists_homogeneous_toPoly_eq [CharZero F] {N : ℕ} {M : MvPolynomial (Fin N) F}
    (hsymm : M.IsSymmetric) {n : ℕ} (hhom : M.IsHomogeneous n) :
    ∃ f : SymFun F, IsHomogeneous f n ∧ toPoly N f = M := by
  obtain ⟨g, hg⟩ := esymmAlgHom_surjective (σ := Fin N) (R := F) (n := N) (by simp) ⟨M, hsymm⟩
  have h0 : toPoly N (eAlgHom N g) = M := by
    have h := congrArg (fun φ => φ g) (toPoly_comp_eAlgHom (F := F) N)
    simp only [AlgHom.comp_apply] at h
    rw [h, hg]
    rfl
  refine ⟨weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) n (eAlgHom N g),
    weightedHomogeneousComponent_isWeightedHomogeneous n _, ?_⟩
  rw [toPoly_weightedHomogeneousComponent, h0, homogeneousComponent_of_mem
    ((mem_homogeneousSubmodule _ _).2 hhom), if_pos rfl]

/-! ### The monomial symmetric functions -/

theorem exists_monomialSF [CharZero F] (μ : YoungDiagram) :
    ∃ f : SymFun F, IsHomogeneous f μ.size ∧ toPoly μ.size f = msymmPoly μ.size μ :=
  exists_homogeneous_toPoly_eq (msymmPoly_isSymmetric _ _)
    (isHomogeneous_msymmPoly (YoungDiagram.length_le_size μ))

/-- The monomial symmetric function `m_μ` (Macdonald I (2.1)): an element of `Λ_F`,
homogeneous of degree `|μ|`, with `toPoly |μ| m_μ = m_μ(x_1, …, x_{|μ|})`. These two
conditions determine it (`SymFun.toPoly_injective_of_homogeneous`). -/
def monomialSF [CharZero F] (μ : YoungDiagram) : SymFun F :=
  Classical.choose (exists_monomialSF μ)

/-- `m_μ` is homogeneous of degree `|μ|`. -/
theorem isHomogeneous_monomialSF [CharZero F] (μ : YoungDiagram) :
    IsHomogeneous (monomialSF μ : SymFun F) μ.size :=
  (Classical.choose_spec (exists_monomialSF μ)).1

/-- `toPoly |μ| m_μ = m_μ(x_1, …, x_{|μ|})`. -/
theorem toPoly_monomialSF [CharZero F] (μ : YoungDiagram) :
    toPoly μ.size (monomialSF μ : SymFun F) = msymmPoly μ.size μ :=
  (Classical.choose_spec (exists_monomialSF μ)).2

open Classical in
/-- For `ℓ(ν) ≤ |μ|`, the coefficient of `m_ν` in `m_μ`, read in `|μ|` variables, is `δ_{νμ}`. -/
theorem monCoeff_monomialSF [CharZero F] (μ ν : YoungDiagram) (hν : ν.length ≤ μ.size) :
    monCoeff μ.size ν (monomialSF μ : SymFun F) = if ν = μ then 1 else 0 := by
  rw [monCoeff, toPoly_monomialSF, coeff_msymmPoly]
  by_cases h : ν = μ
  · subst h
    rw [if_pos (expVec_mem_orbit _ _), if_pos rfl]
  · rw [if_neg h, if_neg fun h' => h (eq_of_expVec_mem_orbit (YoungDiagram.length_le_size μ) hν h')]

/-- If `f` is homogeneous of degree `n`, `ℓ(μ) ≤ n` and `monCoeff n μ f ≠ 0`, then `|μ| = n`. -/
theorem size_eq_of_monCoeff_ne_zero {n : ℕ} {f : SymFun F} (hf : IsHomogeneous f n)
    {μ : YoungDiagram} (hμ : μ.length ≤ n) (h : monCoeff n μ f ≠ 0) : μ.size = n := by
  by_contra hne
  exact h (MvPolynomial.IsHomogeneous.coeff_eq_zero (isHomogeneous_toPoly n hf)
    (by rw [degree_expVec hμ]; exact hne))

/-- **The m-expansion.** A homogeneous `f` of degree `n` equals `Σ_μ monCoeff n μ f · m_μ`,
the sum over the partitions `μ` of length at most `n` with `monCoeff n μ f ≠ 0`. -/
theorem eq_sum_monomialSF [CharZero F] {n : ℕ} {f : SymFun F} (hf : IsHomogeneous f n) :
    f = ∑ μ ∈ (finite_monSupport n f).toFinset, monCoeff n μ f • monomialSF μ := by
  classical
  set S := (finite_monSupport n f).toFinset with hS
  have hmemS : ∀ μ, μ ∈ S ↔ μ.length ≤ n ∧ monCoeff n μ f ≠ 0 :=
    fun μ => Set.Finite.mem_toFinset (finite_monSupport n f)
  have hsize : ∀ μ ∈ S, μ.size = n := fun μ hμ =>
    size_eq_of_monCoeff_ne_zero hf ((hmemS μ).1 hμ).1 ((hmemS μ).1 hμ).2
  have hhom : IsHomogeneous (f - ∑ μ ∈ S, monCoeff n μ f • monomialSF μ) n := by
    refine (weightedHomogeneousSubmodule F (fun k : ℕ+ => (k : ℕ)) n).sub_mem hf
      (Submodule.sum_mem _ fun μ hμ => Submodule.smul_mem _ _ ?_)
    have h := isHomogeneous_monomialSF (F := F) μ
    rw [hsize μ hμ] at h
    exact h
  refine sub_eq_zero.1 (eq_zero_of_monCoeff hhom fun ν hν => ?_)
  have hterm : ∀ μ ∈ S, monCoeff n ν (monCoeff n μ f • monomialSF μ : SymFun F) =
      if ν = μ then monCoeff n μ f else 0 := by
    intro μ hμ
    have h := monCoeff_monomialSF (F := F) μ ν (by rw [hsize μ hμ]; exact hν)
    rw [hsize μ hμ] at h
    rw [monCoeff_smul, h]
    split_ifs <;> simp
  rw [monCoeff_sub, monCoeff_sum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  split_ifs with hνS
  · exact sub_self _
  · have h0 : monCoeff n ν f = 0 := by
      by_contra hne
      exact hνS ((hmemS ν).2 ⟨hν, hne⟩)
    rw [h0, sub_zero]

end SymFun
