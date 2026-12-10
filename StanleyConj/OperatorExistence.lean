import StanleyConj.MonomialBasis

/-!
# An orthogonal triangular family from a triangular self-adjoint operator

The linear algebra of the existence part of Macdonald VI (4.7), the argument after (4.6).
Fix a degree `d` and a linear operator `E` on `Λ_F` such that

* `E` sends homogeneous elements of degree `d` to homogeneous elements of degree `d`;
* `E` is triangular on the monomial basis: for `|λ| = d`, `[m_μ] E m_λ ≠ 0` only for `μ ≤ λ`;
* the diagonal entries `e_λ = [m_λ] E m_λ` are pairwise distinct on the partitions of `d`;
* `⟨E f, g⟩ = ⟨f, E g⟩` for `f, g` homogeneous of degree `d`, where `⟨ , ⟩ = diagForm w`.

* `SymFun.exists_eigenfamily_of_triangular`: there are `P_λ` for `|λ| = d`, homogeneous of
  degree `d`, with `[m_λ] P_λ = 1`, `[m_μ] P_λ ≠ 0` only for `μ ≤ λ`, `E P_λ = e_λ P_λ`, and
  `⟨P_λ, P_μ⟩ = 0` for `λ ≠ μ`.
* `SymFun.exists_isOrthoTriangular_of_operators`: given such an operator for every degree
  (`SymFun.IsTriangularSelfAdjoint`), some family satisfies `IsOrthoTriangular (diagForm w)`.

Proof. For `|λ| = d` let `T = E - e_λ`. On the span of the `m_μ` with `μ < λ` the operator `T`
is triangular with diagonal entries `e_μ - e_λ ≠ 0`, so every element of that span is `T u` for
some `u` in that span (`SymFun.exists_preimage_of_triangular`, by induction along dominance
measured by `YoungDiagram.domMeasure`). The element `T m_λ` lies in that span. With
`T u = T m_λ`, `P_λ = m_λ - u`. Orthogonality:
`e_λ ⟨P_λ, P_μ⟩ = ⟨E P_λ, P_μ⟩ = ⟨P_λ, E P_μ⟩ = e_μ ⟨P_λ, P_μ⟩`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), VI (4.7),
p. 322, the proof of existence, with its equation (1) for the coefficients `u_{λν}`. The book works
with the operator `E` of (4.3) and the scalar product (1.5). Here `E` and the weight `w` are
arbitrary, and the coefficients are obtained by the induction of the proof above.
-/

open MvPolynomial

noncomputable section

namespace SymFun

variable {F : Type*} [Field F]

/-- `f` is homogeneous of degree `d` (with `p_k` of degree `k`) if and only if it lies in the
submodule of weighted homogeneous elements of degree `d`. -/
theorem isHomogeneous_iff_mem {f : SymFun F} {d : ℕ} :
    IsHomogeneous f d ↔ f ∈ weightedHomogeneousSubmodule F (fun k : ℕ+ => (k : ℕ)) d :=
  Iff.rfl

/-- Every monomial coefficient of `0` is `0`. -/
theorem monCoeff_zero (N : ℕ) (μ : YoungDiagram) : monCoeff N μ (0 : SymFun F) = 0 := by
  simp [monCoeff]

variable [CharZero F]

/-- For `|ν| = d`, the coefficient of `m_ν` in `m_ν`, read in `d` variables, is `1`. -/
theorem monCoeff_monomialSF_self {d : ℕ} {ν : YoungDiagram} (hν : ν.size = d) :
    monCoeff d ν (monomialSF ν : SymFun F) = 1 := by
  subst hν
  rw [monCoeff_monomialSF ν ν (YoungDiagram.length_le_size ν), if_pos rfl]

/-- For `|ν| = d`, `ℓ(μ) ≤ d` and `μ ≠ ν`, the coefficient of `m_μ` in `m_ν`, read in `d`
variables, is `0`. -/
theorem monCoeff_monomialSF_of_ne {d : ℕ} {ν μ : YoungDiagram} (hν : ν.size = d)
    (hμ : μ.length ≤ d) (hne : μ ≠ ν) : monCoeff d μ (monomialSF ν : SymFun F) = 0 := by
  subst hν
  rw [monCoeff_monomialSF ν μ hμ, if_neg hne]

/-- A combination of the `m_ν` with `|ν| = d` is homogeneous of degree `d`. -/
theorem isHomogeneous_sum_smul_monomialSF {d : ℕ} (A : Finset YoungDiagram)
    (c : YoungDiagram → F) (hA : ∀ ν ∈ A, ν.size = d) :
    IsHomogeneous (∑ ν ∈ A, c ν • monomialSF ν : SymFun F) d := by
  refine isHomogeneous_iff_mem.2 (Submodule.sum_mem _ fun ν hν => Submodule.smul_mem _ _ ?_)
  have h := isHomogeneous_monomialSF (F := F) ν
  rw [hA ν hν] at h
  exact isHomogeneous_iff_mem.1 h

/-- Let `T` send homogeneous elements of degree `d` to homogeneous elements of degree `d`, let
`[m_μ] T m_ν ≠ 0` (for `|ν| = d`, `ℓ(μ) ≤ d`) imply `μ ≤ ν`, and let `[m_ν] T m_ν ≠ 0` for every
`ν < λ`. If `g` is homogeneous of degree `d` and its nonzero `m_μ`-coefficients all have
`μ < λ` and `domMeasure μ < k`, then `g = T u` for some `u` homogeneous of degree `d` whose
nonzero `m_μ`-coefficients all have `μ < λ`. -/
theorem exists_preimage_of_triangular {d : ℕ} (T : SymFun F →ₗ[F] SymFun F)
    (hhom : ∀ f, IsHomogeneous f d → IsHomogeneous (T f) d)
    (htri : ∀ ν μ : YoungDiagram, ν.size = d → μ.length ≤ d →
      monCoeff d μ (T (monomialSF ν)) ≠ 0 → μ.DomLE ν)
    (lam : YoungDiagram) (hlam : lam.size = d)
    (hdiag : ∀ ν : YoungDiagram, ν.DomLE lam → ν ≠ lam →
      monCoeff d ν (T (monomialSF ν)) ≠ 0) :
    ∀ k : ℕ, ∀ g : SymFun F, IsHomogeneous g d →
      (∀ μ : YoungDiagram, μ.length ≤ d → monCoeff d μ g ≠ 0 →
        μ.DomLE lam ∧ μ ≠ lam ∧ μ.domMeasure < k) →
      ∃ u : SymFun F, IsHomogeneous u d ∧
        (∀ μ : YoungDiagram, μ.length ≤ d → monCoeff d μ u ≠ 0 → μ.DomLE lam ∧ μ ≠ lam) ∧
        T u = g := by
  intro k
  induction k with
  | zero =>
    intro g hg hsupp
    have hg0 : g = 0 := eq_zero_of_monCoeff hg fun μ hμ => by
      by_contra hne
      exact Nat.not_lt_zero _ (hsupp μ hμ hne).2.2
    refine ⟨0, isHomogeneous_iff_mem.2 (Submodule.zero_mem _), ?_, ?_⟩
    · intro μ _ h
      exact absurd (monCoeff_zero d μ) h
    · rw [hg0, map_zero]
  | succ k ih =>
    intro g hg hsupp
    have hfin := (finite_monSupport d g).subset
      (t := {μ | μ.length ≤ d ∧ monCoeff d μ g ≠ 0 ∧ μ.domMeasure = k})
      (fun μ hμ => ⟨hμ.1, hμ.2.1⟩)
    set A := hfin.toFinset with hAdef
    have hA : ∀ ν, ν ∈ A ↔ ν.length ≤ d ∧ monCoeff d ν g ≠ 0 ∧ ν.domMeasure = k :=
      fun ν => Set.Finite.mem_toFinset hfin
    have hAlam : ∀ ν ∈ A, ν.DomLE lam ∧ ν ≠ lam := fun ν hν => by
      obtain ⟨h1, h2, _⟩ := (hA ν).1 hν
      exact ⟨(hsupp ν h1 h2).1, (hsupp ν h1 h2).2.1⟩
    have hsizeA : ∀ ν ∈ A, ν.size = d := fun ν hν => (hAlam ν hν).1.1.trans hlam
    obtain ⟨u₀, hu₀⟩ : ∃ u₀ : SymFun F, u₀ = ∑ ν ∈ A,
        (monCoeff d ν g / monCoeff d ν (T (monomialSF ν))) • monomialSF ν := ⟨_, rfl⟩
    have hu₀hom : IsHomogeneous u₀ d := by
      rw [hu₀]
      exact isHomogeneous_sum_smul_monomialSF A _ hsizeA
    have hTu₀ : T u₀ = ∑ ν ∈ A,
        (monCoeff d ν g / monCoeff d ν (T (monomialSF ν))) • T (monomialSF ν) := by
      rw [hu₀, map_sum]
      exact Finset.sum_congr rfl fun ν _ => LinearMap.map_smul T _ _
    obtain ⟨g', hg'def⟩ : ∃ g' : SymFun F, g' = g - T u₀ := ⟨_, rfl⟩
    have hg' : IsHomogeneous g' d := by
      rw [hg'def]
      exact isHomogeneous_iff_mem.2 (Submodule.sub_mem _ hg (hhom u₀ hu₀hom))
    have hcoeff : ∀ μ, monCoeff d μ g' = monCoeff d μ g - ∑ ν ∈ A,
        monCoeff d ν g / monCoeff d ν (T (monomialSF ν)) * monCoeff d μ (T (monomialSF ν)) := by
      intro μ
      rw [hg'def, monCoeff_sub, hTu₀, monCoeff_sum]
      simp only [monCoeff_smul]
    have hsupp' : ∀ μ : YoungDiagram, μ.length ≤ d → monCoeff d μ g' ≠ 0 →
        μ.DomLE lam ∧ μ ≠ lam ∧ μ.domMeasure < k := by
      intro μ hμ hne
      rw [hcoeff] at hne
      by_cases hμA : μ ∈ A
      · exfalso
        apply hne
        obtain ⟨_, _, hkμ⟩ := (hA μ).1 hμA
        rw [Finset.sum_eq_single μ]
        · rw [div_mul_cancel₀ _ (hdiag μ (hAlam μ hμA).1 (hAlam μ hμA).2), sub_self]
        · intro ν hν hνμ
          by_contra hprod
          have hdom := htri ν μ (hsizeA ν hν) hμ (right_ne_zero_of_mul hprod)
          have hlt := YoungDiagram.domMeasure_lt hdom (Ne.symm hνμ)
          rw [hkμ, ((hA ν).1 hν).2.2] at hlt
          exact lt_irrefl _ hlt
        · intro h
          exact absurd hμA h
      · by_cases hgμ : monCoeff d μ g ≠ 0
        · obtain ⟨h1, h2, h3⟩ := hsupp μ hμ hgμ
          refine ⟨h1, h2, ?_⟩
          have : μ.domMeasure ≠ k := fun hk => hμA ((hA μ).2 ⟨hμ, hgμ, hk⟩)
          omega
        · push_neg at hgμ
          rw [hgμ, zero_sub, neg_ne_zero] at hne
          obtain ⟨ν, hν, hνne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          have hdom := htri ν μ (hsizeA ν hν) hμ (right_ne_zero_of_mul hνne)
          have hμν : μ ≠ ν := fun h => hμA (h ▸ hν)
          have hlt := YoungDiagram.domMeasure_lt hdom hμν
          have hkν := ((hA ν).1 hν).2.2
          obtain ⟨hνlam, hνne'⟩ := hAlam ν hν
          have h1 := YoungDiagram.domMeasure_lt hνlam hνne'
          refine ⟨hdom.trans hνlam, ?_, by omega⟩
          intro hμlam
          rw [hμlam] at hlt
          omega
    obtain ⟨u', hu'hom, hu'supp, hTu'⟩ := ih g' hg' hsupp'
    refine ⟨u₀ + u', isHomogeneous_iff_mem.2 (Submodule.add_mem _ hu₀hom hu'hom), ?_, ?_⟩
    · intro μ hμ hne
      rw [monCoeff_add] at hne
      by_cases h0μ : monCoeff d μ u₀ = 0
      · rw [h0μ, zero_add] at hne
        exact hu'supp μ hμ hne
      · rw [hu₀, monCoeff_sum] at h0μ
        obtain ⟨ν, hν, hνne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0μ
        rw [monCoeff_smul] at hνne
        have hμν : μ = ν := by
          by_contra hμν
          exact hνne (by rw [monCoeff_monomialSF_of_ne (hsizeA ν hν) hμ hμν, mul_zero])
        rw [hμν]
        exact hAlam ν hν
    · rw [map_add, hTu', hg'def]
      abel

/-- Let `E` send homogeneous elements of degree `d` to homogeneous elements of degree `d`, be
triangular on the `m_λ` with `|λ| = d`, and have diagonal entries `[m_λ] E m_λ = e_λ`. For
`|λ| = d` with `e_μ ≠ e_λ` for every `μ < λ`, there is `f` homogeneous of degree `d` with
`[m_λ] f = 1`, `[m_μ] f ≠ 0` only for `μ ≤ λ`, and `E f = e_λ f`. -/
theorem exists_eigenvector_of_triangular {d : ℕ} {E : SymFun F →ₗ[F] SymFun F}
    {e : YoungDiagram → F}
    (hhom : ∀ f, IsHomogeneous f d → IsHomogeneous (E f) d)
    (htri : ∀ lam μ : YoungDiagram, lam.size = d → μ.length ≤ d →
      monCoeff d μ (E (monomialSF lam)) ≠ 0 → μ.DomLE lam)
    (hdiag : ∀ lam, lam.size = d → monCoeff d lam (E (monomialSF lam)) = e lam)
    (lam : YoungDiagram) (hlam : lam.size = d)
    (hne : ∀ μ, μ.DomLE lam → μ ≠ lam → e μ ≠ e lam) :
    ∃ f : SymFun F, IsHomogeneous f d ∧ monCoeff d lam f = 1 ∧
      (∀ μ, μ.length ≤ d → monCoeff d μ f ≠ 0 → μ.DomLE lam) ∧ E f = e lam • f := by
  obtain ⟨T, hT⟩ : ∃ T : SymFun F →ₗ[F] SymFun F, ∀ f, T f = E f - e lam • f :=
    ⟨E - e lam • LinearMap.id, fun f => by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]⟩
  have hThom : ∀ f, IsHomogeneous f d → IsHomogeneous (T f) d := fun f hf => by
    rw [hT]
    exact isHomogeneous_iff_mem.2 (Submodule.sub_mem _ (hhom f hf) (Submodule.smul_mem _ _ hf))
  have hTtri : ∀ ν μ : YoungDiagram, ν.size = d → μ.length ≤ d →
      monCoeff d μ (T (monomialSF ν)) ≠ 0 → μ.DomLE ν := by
    intro ν μ hν hμ h
    rw [hT, monCoeff_sub, monCoeff_smul] at h
    by_cases hμν : μ = ν
    · rw [hμν]
      exact YoungDiagram.DomLE.refl ν
    · rw [monCoeff_monomialSF_of_ne hν hμ hμν, mul_zero, sub_zero] at h
      exact htri ν μ hν hμ h
  have hTdiag_eq : ∀ ν : YoungDiagram, ν.size = d →
      monCoeff d ν (T (monomialSF ν)) = e ν - e lam := by
    intro ν hν
    rw [hT, monCoeff_sub, monCoeff_smul, hdiag ν hν, monCoeff_monomialSF_self hν, mul_one]
  have hTdiag : ∀ ν : YoungDiagram, ν.DomLE lam → ν ≠ lam →
      monCoeff d ν (T (monomialSF ν)) ≠ 0 := by
    intro ν hν hνne
    rw [hTdiag_eq ν (hν.1.trans hlam)]
    exact sub_ne_zero.2 (hne ν hν hνne)
  have hlamlen : lam.length ≤ d := by
    rw [← hlam]
    exact YoungDiagram.length_le_size lam
  have hmhom : IsHomogeneous (monomialSF lam : SymFun F) d := by
    rw [← hlam]
    exact isHomogeneous_monomialSF lam
  have hgsupp : ∀ μ : YoungDiagram, μ.length ≤ d → monCoeff d μ (T (monomialSF lam)) ≠ 0 →
      μ.DomLE lam ∧ μ ≠ lam ∧ μ.domMeasure < lam.domMeasure := by
    intro μ hμ h
    have hdom := hTtri lam μ hlam hμ h
    have hμlam : μ ≠ lam := by
      intro hμl
      rw [hμl, hTdiag_eq lam hlam, sub_self] at h
      exact h rfl
    exact ⟨hdom, hμlam, YoungDiagram.domMeasure_lt hdom hμlam⟩
  obtain ⟨u, huhom, husupp, hTu⟩ := exists_preimage_of_triangular T hThom hTtri lam hlam hTdiag
    lam.domMeasure (T (monomialSF lam)) (hThom _ hmhom) hgsupp
  refine ⟨monomialSF lam - u, isHomogeneous_iff_mem.2 (Submodule.sub_mem _ hmhom huhom),
    ?_, ?_, ?_⟩
  · have h0 : monCoeff d lam u = 0 := by
      by_contra hne'
      exact (husupp lam hlamlen hne').2 rfl
    rw [monCoeff_sub, monCoeff_monomialSF_self hlam, h0, sub_zero]
  · intro μ hμ hne'
    rw [monCoeff_sub] at hne'
    by_cases hμl : μ = lam
    · rw [hμl]
      exact YoungDiagram.DomLE.refl lam
    · rw [monCoeff_monomialSF_of_ne hlam hμ hμl, zero_sub, neg_ne_zero] at hne'
      exact (husupp μ hμ hne').1
  · have h1 : T (monomialSF lam - u) = 0 := by rw [map_sub, hTu, sub_self]
    rw [hT] at h1
    exact sub_eq_zero.1 h1

/-- **Existence in Macdonald VI (4.7), p. 322, for one degree.** Let `E` be a linear operator on
`Λ_F` that sends homogeneous elements of degree `d` to homogeneous elements of degree `d`, is
triangular on the `m_λ` with `|λ| = d` (`[m_μ] E m_λ ≠ 0` only for `μ ≤ λ`), has diagonal
entries `[m_λ] E m_λ = e_λ` that are pairwise distinct for `|λ| = d`, and satisfies
`⟨E f, g⟩ = ⟨f, E g⟩` for `f, g` homogeneous of degree `d`. Then there are `P_λ` such that for
`|λ| = d`, `P_λ` is homogeneous of degree `d`, `[m_λ] P_λ = 1`, `[m_μ] P_λ ≠ 0` only for
`μ ≤ λ`, and `E P_λ = e_λ P_λ`, and `⟨P_λ, P_μ⟩ = 0` for `λ ≠ μ` with `|λ| = |μ| = d`. -/
theorem exists_eigenfamily_of_triangular {w : PowType → F} {d : ℕ}
    {E : SymFun F →ₗ[F] SymFun F} {e : YoungDiagram → F}
    (hhom : ∀ f, IsHomogeneous f d → IsHomogeneous (E f) d)
    (htri : ∀ lam μ : YoungDiagram, lam.size = d → μ.length ≤ d →
      monCoeff d μ (E (monomialSF lam)) ≠ 0 → μ.DomLE lam)
    (hdiag : ∀ lam, lam.size = d → monCoeff d lam (E (monomialSF lam)) = e lam)
    (hdist : ∀ lam μ, lam.size = d → μ.size = d → lam ≠ μ → e lam ≠ e μ)
    (hself : ∀ f g, IsHomogeneous f d → IsHomogeneous g d →
      diagForm w (E f) g = diagForm w f (E g)) :
    ∃ P : YoungDiagram → SymFun F,
      (∀ lam, lam.size = d →
        IsHomogeneous (P lam) d ∧ monCoeff d lam (P lam) = 1 ∧
        (∀ μ, μ.length ≤ d → monCoeff d μ (P lam) ≠ 0 → μ.DomLE lam) ∧
        E (P lam) = e lam • P lam) ∧
      (∀ lam μ, lam.size = d → μ.size = d → lam ≠ μ → diagForm w (P lam) (P μ) = 0) := by
  have key : ∀ lam : YoungDiagram, ∃ f : SymFun F, lam.size = d →
      IsHomogeneous f d ∧ monCoeff d lam f = 1 ∧
      (∀ μ, μ.length ≤ d → monCoeff d μ f ≠ 0 → μ.DomLE lam) ∧ E f = e lam • f := by
    intro lam
    by_cases hlam : lam.size = d
    · obtain ⟨f, hf⟩ := exists_eigenvector_of_triangular hhom htri hdiag lam hlam
        (fun μ hμ hne => hdist μ lam (hμ.1.trans hlam) hlam hne)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => absurd h hlam⟩
  choose P hP using key
  refine ⟨P, fun lam hlam => hP lam hlam, ?_⟩
  intro lam μ hlam hμ hne
  obtain ⟨hl1, -, -, hl4⟩ := hP lam hlam
  obtain ⟨hm1, -, -, hm4⟩ := hP μ hμ
  have h := hself (P lam) (P μ) hl1 hm1
  rw [hl4, hm4, diagForm_smul_right, diagForm_comm w (e lam • P lam), diagForm_smul_right,
    diagForm_comm w (P μ)] at h
  have hsub : (e lam - e μ) * diagForm w (P lam) (P μ) = 0 := by rw [sub_mul, h, sub_self]
  exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 (hdist lam μ hlam hμ hne))

/-- The hypotheses of `SymFun.exists_eigenfamily_of_triangular` for one degree `d`: `E` sends
homogeneous elements of degree `d` to homogeneous elements of degree `d`, is triangular on the
`m_λ` with `|λ| = d`, has diagonal entries `[m_λ] E m_λ = e λ` that are pairwise distinct for
`|λ| = d`, and is self-adjoint for `diagForm w` on homogeneous elements of degree `d`. -/
structure IsTriangularSelfAdjoint (w : PowType → F) (d : ℕ) (E : SymFun F →ₗ[F] SymFun F)
    (e : YoungDiagram → F) : Prop where
  hom : ∀ f, IsHomogeneous f d → IsHomogeneous (E f) d
  tri : ∀ lam μ : YoungDiagram, lam.size = d → μ.length ≤ d →
    monCoeff d μ (E (monomialSF lam)) ≠ 0 → μ.DomLE lam
  diag : ∀ lam, lam.size = d → monCoeff d lam (E (monomialSF lam)) = e lam
  dist : ∀ lam μ, lam.size = d → μ.size = d → lam ≠ μ → e lam ≠ e μ
  self : ∀ f g, IsHomogeneous f d → IsHomogeneous g d →
    diagForm w (E f) g = diagForm w f (E g)

/-- Given, for every degree `d`, an operator `E d` with eigenvalues `e d` satisfying
`IsTriangularSelfAdjoint w d (E d) (e d)`, some family `P` satisfies
`IsOrthoTriangular (diagForm w) P` and `E |λ| P_λ = e |λ| λ • P_λ` for every `λ`. -/
theorem exists_isOrthoTriangular_eigen_of_operators {w : PowType → F}
    {E : ℕ → SymFun F →ₗ[F] SymFun F} {e : ℕ → YoungDiagram → F}
    (hE : ∀ d, IsTriangularSelfAdjoint w d (E d) (e d)) :
    ∃ P : YoungDiagram → SymFun F, IsOrthoTriangular (diagForm w) P ∧
      ∀ lam, E lam.size (P lam) = e lam.size lam • P lam := by
  have key := fun d => exists_eigenfamily_of_triangular (hE d).hom (hE d).tri (hE d).diag
    (hE d).dist (hE d).self
  choose Q hQ using key
  refine ⟨fun lam => Q lam.size lam, ⟨fun lam => ((hQ _).1 lam rfl).1,
    fun lam => ((hQ _).1 lam rfl).2.1, fun lam μ => ((hQ _).1 lam rfl).2.2.1 μ, ?_⟩,
    fun lam => ((hQ _).1 lam rfl).2.2.2⟩
  intro lam μ hne
  by_cases hs : lam.size = μ.size
  · show diagForm w (Q lam.size lam) (Q μ.size μ) = 0
    rw [← hs]
    exact (hQ lam.size).2 lam μ rfl hs.symm hne
  · exact diagForm_eq_zero_of_isHomogeneous w ((hQ _).1 lam rfl).1 ((hQ _).1 μ rfl).1 hs

/-- **Existence in Macdonald VI (4.7), p. 322.** Given, for every degree `d`, an operator `E d` with
eigenvalues `e d` satisfying `IsTriangularSelfAdjoint w d (E d) (e d)`, some family `P`
satisfies `IsOrthoTriangular (diagForm w) P`. -/
theorem exists_isOrthoTriangular_of_operators {w : PowType → F}
    {E : ℕ → SymFun F →ₗ[F] SymFun F} {e : ℕ → YoungDiagram → F}
    (hE : ∀ d, IsTriangularSelfAdjoint w d (E d) (e d)) :
    ∃ P : YoungDiagram → SymFun F, IsOrthoTriangular (diagForm w) P :=
  (exists_isOrthoTriangular_eigen_of_operators hE).imp fun _ h => h.1

end SymFun
