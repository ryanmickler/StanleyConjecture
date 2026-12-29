import StanleyConj.GenTangentCone
import StanleyConj.StanleySumDefs
import StanleyConj.MWPairFormProof
import StanleyConj.SchurPieri
import StanleyConj.HiveKTT

/-!
# Splittings of general triples and the factorization of King, Tollu and Toumazet

This file states, for a general triple `T = (μ, ν; λ)`, the splitting statements of
`ktt_tangent_cones_note.tex` §1 and §6: the factorization of the Littlewood–Richardson coefficient
of King, Tollu and Toumazet, and Geometric KTT, the factorization of the tangent cone `TC_T` of the
union correspondence into the tangent cones of the two factors of a splitting. The statements
for `ν = (2, 1^k)` are in `KTTDefs.lean`. The tangent-cone tools (`IsLinearIso`, `prodIdeal`,
`stab`, `tcAt`) are in `GenTangentCone.lean`.

**Sources.**
* `ktt_tangent_cones_note.tex` (version of 8 December 2026), §1 and §6, Definition 1.1, Statement
  1.2, Proposition 1.3, Corollaries 2.4 and 5.5, equation (6.1) and Computation 6.2. Ours,
  unpublished.
* `union_correspondence_note.tex` (version of 7 December 2026), for the union correspondence `𝔏`.
  Ours, unpublished.
* R. C. King, C. Tollu, F. Toumazet, *Factorisation of Littlewood–Richardson coefficients*,
  J. Combin. Theory Ser. A 116 (2009), 314–333, Theorem 1.4.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), I (3.9), (4.8)
  and (5.17).
* R. Mickler, arXiv:2401.01582v3, §4, for the numbering of rows in `hornPart`.

For a triple `T`, `H_n` is the Hilbert scheme of `n` points of `ℂ^2`, and
`I_T = (I_μ, I_ν, I_λ)` is the point of `H_{|μ|} × H_{|ν|} × H_{|λ|}` given by the three monomial
ideals. `𝔏` is the union correspondence, and its ideal in the chart at `I_T` is `unionIdeal`.
`TC_T` is the tangent cone of `𝔏` at `I_T` in the chart coordinates (`Triple.tc`). The torus
`𝕋 = (ℂ^×)^2` acts on `ℂ^2` with the characters `ε₁`, `ε₂`, and the chart coordinates have the
weights `wT`.

* **Cones of triples** (`Triple`, `ConeProdIso`, `SmoothAtDim`, `TwistedStableIso`).
* **Partitions** (`subRows`, `IsSplitting`, `hornPart`, `IsEssentialHorn`).
* **Factorization theorem, proved**: `king_tollu_toumazet2009_thm_1_4_lr_factorization_essential_horn`
  (King–Tollu–Toumazet, by a bijection of integer hives in `HiveKTT.lean`).
* **Results of Macdonald's book, proved**: `macdonald1995_i_eq_5_17_schur_pieri_column_for_ktt`
  (Macdonald I (5.17) with I (3.9), proof in `SchurPieri.lean`) and
  `macdonald1995_i_eq_4_8_schur_orthonormal_for_ktt` (Macdonald I (4.8), proof in
  `SchurFacts.lean`).
* **One-row statements**, proved in `GenKTTSchur.lean`: `LrCoeffRectOne`,
  `EssentialHornSingleton`.
* **Geometric KTT** (`KTTStatement`, Statement 1.2), proved as `kttStatement_holds` in
  `GenKTTTheorem.lean`. The form in simultaneous ambient coordinates is `GeometricKTT` in
  `GenKTTGrading.lean`, proved as `geometricKTT_holds` in `GenKTTAmbientTheorem.lean`.
  `GenKTTSupport.lean` proves `SplittingOnUnion` (Proposition 1.3 (i)), Statement 1.2 (a), and
  Statement 1.2 (b) for parents of multiplicity one.
* **Open statements**, not proved in Lean: `FirstRowLin` and `FirstRowTC` ((6.1)), and
  `FirstRowClassId` (Computation 6.2).
-/

open MvPolynomial Geo SymFun

namespace UnionCorr

namespace KTT

noncomputable section

/-! ## Cones of triples -/

/-- A triple `(μ, ν, λ)`. -/
abbrev Triple := YoungDiagram × YoungDiagram × YoungDiagram

namespace Triple

/-- The chart coordinates at `I_T`. -/
abbrev V (T : Triple) : Type := TVar T.1 T.2.1 T.2.2

/-- The ideal of the tangent cone `TC_T`. -/
abbrev tc (T : Triple) : Ideal (MvPolynomial T.V ℂ) := tangentConeIdeal (unionIdeal T.1 T.2.1 T.2.2)

/-- The weights of the chart coordinates. -/
abbrev w (T : Triple) : T.V → TBasis →₀ ℤ := wT T.1 T.2.1 T.2.2

/-- The point `I_T` lies on the union correspondence `𝔏`. -/
abbrev OnU (T : Triple) : Prop := OnUnion T.1 T.2.1 T.2.2

end Triple

/-- `TC_T ≅ TC_{T'} × TC_{T''}` by a linear map (`ktt_tangent_cones_note.tex`, Statement 1.2 (b),
Cor. 2.4 (i), Cor. 5.5). It contains Statement 1.2 (a): `prodIdeal` is `⊤` exactly when a factor
is. -/
def ConeProdIso (T T' T'' : Triple) : Prop :=
  ∃ e : (MvPolynomial T.V ℂ ⧸ T.tc) ≃ₐ[ℂ] (MvPolynomial (T'.V ⊕ T''.V) ℂ ⧸ prodIdeal T'.tc T''.tc),
    IsLinearIso e

/-- `𝔏` is smooth at `I_T` of dimension `d`: `TC_T` is linearly a vector space of dimension `d`. -/
def SmoothAtDim (T : Triple) (d : ℕ) : Prop :=
  ∃ e : (MvPolynomial T.V ℂ ⧸ T.tc) ≃ₐ[ℂ]
      (MvPolynomial (Fin d) ℂ ⧸ (⊥ : Ideal (MvPolynomial (Fin d) ℂ))),
    IsLinearIso e

/-- **The twisted equivariance** of Statement 1.2 (c) and Cor. 2.4 (ii), in the stable form. There
are a polynomial ring `ℂ[τ]` in finitely many variables with weights `wτ`, a grading `g : τ → ℤ`,
an ideal `Jτ` homogeneous for the total degree and for `g`, numbers `a`, `b` with weights `La` on
`ℂ^a` and `Lb` on `ℂ^b`, and two linear isomorphisms. The first is `TC_T × ℂ^a ≅ ℂ[τ]/Jτ`,
equivariant for the chart weights of `T` extended by `La` and the weights `wτ + g · ε₂`. The second
is `ℂ[τ]/Jτ ≅ (TC_{T'} × TC_{T''}) × ℂ^b`, equivariant for `wτ` and the chart weights of `T'` and
`T''` extended by `Lb`. The grading `g` is that of a one-parameter group preserving the cone, which
need not be diagonal in the chart coordinates of `T'` and `T''`. -/
def TwistedStableIso (T T' T'' : Triple) : Prop :=
  ∃ (τ : Type) (_ : Fintype τ) (Jτ : Ideal (MvPolynomial τ ℂ)) (wτ : τ → TBasis →₀ ℤ) (g : τ → ℤ)
    (a b : ℕ) (La : Fin a → TBasis →₀ ℤ) (Lb : Fin b → TBasis →₀ ℤ)
    (e₁ : (MvPolynomial (T.V ⊕ Fin a) ℂ ⧸ stab T.tc a) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ Jτ))
    (e₂ : (MvPolynomial τ ℂ ⧸ Jτ) ≃ₐ[ℂ]
      (MvPolynomial ((T'.V ⊕ T''.V) ⊕ Fin b) ℂ ⧸ stab (prodIdeal T'.tc T''.tc) b)),
    Window.IsConeIdeal Jτ ∧ IsHomogeneousIdeal (fun v => Finsupp.single () (g v)) Jτ ∧
    IsLinearIso e₁ ∧ IsLinearIso e₂ ∧
    IsEquivariant (Sum.elim T.w La) (fun v => wτ v + g v • wt2 0 1) e₁ ∧
    IsEquivariant wτ (Sum.elim (Sum.elim T'.w T''.w) Lb) e₂

/-! ## Splittings and Horn triples (`ktt_tangent_cones_note.tex` §1) -/

/-- `ρ_A`: the rows `ρ_r`, `r ∈ A`, as a partition (rows of length `0` allowed). -/
def subRows (ρ : YoungDiagram) (A : Finset ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens ((A.val.map ρ.rowLen).sort (· ≥ ·)) (Multiset.pairwise_sort _ _).sortedGE

/-- `ρ_Ā`. The rows of number at least `ρ.colLen 0` have length `0` and are left out. -/
def subRowsCompl (ρ : YoungDiagram) (A : Finset ℕ) : YoungDiagram :=
  subRows ρ (Finset.range (ρ.colLen 0) \ A)

/-- **Definition 1.1** of `ktt_tangent_cones_note.tex`: `I`, `J`, `K` are sets of rows of `μ`, `ν`,
`λ` with `|λ_K| = |μ_I| + |ν_J|`. -/
def IsSplitting (μ ν lam : YoungDiagram) (I J K : Finset ℕ) : Prop :=
  (subRows lam K).size = (subRows μ I).size + (subRows ν J).size

/-- The factor `T' = (μ_I, ν_J; λ_K)`. -/
def fac1 (μ ν lam : YoungDiagram) (I J K : Finset ℕ) : Triple :=
  (subRows μ I, subRows ν J, subRows lam K)

/-- The factor `T'' = (μ_Ī, ν_J̄; λ_K̄)`. -/
def fac2 (μ ν lam : YoungDiagram) (I J K : Finset ℕ) : Triple :=
  (subRowsCompl μ I, subRowsCompl ν J, subRowsCompl lam K)

/-- `p(I)`: the partition with the parts `i_a - a` for `I = {i_0 < i_1 < …}`, rows numbered from
`0` (`ktt_tangent_cones_note.tex` §1), where Mickler, arXiv:2401.01582v3 §4, numbers from `1`. -/
def hornPart (I : Finset ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens
    ((((I.sort (· ≤ ·)).mapIdx fun a i => i - a : List ℕ) : Multiset ℕ).sort (· ≥ ·))
    (Multiset.pairwise_sort _ _).sortedGE

/-- A Horn triple: `|I| = |J| = |K|` and `c^{p(K)}_{p(I) p(J)} > 0`. -/
def IsHornTriple (I J K : Finset ℕ) : Prop :=
  I.card = J.card ∧ J.card = K.card ∧ 0 < lrCoeff (hornPart I) (hornPart J) (hornPart K)

/-- An essential Horn triple: `|I| = |J| = |K|` and `c^{p(K)}_{p(I) p(J)} = 1`. -/
def IsEssentialHorn (I J K : Finset ℕ) : Prop :=
  I.card = J.card ∧ J.card = K.card ∧ lrCoeff (hornPart I) (hornPart J) (hornPart K) = 1

/-! ## Results from the literature, proved -/

private lemma subRows_sort_eq (ρ : YoungDiagram) (A : Finset ℕ) :
    (A.val.map ρ.rowLen).sort (· ≥ ·) = (A.sort (· ≤ ·)).map ρ.rowLen := by
  have hperm : ((A.val.map ρ.rowLen).sort (· ≥ ·)).Perm ((A.sort (· ≤ ·)).map ρ.rowLen) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.map_coe, Finset.sort_eq]
  have h1 : ((A.val.map ρ.rowLen).sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have h2 : ((A.sort (· ≤ ·)).map ρ.rowLen).Pairwise (· ≥ ·) :=
    (A.pairwise_sort (· ≤ ·)).map ρ.rowLen (fun _ _ h => ρ.rowLen_anti _ _ h)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) h1 h2

private lemma rowLen_ofRowLens_nat (w : List ℕ) (hw : w.SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens w hw).rowLen i = w.getD i 0 := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact YoungDiagram.rowLen_ofRowLens ⟨i, hi⟩
  · push Not at hi
    rw [List.getD_eq_default _ _ hi]
    by_contra hne
    have hpos : 0 < (YoungDiagram.ofRowLens w hw).rowLen i := Nat.pos_of_ne_zero hne
    have hmem : (i, 0) ∈ YoungDiagram.ofRowLens w hw :=
      (YoungDiagram.ofRowLens w hw).mem_iff_lt_rowLen.mpr hpos
    rw [YoungDiagram.mem_ofRowLens] at hmem
    exact (not_lt_of_ge hi) hmem.1

private lemma rowLen_subRows_orderEmbOfFin_local (ρ : YoungDiagram) {A : Finset ℕ} {r : ℕ}
    (hc : A.card = r) (a : Fin r) :
    (subRows ρ A).rowLen a.val = ρ.rowLen (A.orderEmbOfFin hc a) := by
  rw [subRows, rowLen_ofRowLens_nat]
  have hlen : ((A.val.map ρ.rowLen).sort (· ≥ ·)).length = r := by
    rw [Multiset.length_sort, Multiset.card_map, ← Finset.card_def, hc]
  have hlt : a.val < ((A.val.map ρ.rowLen).sort (· ≥ ·)).length := hlen.symm ▸ a.isLt
  rw [List.getD_eq_getElem _ _ hlt]
  have hsort := subRows_sort_eq ρ A
  have hlt2 : a.val < (A.sort (· ≤ ·)).length := by rw [Finset.length_sort, hc]; exact a.isLt
  calc ((A.val.map ρ.rowLen).sort (· ≥ ·))[a.val]'hlt
      = ((A.sort (· ≤ ·)).map ρ.rowLen)[a.val]'(by simpa [List.length_map] using hlt2) := by
        simp only [hsort]
    _ = ρ.rowLen ((A.sort (· ≤ ·))[a.val]'hlt2) := List.getElem_map _
    _ = ρ.rowLen (A.orderEmbOfFin hc a) := by
        rw [Finset.orderEmbOfFin_apply]; rfl

private lemma colLen_subRows_le_card (ρ : YoungDiagram) (A : Finset ℕ) :
    (subRows ρ A).colLen 0 ≤ A.card := by
  by_contra h
  push Not at h
  have hmem : (A.card, 0) ∈ subRows ρ A := (subRows ρ A).mem_iff_lt_colLen.mpr h
  have hpos : 0 < (subRows ρ A).rowLen A.card := (subRows ρ A).mem_iff_lt_rowLen.mp hmem
  rw [subRows, rowLen_ofRowLens_nat] at hpos
  have hlen : ((A.val.map ρ.rowLen).sort (· ≥ ·)).length = A.card := by
    rw [Multiset.length_sort, Multiset.card_map, Finset.card_def]
  rw [List.getD_eq_default _ _ hlen.le] at hpos
  exact lt_irrefl 0 hpos

private lemma size_subRows_eq_sum (ρ : YoungDiagram) (A : Finset ℕ) :
    (subRows ρ A).size = ∑ i ∈ A, ρ.rowLen i := by
  rw [(subRows ρ A).size_eq_sum_range (n := A.card) (colLen_subRows_le_card ρ A)]
  have h1 : ∑ i ∈ Finset.range A.card, (subRows ρ A).rowLen i =
      ∑ a : Fin A.card, (subRows ρ A).rowLen a.val := (Fin.sum_univ_eq_sum_range _ _).symm
  rw [h1]
  have h2 : ∑ a : Fin A.card, (subRows ρ A).rowLen a.val =
      ∑ a : Fin A.card, ρ.rowLen (A.orderEmbOfFin rfl a) :=
    Finset.sum_congr rfl fun a _ => rowLen_subRows_orderEmbOfFin_local ρ rfl a
  rw [h2]
  refine Finset.sum_bij (fun a _ => A.orderEmbOfFin rfl a)
    (fun a _ => A.orderEmbOfFin_mem rfl a)
    (fun a₁ _ a₂ _ h => (A.orderEmbOfFin rfl).injective h)
    (fun i hi => ?_) (fun _ _ => rfl)
  have hr : i ∈ Set.range (A.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hi
  obtain ⟨a, rfl⟩ := hr
  exact ⟨a, Finset.mem_univ a, rfl⟩

private lemma subRowsCompl_eq_subRows_sdiff (ρ : YoungDiagram) (A : Finset ℕ) {N : ℕ}
    (hN : ρ.colLen 0 ≤ N) :
    subRowsCompl ρ A = subRows ρ (Finset.range N \ A) := by
  set S₀ := Finset.range (ρ.colLen 0) \ A
  set S₁ := Finset.range N \ A
  have hsub : S₀ ⊆ S₁ := Finset.sdiff_subset_sdiff (Finset.range_subset_range.mpr hN) subset_rfl
  have hsort_app : S₁.sort (· ≤ ·) = S₀.sort (· ≤ ·) ++ (S₁ \ S₀).sort (· ≤ ·) := by
    have hperm : (S₁.sort (· ≤ ·)).Perm (S₀.sort (· ≤ ·) ++ (S₁ \ S₀).sort (· ≤ ·)) := by
      rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Finset.sort_eq, Finset.sort_eq, Finset.sort_eq]
      have hdu : S₀.disjUnion (S₁ \ S₀) Finset.disjoint_sdiff = S₁ := by
        rw [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset hsub]
      rw [← Finset.disjUnion_val S₀ (S₁ \ S₀) Finset.disjoint_sdiff, hdu]
    have h1 : (S₁.sort (· ≤ ·)).Pairwise (· ≤ ·) := S₁.pairwise_sort (· ≤ ·)
    have h2 : (S₀.sort (· ≤ ·) ++ (S₁ \ S₀).sort (· ≤ ·)).Pairwise (· ≤ ·) := by
      rw [List.pairwise_append]
      refine ⟨S₀.pairwise_sort _, (S₁ \ S₀).pairwise_sort _, fun x hx y hy => ?_⟩
      rw [Finset.mem_sort] at hx hy
      have hxlt : x < ρ.colLen 0 := Finset.mem_range.mp (Finset.mem_sdiff.mp hx).1
      have hyge : ρ.colLen 0 ≤ y := by
        by_contra hlt; push Not at hlt
        exact (Finset.mem_sdiff.mp hy).2
          (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2⟩)
      exact hxlt.le.trans hyge
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) h1 h2
  refine YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ => ?_)
  change (i, j) ∈ subRowsCompl ρ A ↔ (i, j) ∈ subRows ρ S₁
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
  suffices h : (subRows ρ S₀).rowLen i = (subRows ρ S₁).rowLen i by rw [subRowsCompl, h]
  rw [subRows, subRows, rowLen_ofRowLens_nat, rowLen_ofRowLens_nat,
    subRows_sort_eq, subRows_sort_eq, hsort_app, List.map_append]
  by_cases hi : i < ((S₀.sort (· ≤ ·)).map ρ.rowLen).length
  · rw [List.getD_eq_getElem _ _ hi,
      List.getD_eq_getElem _ _ (hi.trans_le (by simp)),
      List.getElem_append_left hi]
  · push Not at hi
    rw [List.getD_eq_default _ _ hi]
    by_cases hi1 : i < ((S₀.sort (· ≤ ·)).map ρ.rowLen ++ ((S₁ \ S₀).sort (· ≤ ·)).map ρ.rowLen).length
    · rw [List.getD_eq_getElem _ _ hi1, List.getElem_append_right hi, List.getElem_map]
      symm
      have hmem : ((S₁ \ S₀).sort (· ≤ ·))[i - ((S₀.sort (· ≤ ·)).map ρ.rowLen).length]'(by
          simp [List.length_append, List.length_map] at hi hi1 ⊢; omega) ∈ S₁ \ S₀ :=
        (Finset.mem_sort _).mp (List.getElem_mem _)
      have hge : ρ.colLen 0 ≤ ((S₁ \ S₀).sort (· ≤ ·))[i - ((S₀.sort (· ≤ ·)).map ρ.rowLen).length]'(by
          simp [List.length_append, List.length_map] at hi hi1 ⊢; omega) := by
        by_contra hlt; push Not at hlt
        exact (Finset.mem_sdiff.mp hmem).2
          (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hmem).1).2⟩)
      by_contra hne
      exact (not_lt_of_ge hge)
        (ρ.mem_iff_lt_colLen.mp (ρ.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)))
    · push Not at hi1
      rw [List.getD_eq_default _ _ hi1]

/-- **The factorization theorem of King, Tollu and Toumazet.** If the Littlewood–Richardson
coefficient `c_T` is positive and an essential Horn inequality is an equality, then
`c_T = c_{T'} c_{T''}` for the induced splitting.

**Source.** R. C. King, C. Tollu, F. Toumazet, *Factorisation of Littlewood–Richardson
coefficients*, J. Combin. Theory Ser. A 116 (2009), 314–333, DOI 10.1016/j.jcta.2008.06.005,
Theorem 1.4 (p. 315).

**Statement as printed.** Their setting (p. 315) fixes `n`, partitions of length `≤ n` padded with
zeros, and
`N = {1, …, n}`. For `I = {i_1 < ⋯ < i_r} ⊆ N` they put `ps(λ)_I = λ_{i_1} + ⋯ + λ_{i_r}` (their
(1.2)), `λ_I = (λ_{i_1}, …, λ_{i_r})` and `part(I) = (i_r, …, i_1) − (r, …, 1)`. Definition 1.2:
`(I, J, K)` with `#I = #J = #K = r`, `0 < r < n`, is a Horn triple if
`c^{part(K)}_{part(I) part(J)} > 0`, and essential if this number is `1`. Theorem 1.4 assumes
partitions `λ, μ, ν` of lengths `≤ n` with `c^ν_{λμ} > 0` and `ps(ν)_K = ps(λ)_I + ps(μ)_J`
(their (1.4)) for an essential Horn triple with `0 < r < n`. It concludes
`c^ν_{λμ} = c^{ν_K}_{λ_I μ_J} c^{ν_K̄}_{λ_Ī μ_J̄}` (their (1.5)), the complements taken in `N`.
Mickler arXiv:2401.01582v3, Theorem 4.1, quotes it as "[KTT09, 1.4]" with the hypothesis
`|μ| + |ν| = |λ|` in place of `c > 0`.

**Translation.** Their `(λ, μ, ν)` is `(μ, ν, lam)` here, and their `c^ν_{λμ}` is
`lrCoeff μ ν lam`. Rows are numbered from `0` here: the row `i` here is their row `i + 1`. With
this shift `hornPart I`, with the parts `i_a − a`, equals their `part(I)`. `_hpos` is their
`c^ν_{λμ} > 0`, `IsSplitting` is their (1.4), and `IsEssentialHorn` is their essentiality
together with `#I = #J = #K`. `subRows ρ A` is their `ρ_A`.

**Differences.**
* The statement keeps the positivity hypothesis `_hpos` of King, Tollu and Toumazet, and the size
  equality `_hs`, which follows from positivity. The proof uses neither.
* Numbering: rows from `0` here, from `1` in the paper, as in the translation.
* The choice of `n`: the Lean statement has no `n`. Take `n ≥ 2 + max` of all row indices in `I`,
  `J`, `K` (numbered from `0`) and `n ≥` the lengths of `μ`, `ν`, `lam`. Then `I, J, K ⊆ N` after
  the shift, the three lengths are `≤ n`, and `r < n`. Essentiality depends only on `part(I)`,
  `part(J)`, `part(K)`, so it does not depend on `n`.
* The case `r = 0`, excluded by their `0 < r`: then `I = J = K = ∅`, `IsEssentialHorn ∅ ∅ ∅` holds
  since `c^∅_{∅∅} = 1`, the first factor is `c^∅_{∅∅} = 1`, `subRowsCompl ρ ∅ = ρ`, and the claim
  is `c_T = c_T`.
* Padding: their partitions have `n` parts, padded with zeros, and their complements are taken in
  `N`. `subRowsCompl ρ A` takes the complement of `A` in `{0, …, ρ.colLen 0 − 1}`. The two differ
  by rows of length `0` only, which change neither the partition nor the coefficient.

**Check.** Checked on 9 December 2026 by reading pp. 314–315 of the journal PDF
and the TeX source of Mickler arXiv:2401.01582v3 (lines 2455–2471).

**Proof.** This is `Hive.lrCoeff_eq_mul_of_essential_horn` in `StanleyConj/HiveKTT.lean`, applied
with a common rank `r + m` at least the three lengths and every index in `I`, `J`, `K`. An
essential triple has a unique puzzle, and by a theorem of Knutson, Tao and Woodward that puzzle
has no gentle loops. It gives a bijection from the integer hives of `T` to the pairs of integer
hives of `T'` and `T''`.

M. Roth, *Reduction rules for Littlewood–Richardson coefficients*,
[arXiv:1004.5133v1](https://arxiv.org/abs/1004.5133v1), §1, says that King, Tollu and Toumazet
prove the theorem with puzzles, and that Derksen and Weyman prove it independently with quivers.
We have not compared the proof here with theirs. -/
theorem king_tollu_toumazet2009_thm_1_4_lr_factorization_essential_horn (μ ν lam : YoungDiagram) (I J K : Finset ℕ) (_hs : lam.size = μ.size + ν.size)
    (_hpos : 0 < lrCoeff μ ν lam) (_hspl : IsSplitting μ ν lam I J K)
    (_hH : IsEssentialHorn I J K) :
    lrCoeff μ ν lam = lrCoeff (subRows μ I) (subRows ν J) (subRows lam K) *
      lrCoeff (subRowsCompl μ I) (subRowsCompl ν J) (subRowsCompl lam K) := by
  set r := I.card
  have hcI : I.card = r := rfl
  have hcJ : J.card = r := _hH.1.symm
  have hcK : K.card = r := (_hH.1.trans _hH.2.1).symm
  set N := max (max (max (μ.colLen 0) (ν.colLen 0)) (lam.colLen 0))
    (max (max (I.sup id + 1) (J.sup id + 1)) (max (K.sup id + 1) r))
  have hN_μ : μ.colLen 0 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hN_ν : ν.colLen 0 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hN_lam : lam.colLen 0 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN_r : r ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hI_N : I ⊆ Finset.range N := fun x hx => Finset.mem_range.mpr <|
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
  have hJ_N : J ⊆ Finset.range N := fun x hx => Finset.mem_range.mpr <|
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
  have hK_N : K ⊆ Finset.range N := fun x hx => Finset.mem_range.mpr <|
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  set m := N - r
  have hrm : r + m = N := Nat.add_sub_cancel' hN_r
  have hI : I ⊆ Finset.range (r + m) := hrm.symm ▸ hI_N
  have hJ : J ⊆ Finset.range (r + m) := hrm.symm ▸ hJ_N
  have hK : K ⊆ Finset.range (r + m) := hrm.symm ▸ hK_N
  have hcI₀ : (Finset.range (r + m) \ I).card = m := by
    rw [Finset.card_sdiff_of_subset hI, Finset.card_range, hcI, Nat.add_sub_cancel_left]
  have hcJ₀ : (Finset.range (r + m) \ J).card = m := by
    rw [Finset.card_sdiff_of_subset hJ, Finset.card_range, hcJ, Nat.add_sub_cancel_left]
  have hcK₀ : (Finset.range (r + m) \ K).card = m := by
    rw [Finset.card_sdiff_of_subset hK, Finset.card_range, hcK, Nat.add_sub_cancel_left]
  have htight : ∑ q ∈ I, (μ.rowLen q : ℤ) + ∑ p ∈ J, (ν.rowLen p : ℤ) =
      ∑ i ∈ K, (lam.rowLen i : ℤ) := by
    have hsp : (subRows lam K).size = (subRows μ I).size + (subRows ν J).size := _hspl
    rw [size_subRows_eq_sum, size_subRows_eq_sum, size_subRows_eq_sum] at hsp
    exact_mod_cast hsp.symm
  have hμ₀_eq : subRowsCompl μ I = subRows μ (Finset.range (r + m) \ I) :=
    subRowsCompl_eq_subRows_sdiff μ I (hrm.symm ▸ hN_μ)
  have hν₀_eq : subRowsCompl ν J = subRows ν (Finset.range (r + m) \ J) :=
    subRowsCompl_eq_subRows_sdiff ν J (hrm.symm ▸ hN_ν)
  have hlam₀_eq : subRowsCompl lam K = subRows lam (Finset.range (r + m) \ K) :=
    subRowsCompl_eq_subRows_sdiff lam K (hrm.symm ▸ hN_lam)
  exact Hive.lrCoeff_eq_mul_of_essential_horn hI hJ hK hcI hcJ hcK _hH.2.2
    (hrm.symm ▸ hN_μ) (hrm.symm ▸ hN_ν) (hrm.symm ▸ hN_lam)
    (hcI ▸ colLen_subRows_le_card μ I) (hcJ ▸ colLen_subRows_le_card ν J)
    (hcK ▸ colLen_subRows_le_card lam K)
    (by rw [hμ₀_eq]; exact (colLen_subRows_le_card _ _).trans_eq hcI₀)
    (by rw [hν₀_eq]; exact (colLen_subRows_le_card _ _).trans_eq hcJ₀)
    (by rw [hlam₀_eq]; exact (colLen_subRows_le_card _ _).trans_eq hcK₀)
    (fun a => rowLen_subRows_orderEmbOfFin_local μ hcI a)
    (fun a => rowLen_subRows_orderEmbOfFin_local ν hcJ a)
    (fun a => rowLen_subRows_orderEmbOfFin_local lam hcK a)
    hcI₀ hcJ₀ hcK₀
    (fun b => by rw [hμ₀_eq]; exact rowLen_subRows_orderEmbOfFin_local μ hcI₀ b)
    (fun b => by rw [hν₀_eq]; exact rowLen_subRows_orderEmbOfFin_local ν hcJ₀ b)
    (fun b => by rw [hlam₀_eq]; exact rowLen_subRows_orderEmbOfFin_local lam hcK₀ b)
    htight

/-- **Macdonald I (5.17), p. 73.** The product `s_μ e_r` is the sum of the `s_λ` over the
partitions `λ` with `λ/μ` a vertical `r`-strip. Here `e_r` is `s_{(1^r)}`, by I (3.9), p. 42,
and the statement is over `ℚ`. This is the alias of
`SchurFacts.macdonald1995_i_eq_5_17_schur_pieri_column`, proved in `SchurPieri.lean` from the
bialternant formula of `SchurFacts.lean`. -/
theorem macdonald1995_i_eq_5_17_schur_pieri_column_for_ktt (μ : YoungDiagram) (r : ℕ) :
    (SymFun.schur μ * SymFun.schur (YoungDiagram.rect 1 r) : SymFun ℚ) =
      ∑ lam ∈ SymFun.vStrips μ r, SymFun.schur lam :=
  SchurFacts.macdonald1995_i_eq_5_17_schur_pieri_column μ r

open Classical in
/-- **Macdonald I (4.8), p. 64.** The Schur functions are orthonormal for the Hall scalar product.
The statement is over `ℚ`. Over a field of characteristic `2` it is false with the definitions of
this library, since `hFun 2` divides by `2`. This is the alias of
`SchurFacts.macdonald1995_i_eq_4_8_schur_orthonormal`, proved in `SchurFacts.lean`. -/
theorem macdonald1995_i_eq_4_8_schur_orthonormal_for_ktt (lam μ : YoungDiagram) :
    SymFun.hallForm (SymFun.schur lam : SymFun ℚ) (SymFun.schur μ) = if lam = μ then 1 else 0 :=
  SchurFacts.macdonald1995_i_eq_4_8_schur_orthonormal lam μ

/-! ## One-row statements (proved in `GenKTTSchur.lean`) -/

/-- One-row coefficients: `c^{(k)}_{(i)(j)} = [k = i + j]`. -/
def LrCoeffRectOne : Prop :=
  ∀ i j k : ℕ, lrCoeff (YoungDiagram.rect i 1) (YoungDiagram.rect j 1) (YoungDiagram.rect k 1) =
    if k = i + j then 1 else 0

/-- Singletons: `({i}, {j}, {k})` is an essential Horn triple exactly when `k = i + j`. -/
def EssentialHornSingleton : Prop :=
  ∀ i j k : ℕ, IsEssentialHorn {i} {j} {k} ↔ k = i + j

/-! ## Proposition 1.3 (i), proved in `GenKTTSupport.lean` -/

/-- **Prop. 1.3 (i), last sentence.** Let `|λ| = |μ| + |ν|` and let `(I, J, K)` be a splitting
with factors `T'` and `T''`. If `I_{T'}` and `I_{T''}` lie in the union correspondences of `T'`
and `T''`, then `I_T ∈ 𝔏`. There is no Horn condition. -/
def SplittingOnUnion : Prop :=
  ∀ (μ ν lam : YoungDiagram) (I J K : Finset ℕ), lam.size = μ.size + ν.size →
    IsSplitting μ ν lam I J K → (fac1 μ ν lam I J K).OnU → (fac2 μ ν lam I J K).OnU →
      OnUnion μ ν lam

/-! ## Geometric KTT and first-row statements -/

/-- **Geometric KTT, Statement 1.2** (stable chart formulation). Let `|λ| = |μ| + |ν|` and let
`(I, J, K)` be an essential Horn splitting with factors `T'` and `T''`. Then `I_T ∈ 𝔏` if and only
if `I_{T'}` and `I_{T''}` lie in the union correspondences of `T'` and `T''`. In that case
`ConeProdIso T T' T''` and `TwistedStableIso T T' T''` hold.

The statement is proved as `kttStatement_holds` in `GenKTTTheorem.lean`, and the equivalence alone
as `onUnion_iff_of_isEssentialHorn` in `GenKTTSupport.lean`. The written proof is in
`notes/geometric_ktt/horn_separation.md`. The statement also follows from Geometric KTT in
simultaneous ambient coordinates, by `GeometricKTT.kttStatement`. -/
def KTTStatement : Prop :=
  ∀ (μ ν lam : YoungDiagram) (I J K : Finset ℕ), lam.size = μ.size + ν.size →
    IsSplitting μ ν lam I J K → IsEssentialHorn I J K →
    (OnUnion μ ν lam ↔ (fac1 μ ν lam I J K).OnU ∧ (fac2 μ ν lam I J K).OnU) ∧
    (OnUnion μ ν lam →
      ConeProdIso (μ, ν, lam) (fac1 μ ν lam I J K) (fac2 μ ν lam I J K) ∧
        TwistedStableIso (μ, ν, lam) (fac1 μ ν lam I J K) (fac2 μ ν lam I J K))

/-- The triple without its first rows. -/
def dropRow0 (μ ν lam : YoungDiagram) : Triple :=
  (Window.removeRow μ 0, Window.removeRow ν 0, Window.removeRow lam 0)

/-- **(6.1), first part** (open). Let `|λ| = |μ| + |ν|` and `λ_0 = μ_0 + ν_0`, and let `T''` be
the triple without first rows (`dropRow0`). Then `TC_T ≅ TC_{T''} × ℂ^{2λ_0}` by a linear
isomorphism. There is no hypothesis `I_T ∈ 𝔏`, so the statement includes
`I_T ∈ 𝔏 ↔ I_{T''} ∈ 𝔏`. -/
def FirstRowLin : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size → lam.rowLen 0 = μ.rowLen 0 + ν.rowLen 0 →
    ∃ e : (MvPolynomial (TVar μ ν lam) ℂ ⧸ tangentConeIdeal (unionIdeal μ ν lam)) ≃ₐ[ℂ]
        (MvPolynomial ((dropRow0 μ ν lam).V ⊕ Fin (2 * lam.rowLen 0)) ℂ ⧸
          stab (dropRow0 μ ν lam).tc (2 * lam.rowLen 0)),
      IsLinearIso e

/-- **(6.1), second part** (open). For every triple with `|λ| = |μ| + |ν|`, `λ_0 = μ_0 + ν_0` and
`OnUnion μ ν lam` (`I_T ∈ 𝔏`) there are `a`, `b : ℕ`, weights `La`, `L0`, `Lb` on `a`, `2 λ_0` and
`b` extra variables, and a linear isomorphism `e` (`IsLinearIso`) from the coordinate ring of
`TC_T × ℂ^a` to that of `(TC_{T''} × ℂ^{2 λ_0}) × ℂ^b`. Here `TC_T` is
`tangentConeIdeal (unionIdeal μ ν lam)`, and `T''` is the triple without its first rows
(`dropRow0`), with tangent cone `(dropRow0 μ ν lam).tc`. The map `e` is equivariant for the
weights `wT μ ν lam` extended by `La` and `(dropRow0 μ ν lam).w` extended by `L0` and `Lb`. -/
def FirstRowTC : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size → lam.rowLen 0 = μ.rowLen 0 + ν.rowLen 0 →
    OnUnion μ ν lam →
    ∃ (a b : ℕ) (La : Fin a → TBasis →₀ ℤ) (L0 : Fin (2 * lam.rowLen 0) → TBasis →₀ ℤ)
      (Lb : Fin b → TBasis →₀ ℤ)
      (e : (MvPolynomial (TVar μ ν lam ⊕ Fin a) ℂ ⧸ stab (tangentConeIdeal (unionIdeal μ ν lam)) a)
        ≃ₐ[ℂ] (MvPolynomial (((dropRow0 μ ν lam).V ⊕ Fin (2 * lam.rowLen 0)) ⊕ Fin b) ℂ ⧸
          stab (stab (dropRow0 μ ν lam).tc (2 * lam.rowLen 0)) b)),
      IsLinearIso e ∧
        IsEquivariant (Sum.elim (wT μ ν lam) La)
          (Sum.elim (Sum.elim (dropRow0 μ ν lam).w L0) Lb) e

/-- **The class identity of Computation 6.2** (a conjecture; exact evidence for `|λ| ≤ 7`), in the
library's normalization: when `|λ| = |μ| + |ν|`, `λ_0 = μ_0 + ν_0` and `μ`, `ν` are not empty,
`jackPair` of
`(μ, ν; λ)` is `jackPair` of the triple without first rows times the lower hooks of the first rows
of `μ` and `ν` and the upper hooks of the first row of `λ`. -/
def FirstRowClassId : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size → μ ≠ ⊥ → ν ≠ ⊥ →
      lam.rowLen 0 = μ.rowLen 0 + ν.rowLen 0 →
      jackPair jackAlpha P μ ν lam =
        jackPair jackAlpha P (Window.removeRow μ 0) (Window.removeRow ν 0)
            (Window.removeRow lam 0) *
          (∏ c ∈ μ.cells.filter (fun c => c.1 = 0), jackLower jackAlpha μ c) *
          (∏ c ∈ ν.cells.filter (fun c => c.1 = 0), jackLower jackAlpha ν c) *
          (∏ c ∈ lam.cells.filter (fun c => c.1 = 0), jackUpper jackAlpha lam c)

end

end KTT

end UnionCorr
