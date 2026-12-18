import StanleyConj.Hook21MacPieri
import StanleyConj.Hook21TwoCol
import StanleyConj.Hook21MacDefs
import StanleyConj.ZetaLinkTable

/-!
# The shapes `ρ_j` of the double Pieri rule at a vertical strip

Proves that if `λ/μ` is a vertical strip with components `V_0, …, V_C`, `n = C + 1`, the shapes `ρ`
with `ρ/μ` a vertical strip and `λ/ρ` one box are the `n` shapes `ρ_j`, obtained from `λ` by
removing the box of `V_j` with the largest row index. The sum over `ρ` in the double Pieri rule
(`Hook21MacPieri.lean`) is then a sum over `j`. The Schur coefficient uses the same indexing in `Hook21Schur`.
Conventions of `ZetaDefs.lean`: component `a` lies in column `c_a = compCol a`, in the rows
`f_a = μ'_{c_a} ≤ r < λ'_{c_a}` (rows and columns from `0`).

**Sources.** `wall_factorization_2.tex` (version of 7 December 2026), Proposition 2.5
(`prop:doublepieri`, double Pieri rule), last statement. It is ours and unpublished.

* `Hook21Mac.stripRow_iff`: the strip rows are the rows of the components.
* `Hook21Mac.prod_stripCols`, `Hook21Mac.prod_stripRows`: products over the strip columns and over
  the strip rows, by components.
* `Hook21Mac.rho`: `ρ_j = λ - (λ'_{c_j} - 1, c_j)`, with its row and column lengths.
* `Hook21Mac.sum_rho`: the sum over the `ρ` of `prop:doublepieri` is the sum over `j : Fin n`.
* `Hook21Mac.psiBox_eq_cols`: `ψ'_{τ/σ}` as a product over the columns of a set that contains the
  columns of `τ/σ`.
-/

open YoungDiagram SymFun

noncomputable section

namespace UnionCorr

namespace Hook21Mac

open Zeta

open Hook21.TwoColAux (eraseCell mem_eraseCell rowLen_eraseCell colLen_eraseCell
  eraseCell_le colLen_le rowLen_eq_of_iff colLen_eq_of_iff)

variable {μ lam : YoungDiagram} {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)

/-! ## Components, strip rows and strip columns -/

theorem ff_lt_ee (a : Fin n) :
    μ.colLen (compCol μ lam hn a) < lam.colLen (compCol μ lam hn a) :=
  Link.colLen_lt μ lam hn a

theorem ee_le_ff (hs : KTT.IsVerticalStrip μ lam) {a b : Fin n} (h : a < b) :
    lam.colLen (compCol μ lam hn b) ≤ μ.colLen (compCol μ lam hn a) :=
  Link.colLen_le_of_lt hn hs h

theorem rowLen_of_comp (hs : KTT.IsVerticalStrip μ lam) {a : Fin n} {r : ℕ}
    (h1 : μ.colLen (compCol μ lam hn a) ≤ r) (h2 : r < lam.colLen (compCol μ lam hn a)) :
    μ.rowLen r = compCol μ lam hn a ∧ lam.rowLen r = compCol μ lam hn a + 1 :=
  Table.rowLen_of_skew hs h1 h2

/-- The strip rows are the rows of the components. -/
theorem stripRow_iff (r : ℕ) :
    stripRow μ lam r ↔
      ∃ a : Fin n, μ.colLen (compCol μ lam hn a) ≤ r ∧ r < lam.colLen (compCol μ lam hn a) := by
  constructor
  · intro h
    unfold stripRow at h
    have h1 : (r, μ.rowLen r) ∈ lam := mem_iff_lt_rowLen.2 h
    have h2 : (r, μ.rowLen r) ∉ μ := fun hm => lt_irrefl _ (mem_iff_lt_rowLen.1 hm)
    have hc1 : r < lam.colLen (μ.rowLen r) := mem_iff_lt_colLen.1 h1
    have hc2 : μ.colLen (μ.rowLen r) ≤ r := by
      by_contra hh
      exact h2 (mem_iff_lt_colLen.2 (by omega))
    obtain ⟨a, ha⟩ := exists_compCol μ lam hn
      ((mem_stripCols_iff μ lam _).2 (lt_of_le_of_lt hc2 hc1))
    exact ⟨a, by rw [ha]; exact hc2, by rw [ha]; exact hc1⟩
  · rintro ⟨a, h1, h2⟩
    exact Link.stripRow_of_mem h1 h2

theorem rowLen_eq_of_not_stripRow (hs : KTT.IsVerticalStrip μ lam) {r : ℕ}
    (hr : ¬ stripRow μ lam r) : μ.rowLen r = lam.rowLen r := by
  unfold stripRow at hr
  have := EnumerativeCombinatorics.rowLen_le_rowLen_of_le hs.1 r
  omega

theorem image_compCol : Finset.univ.image (compCol μ lam hn) = KTT.stripCols μ lam := by
  ext c
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, -, rfl⟩
    exact compCol_mem μ lam hn a
  · intro hc
    obtain ⟨a, ha⟩ := exists_compCol μ lam hn hc
    exact ⟨a, Finset.mem_univ _, ha⟩

/-- A product over the strip columns is a product over the components. -/
theorem prod_stripCols {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ c ∈ KTT.stripCols μ lam, f c = ∏ a : Fin n, f (compCol μ lam hn a) := by
  rw [← image_compCol hn, Finset.prod_image fun a _ b _ h => Link.compCol_inj μ lam hn h]

open Classical in
/-- A product over the strip rows is a product over the components. -/
theorem prod_stripRows {M : Type*} [CommMonoid M] (hs : KTT.IsVerticalStrip μ lam) (g : ℕ → M) :
    ∏ r ∈ (Finset.range (lam.colLen 0)).filter (stripRow μ lam), g r =
      ∏ a : Fin n, ∏ r ∈ Finset.Ico (μ.colLen (compCol μ lam hn a))
        (lam.colLen (compCol μ lam hn a)), g r := by
  classical
  have hset : (Finset.range (lam.colLen 0)).filter (stripRow μ lam) =
      Finset.univ.biUnion fun a : Fin n =>
        Finset.Ico (μ.colLen (compCol μ lam hn a)) (lam.colLen (compCol μ lam hn a)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨-, h⟩
      exact (stripRow_iff hn r).1 h
    · rintro ⟨a, h1, h2⟩
      exact ⟨lt_of_lt_of_le h2 (lam.colLen_anti 0 _ (Nat.zero_le _)),
        (stripRow_iff hn r).2 ⟨a, h1, h2⟩⟩
  rw [hset, Finset.prod_biUnion]
  intro a _ b _ hab
  rw [Function.onFun, Finset.disjoint_left]
  intro r hra hrb
  rw [Finset.mem_Ico] at hra hrb
  have e1 := (rowLen_of_comp hn hs hra.1 hra.2).1
  have e2 := (rowLen_of_comp hn hs hrb.1 hrb.2).1
  exact hab (Link.compCol_inj μ lam hn (e1.symm.trans e2))

/-! ## The shapes `ρ_j` -/

theorem corner_mem (j : Fin n) :
    (lam.colLen (compCol μ lam hn j) - 1, compCol μ lam hn j) ∈ lam :=
  mem_iff_lt_colLen.2 (by have := ff_lt_ee hn j; omega)

theorem corner_down (j : Fin n) :
    (lam.colLen (compCol μ lam hn j) - 1 + 1, compCol μ lam hn j) ∉ lam := by
  intro h
  have := mem_iff_lt_colLen.1 h
  have := ff_lt_ee hn j
  omega

theorem corner_right (hs : KTT.IsVerticalStrip μ lam) (j : Fin n) :
    (lam.colLen (compCol μ lam hn j) - 1, compCol μ lam hn j + 1) ∉ lam := by
  intro h
  have h1 := mem_iff_lt_rowLen.1 h
  have := ff_lt_ee hn j
  rw [(rowLen_of_comp hn hs (a := j) (by omega) (by omega)).2] at h1
  omega

/-- **`ρ_j`** (`prop:doublepieri`): `λ` without the box `(λ'_{c_j} - 1, c_j)` of `V_j` with the
largest row index. -/
def rho (hs : KTT.IsVerticalStrip μ lam) (j : Fin n) : YoungDiagram :=
  eraseCell lam (lam.colLen (compCol μ lam hn j) - 1, compCol μ lam hn j) (corner_down hn j)
    (corner_right hn hs j)

variable (hs : KTT.IsVerticalStrip μ lam)

theorem rho_rowLen (j : Fin n) (i : ℕ) :
    (rho hn hs j).rowLen i =
      if i = lam.colLen (compCol μ lam hn j) - 1 then compCol μ lam hn j else lam.rowLen i :=
  rowLen_eraseCell (corner_mem hn j) i

theorem rho_colLen (j : Fin n) (c : ℕ) :
    (rho hn hs j).colLen c =
      if c = compCol μ lam hn j then lam.colLen (compCol μ lam hn j) - 1 else lam.colLen c :=
  colLen_eraseCell (corner_mem hn j) c

theorem rho_le (j : Fin n) : rho hn hs j ≤ lam := eraseCell_le

/-- For a vertical strip `λ/μ` with `n` strip columns, `μ ⊆ ρ_j` for every `j`. -/
theorem le_rho (j : Fin n) : μ ≤ rho hn hs j := by
  intro x hx
  refine mem_eraseCell.2 ⟨hs.1 hx, ?_⟩
  rintro rfl
  have := mem_iff_lt_colLen.1 hx
  have := ff_lt_ee hn j
  omega

/-- For a vertical strip `λ/μ` with `n` strip columns, `|ρ_j| = |λ| - 1` for every `j`. -/
theorem size_rho (j : Fin n) : (rho hn hs j).size = lam.size - 1 :=
  Finset.card_erase_of_mem (corner_mem hn j)

theorem rho_mem {k : ℕ} (hsz : lam.size = μ.size + (k + 2)) (j : Fin n) :
    rho hn hs j ∈ vStrips μ (k + 1) ∧ lam ∈ vStrips (rho hn hs j) 1 := by
  have hsr := size_rho hn hs j
  simp only [vStrips, Finset.mem_filter, PairForm.mem_partitionsOf]
  refine ⟨⟨by omega, le_rho hn hs j, fun i =>
      (EnumerativeCombinatorics.rowLen_le_rowLen_of_le (rho_le hn hs j) i).trans (hs.2 i)⟩,
    ⟨by omega, rho_le hn hs j, fun i => ?_⟩⟩
  rw [rho_rowLen]
  split_ifs with hi
  · have := ff_lt_ee hn j
    rw [(rowLen_of_comp hn hs (a := j) (by omega) (by omega)).2]
  · omega

theorem rho_injective : Function.Injective (rho hn hs) := by
  intro i j h
  have hm : (lam.colLen (compCol μ lam hn i) - 1, compCol μ lam hn i) ∉ rho hn hs i :=
    fun hh => (mem_eraseCell.1 hh).2 rfl
  rw [h] at hm
  by_contra hij
  apply hm
  refine mem_eraseCell.2 ⟨corner_mem hn i, ?_⟩
  rw [Ne, Prod.mk.injEq]
  exact fun h' => hij (Link.compCol_inj μ lam hn h'.2)

/-- For a vertical strip `λ/μ` with `n` strip columns, every partition `ρ` with `μ ⊆ ρ ⊆ λ` and
`|λ| = |ρ| + 1` is one of the shapes `ρ_j`. -/
theorem rho_cases {ρ : YoungDiagram} (h1 : μ ≤ ρ) (h2 : ρ ≤ lam) (hsz : lam.size = ρ.size + 1) :
    ∃ j, ρ = rho hn hs j := by
  have hsub : ρ.cells ⊆ lam.cells := h2
  have hcard : (lam.cells \ ρ.cells).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    unfold YoungDiagram.size at hsz
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hcard
  have hcm := Finset.mem_sdiff.1 (hc ▸ Finset.mem_singleton_self c)
  have hcells : ∀ x, x ∈ ρ ↔ x ∈ lam ∧ x ≠ c := by
    intro x
    constructor
    · intro hx
      exact ⟨h2 hx, fun h => hcm.2 (by rw [← h]; exact hx)⟩
    · rintro ⟨hx, hne⟩
      by_contra hxρ
      have : x ∈ lam.cells \ ρ.cells := Finset.mem_sdiff.2 ⟨hx, hxρ⟩
      rw [hc] at this
      exact hne (Finset.mem_singleton.1 this)
  obtain ⟨i, c'⟩ := c
  have hcμ : (i, c') ∉ μ := fun h => hcm.2 (h1 h)
  have hdown : (i + 1, c') ∉ lam := by
    intro h
    have : (i + 1, c') ∈ ρ := (hcells _).2 ⟨h, by simp⟩
    exact hcm.2 (ρ.up_left_mem (Nat.le_succ i) le_rfl this)
  have hi1 := mem_iff_lt_colLen.1 hcm.1
  have hi2 : ¬ i + 1 < lam.colLen c' := fun hh => hdown (mem_iff_lt_colLen.2 hh)
  have hi3 : μ.colLen c' ≤ i := by
    by_contra hh
    exact hcμ (mem_iff_lt_colLen.2 (by omega))
  obtain ⟨j, hj⟩ := exists_compCol μ lam hn ((mem_stripCols_iff μ lam c').2 (by omega))
  subst hj
  refine ⟨j, ?_⟩
  apply YoungDiagram.ext
  ext x
  rw [mem_cells, mem_cells, hcells, rho, mem_eraseCell,
    show i = lam.colLen (compCol μ lam hn j) - 1 by omega]

open Classical in
/-- **The sum over the `ρ` of `prop:doublepieri`** at a vertical `(k + 2)`-strip is the sum over the
`n` shapes `ρ_j`. The summands may lie in any additive commutative monoid, so the same
reindexing applies to the Schur and Macdonald rules. -/
theorem sum_rho {M : Type*} [AddCommMonoid M] {k : ℕ} (hsz : lam.size = μ.size + (k + 2))
    (f : YoungDiagram → M) :
    ∑ ρ ∈ vStrips μ (k + 1), (if lam ∈ vStrips ρ 1 then f ρ else 0) =
      ∑ j : Fin n, f (rho hn hs j) := by
  rw [← Finset.sum_filter]
  have hset : (vStrips μ (k + 1)).filter (fun ρ => lam ∈ vStrips ρ 1) =
      Finset.univ.image (rho hn hs) := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      simp only [vStrips, Finset.mem_filter, PairForm.mem_partitionsOf] at h1 h2
      obtain ⟨j, hj⟩ := rho_cases hn hs h1.2.1 h2.2.1 h2.1
      exact ⟨j, hj.symm⟩
    · rintro ⟨j, rfl⟩
      exact rho_mem hn hs hsz j
  rw [hset, Finset.sum_image fun a _ b _ h => rho_injective hn hs h]

/-! ## `ψ'` by columns -/

/-- `ψ'_{τ/σ}` as a product over the columns of a set `S` that contains the columns of `τ/σ`,
each column cut at a height `N` at least its length in `τ`. -/
theorem psiBox_eq_cols {σ τ : YoungDiagram} (S : Finset ℕ)
    (hS : ∀ c ∈ τ.cells, c ∉ σ.cells → c.2 ∈ S) (N : ℕ) (hN : ∀ c ∈ S, τ.colLen c ≤ N) :
    psiBox σ τ = ∏ c ∈ S, ∏ i ∈ Finset.range N, BoxAux.cf σ τ (i, c) := by
  classical
  have hsub : colNotRow σ τ ⊆ Finset.range N ×ˢ S := by
    rintro ⟨i, c⟩ hs'
    have hs'' := (SymFun.Jack613Aux.mem_colNotRow i c).1 hs'
    obtain ⟨x, hx, hxσ, hxc⟩ := (SymFun.Jack613Aux.colMeets_iff c).2 hs''.2.1
    have hcS : c ∈ S := hxc ▸ hS x hx hxσ
    have hi : i < τ.colLen c := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 hs''.1)
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨lt_of_lt_of_le hi (hN c hcS), hcS⟩
  unfold psiBox
  calc ∏ s ∈ colNotRow σ τ, macBox τ s / macBox σ s
      = ∏ s ∈ (Finset.range N ×ˢ S) ∩ colNotRow σ τ, macBox τ s / macBox σ s := by
        rw [Finset.inter_eq_right.2 hsub]
    _ = ∏ s ∈ Finset.range N ×ˢ S, BoxAux.cf σ τ s := (Finset.prod_ite_mem _ _ _).symm
    _ = _ := by rw [Finset.prod_product, Finset.prod_comm]

end Hook21Mac

end UnionCorr

end
