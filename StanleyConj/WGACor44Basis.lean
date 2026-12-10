import StanleyConj.WGACor44Lin
import StanleyConj.WGAStage2

/-!
# Corollary 4.5: a basis of `T ⊕ Nm_PQ` adapted to `Λ`

`stanley/hidden_structure_2/window_germ_algebraic.tex` (version of 8 December 2026, numbering of
the build of 8 December 2026, ours and unpublished, called the note), proof of Corollary 4.5
(`cor:low`, lines 676–679): "the forms `Λ(·)_{k,c}` are linearly independent by Proposition 3.2;
choose the basis so that they are `s_1, …, s_r`". Here the dual statement is proved: a basis `b`
of `T ⊕ Nm_PQ` indexed by `Fin r ⊕ Fin N`, where `r` is the number of the pairs `(k, c)` with
`c ∈ B^∂` and `N = dim K`, such that `Λ(b_{inl i})` is the matrix unit at the `i`-th pair and the
`b_{inr k}`, `k < N`, form a basis of `K` (`kerLam`). The vectors are homogeneous for `𝕋`, and the
degrees `L k` of the basis of `K` have the character of the coordinates on `K`. The coordinate
functions `θ` of the basis are extended to linear forms on `Nm ⊕ Nm_PQ`.

Notation (`WGADefs.lean`): `Nm ⊕ Nm_PQ` is the tangent space of `𝔸_μ × 𝔸_PQ` at `(0, P_T, Q_T)`
(coordinates `TPQVar μ lam`), `T ⊕ Nm_PQ` is `tanPQ μ lam`, `Λ` is the linear map `Lam μ lam`
from `Nm ⊕ Nm_PQ` to the matrices from `ℂ^{B_μ}` to `ℂ^S`, `K` is its kernel on `T ⊕ Nm_PQ`, and
`𝔈 = eSpace μ lam` is the space of the matrices `ρ` with `ρ e_c = 0` for `c ∈ B°`.

* `BdIdx`, `bdNum`, `bdEnum`: the pairs `(k, c)` with `k ∈ S`, `c ∈ B^∂`, their number `r`, and a
  numbering of them.
* `exists_wtBasis`: a basis of a homogeneous subspace consisting of homogeneous vectors, with the
  character of the coordinates.
* `exists_basis`: the basis `b` of `T ⊕ Nm_PQ`, with the coordinate forms `θ` and the degrees `L`.

The helper declarations are in the namespace `UnionCorr.WGA.Cor44`.
-/

open MvPolynomial

namespace UnionCorr

namespace WGA

namespace Cor44

open Window

noncomputable section

/-! ## A homogeneous basis of a homogeneous subspace -/

/-- **A homogeneous basis.** A subspace `V` of `ι → ℂ` that is homogeneous for the degrees `wt`
of the coordinates has a basis `b_1, …, b_N`, `N = dim V`, in which `b_k` lies in the part of
degree `L k`. The character `Σ_k e^{L k}` is the character of the coordinates on `V`. The basis
property is stated as: the `b_k` lie in `V`, they are linearly independent, and they span `V`. -/
theorem exists_wtBasis {ι : Type} [Fintype ι] [DecidableEq ι] (wt : ι → TBasis →₀ ℤ)
    (V : Submodule ℂ (ι → ℂ)) (hV : IsWtHom wt V) (N : ℕ) (hN : Module.finrank ℂ V = N) :
    ∃ (b : Fin N → (ι → ℂ)) (L : Fin N → TBasis →₀ ℤ),
      (∀ k, b k ∈ V) ∧ (∀ k, b k ∈ wtPiece wt (L k)) ∧ (∀ k, L k ∈ Finset.univ.image wt) ∧
      (∀ c : Fin N → ℂ, ∑ k, c k • b k = 0 → c = 0) ∧
      (∀ u ∈ V, ∃ c : Fin N → ℂ, u = ∑ k, c k • b k) ∧
      ∑ k, ex (L k) = coordChar wt V := by
  classical
  set s := Finset.univ.image wt with hs
  obtain ⟨P, hP⟩ : ∃ P : s → Submodule ℂ (ι → ℂ),
      P = fun w : s => V ⊓ wtPiece wt (w : TBasis →₀ ℤ) := ⟨_, rfl⟩
  have hsig : ∀ {M : Type} [AddCommMonoid M] (g : (Σ w : s, Fin (Module.finrank ℂ (P w))) → M),
      ∑ x, g x = ∑ w, ∑ j, g ⟨w, j⟩ := fun g => by
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  let B : ∀ w : s, Module.Basis (Fin (Module.finrank ℂ (P w))) ℂ (P w) :=
    fun w => Module.finBasis ℂ (P w)
  have hcard : Fintype.card (Σ w : s, Fin (Module.finrank ℂ (P w))) = N := by
    rw [Fintype.card_sigma, ← hN, finrank_eq_sum_pieces hV, hP]
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort s (fun w => Module.finrank ℂ ↥(V ⊓ wtPiece wt w))
  have hPm : ∀ w x, x ∈ P w → x ∈ V ∧ x ∈ wtPiece wt (w : TBasis →₀ ℤ) := by
    intro w x hx
    rw [hP] at hx
    exact hx
  let e : Fin N ≃ Σ w : s, Fin (Module.finrank ℂ (P w)) := (Fintype.equivFinOfCardEq hcard).symm
  let b : Fin N → (ι → ℂ) := fun k => ((B (e k).1 (e k).2 : P (e k).1) : ι → ℂ)
  have hbV : ∀ k, b k ∈ V := fun k => (hPm _ _ (B (e k).1 (e k).2).2).1
  -- spanning
  have hspan : ∀ u ∈ V, ∃ c : Fin N → ℂ, u = ∑ k, c k • b k := by
    intro u hu
    have hmem : ∀ w : s, wtProj wt w u ∈ P w := fun w => by
      rw [hP]
      exact ⟨hV w u hu, wtProj_mem wt w u⟩
    let F : (Σ w : s, Fin (Module.finrank ℂ (P w))) → (ι → ℂ) := fun x =>
      (B x.1).repr ⟨wtProj wt x.1 u, hmem x.1⟩ x.2 • ((B x.1 x.2 : P x.1) : ι → ℂ)
    refine ⟨fun k => (B (e k).1).repr ⟨wtProj wt (e k).1 u, hmem (e k).1⟩ (e k).2, ?_⟩
    have h1 : u = ∑ w : s, wtProj wt w u := by
      rw [Finset.sum_coe_sort s (fun w => wtProj wt w u)]
      exact (sum_wtProj wt s (le_of_eq hs.symm) u).symm
    have h2 : ∀ w : s, wtProj wt w u = ∑ j, F ⟨w, j⟩ := by
      intro w
      have := congrArg (fun x : P w => (x : ι → ℂ)) ((B w).sum_repr ⟨wtProj wt w u, hmem w⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    calc u = ∑ w : s, wtProj wt w u := h1
      _ = ∑ w : s, ∑ j, F ⟨w, j⟩ := Finset.sum_congr rfl fun w _ => h2 w
      _ = ∑ x, F x := (hsig F).symm
      _ = ∑ k, F (e k) := (e.sum_comp F).symm
  refine ⟨b, fun k => ((e k).1 : TBasis →₀ ℤ), hbV, fun k => (hPm _ _ (B (e k).1 (e k).2).2).2,
    fun k => (e k).1.2, ?_, hspan, ?_⟩
  · -- linear independence, from spanning and the dimension
    intro c hc
    let bV : Fin N → V := fun k => ⟨b k, hbV k⟩
    have hli : LinearIndependent ℂ bV := by
      apply linearIndependent_of_top_le_span_of_card_eq_finrank
      · intro x _
        obtain ⟨c', hc'⟩ := hspan x x.2
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨c', ?_⟩
        apply Subtype.ext
        simp only [bV, Submodule.coe_sum, Submodule.coe_smul]
        exact hc'.symm
      · rw [Fintype.card_fin, hN]
    have h0 : ∑ k, c k • bV k = 0 := by
      apply Subtype.ext
      simp only [bV, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
      exact hc
    funext k
    exact Fintype.linearIndependent_iff.1 hli c h0 k
  · -- the character
    show ∑ k, ex ((e k).1 : TBasis →₀ ℤ) = _
    rw [show (∑ k, ex ((e k).1 : TBasis →₀ ℤ)) =
        ∑ x : (Σ w : s, Fin (Module.finrank ℂ (P w))), ex (x.1 : TBasis →₀ ℤ) from
      e.sum_comp (fun x : Σ w : s, Fin (Module.finrank ℂ (P w)) => ex (x.1 : TBasis →₀ ℤ)),
      hsig, coordChar, ← hs,
      ← Finset.sum_coe_sort s (fun w => (Module.finrank ℂ ↥(V ⊓ wtPiece wt w) : ℤ) • ex w)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [natCast_zsmul, hP]

/-! ## The pairs `(k, c)` with `c ∈ B^∂` -/

variable (μ lam : YoungDiagram)

/-- The pairs `(k, c)` with `k ∈ S` and `c ∈ B^∂` (`xyc ∉ B_μ`): the places of the entries of `ℰ`
that are not `0` as polynomials (Lemma 2.1). -/
def BdIdx : Type := {v : Skew μ lam × Cell μ // step .x (step .y v.2.1) ∉ μ.cells}

instance : Fintype (BdIdx μ lam) := by unfold BdIdx; infer_instance

instance : DecidableEq (BdIdx μ lam) := by unfold BdIdx; infer_instance

/-- The number `r` of the pairs `(k, c)`, `c ∈ B^∂`. -/
abbrev bdNum : ℕ := Fintype.card (BdIdx μ lam)

/-- A numbering of the pairs `(k, c)`, `c ∈ B^∂`. -/
def bdEnum : Fin (bdNum μ lam) ≃ BdIdx μ lam := (Fintype.equivFin (BdIdx μ lam)).symm

/-- The matrix unit at the `i`-th pair `(k, c)`, `c ∈ B^∂`. -/
def unitE (i : Fin (bdNum μ lam)) : Skew μ lam × Cell μ → ℂ := Pi.single (bdEnum μ lam i).1 1

theorem unitE_mem_eSpace (i : Fin (bdNum μ lam)) : unitE μ lam i ∈ eSpace μ lam := by
  intro k c hc
  rw [unitE, Pi.single_apply, if_neg]
  intro h
  exact (bdEnum μ lam i).2 (by rw [← h]; exact hc)

/-- The matrix unit at the `i`-th pair has the entry `1` at the `j`-th pair when `j = i`, and `0`
otherwise. -/
theorem unitE_apply (i j : Fin (bdNum μ lam)) :
    unitE μ lam i (bdEnum μ lam j).1 = if j = i then 1 else 0 := by
  rw [unitE, Pi.single_apply]
  by_cases h : j = i
  · rw [if_pos (by rw [h]), if_pos h]
  · rw [if_neg, if_neg h]
    intro h'
    exact h ((bdEnum μ lam).injective (Subtype.ext h'))

/-- An element of `𝔈` is the combination of the matrix units at the pairs `(k, c)`, `c ∈ B^∂`,
with its entries as coefficients. -/
theorem eq_sum_unitE {ρ : Skew μ lam × Cell μ → ℂ} (hρ : ρ ∈ eSpace μ lam) :
    ρ = ∑ i, ρ (bdEnum μ lam i).1 • unitE μ lam i := by
  funext v
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, unitE, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hv : step .x (step .y v.2.1) ∈ μ.cells
  · rw [hρ v.1 v.2 hv]
    symm
    refine Finset.sum_eq_zero fun i _ => if_neg ?_
    intro h
    exact (bdEnum μ lam i).2 (by rw [← h]; exact hv)
  · rw [Finset.sum_eq_single ((bdEnum μ lam).symm ⟨v, hv⟩)]
    · have e : Subtype.val (bdEnum μ lam ((bdEnum μ lam).symm ⟨v, hv⟩)) = v :=
        congrArg Subtype.val ((bdEnum μ lam).apply_symm_apply ⟨v, hv⟩)
      exact ((if_pos e.symm).trans (congrArg ρ e)).symm
    · intro i _ hi
      refine if_neg ?_
      intro h
      apply hi
      exact (Equiv.eq_symm_apply _).2 (Subtype.ext h.symm)
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- `T ⊕ Nm_PQ` is homogeneous for `𝕋`. -/
theorem isWtHom_tanPQ : IsWtHom (tpqWt μ lam) (tanPQ μ lam) :=
  (tangentChart μ).2.2.1.comap (isWtMap_funLeft_inl (chartWt μ) (pqWt μ lam))

theorem dirWt_deg (d : Dir) : dirWt d TBasis.deg = 0 := by
  cases d <;> simp [dirWt]

/-- The degree `cellWt c` of a cell has total-degree coefficient `0`. -/
theorem cellWt_deg (c : ℕ × ℕ) : cellWt c TBasis.deg = 0 := by
  simp [cellWt]

/-- The degrees of the coordinates of `Nm ⊕ Nm_PQ` have no total-degree part. -/
theorem tpqWt_deg (v : TPQVar μ lam) : tpqWt μ lam v TBasis.deg = 0 := by
  rcases v with v | v
  · exact chartWt_deg μ v
  · show (dirWt v.1.1 + cellWt v.1.2.2.1 - cellWt v.1.2.1.1) TBasis.deg = 0
    rw [Finsupp.sub_apply, Finsupp.add_apply, dirWt_deg, cellWt_deg, cellWt_deg, add_zero,
      sub_zero]

/-! ## The basis of `T ⊕ Nm_PQ` -/

/- Proof (source). `window_germ_algebraic.tex`, proof of Corollary 4.5, lines 676–678: "the
forms $\Lambda(\cdot)_{k,c}$ are linearly independent by Proposition~\ref{prop:onto}; choose the
basis so that they are $s_1,\dots,s_r$". The Lean proof constructs the dual basis. By
Proposition 3.2, $\Lambda(T \oplus \mathrm{Nm}_{PQ}) = \mathfrak E$, which contains the matrix unit
$E_i$ at the $i$-th pair $(k, c)$, $c \in B^\partial$; choose $u_i \in T \oplus \mathrm{Nm}_{PQ}$
with $\Lambda(u_i) = E_i$ and let $b_i$ be its component of the degree of $E_i$, which lies in
$T \oplus \mathrm{Nm}_{PQ}$ (homogeneous) and has $\Lambda(b_i) = E_i$ ($\Lambda$ is homogeneous).
The kernel $K$ is homogeneous, so it is the direct sum of its parts of each degree; bases of these
parts give the homogeneous basis $b_{N,1}, \dots, b_{N,N}$ of $K$ (`exists_wtBasis`), with the
character of the coordinates on $K$. For $u \in T \oplus \mathrm{Nm}_{PQ}$, the vector
$u - \sum_i \Lambda(u)_{k_i, c_i} b_i$ lies in $K$, because $\Lambda(u) \in \mathfrak E$ is the
combination of the $E_i$ with its entries as coefficients (`eq_sum_unitE`); so the $b$'s span.
They are independent: applying $\Lambda$ to a relation kills the coefficients of the $b_i$, and
then those of the $b_{N,k}$ vanish. The coordinate forms of this basis are extended from
$T \oplus \mathrm{Nm}_{PQ}$ to $\mathrm{Nm} \oplus \mathrm{Nm}_{PQ}$. -/
/-- **A basis of `T ⊕ Nm_PQ` adapted to `Λ`** (proof of Corollary 4.5, with Proposition 3.2), for
`μ ⊆ λ` and `(0, 0) ∈ μ`. There are vectors `b_f ∈ T ⊕ Nm_PQ`, `f ∈ Fin r ⊕ Fin N` with
`N = dim K`, linear forms `θ_f` on `Nm ⊕ Nm_PQ` and degrees `L k` such that:
* `Λ(b_{inl i})` is the matrix unit at the `i`-th pair `(k, c)`, `c ∈ B^∂`, and `Λ(b_{inr k}) = 0`;
* `θ_f(b_g) = δ_{f g}`, and every `u ∈ T ⊕ Nm_PQ` is `Σ_f θ_f(u) b_f`;
* `b_{inl i}` is homogeneous of the degree `ε₁ + ε₂ + d(c) - d(k)` of the `i`-th pair, and
  `b_{inr k}` is homogeneous of degree `L k`;
* the `L k` have no total-degree part, and `Σ_k e^{L k}` is the character of the coordinates on
  `K`. -/
theorem exists_basis (hμ : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) (N : ℕ)
    (hN : Module.finrank ℂ (kerLam μ lam) = N) :
    ∃ (b : Fin (bdNum μ lam) ⊕ Fin N → (TPQVar μ lam → ℂ))
      (θ : Fin (bdNum μ lam) ⊕ Fin N → ((TPQVar μ lam → ℂ) →ₗ[ℂ] ℂ))
      (L : Fin N → TBasis →₀ ℤ),
      (∀ f, b f ∈ tanPQ μ lam) ∧
      (∀ i, Lam μ lam (b (Sum.inl i)) = unitE μ lam i) ∧
      (∀ k, Lam μ lam (b (Sum.inr k)) = 0) ∧
      (∀ f g, θ f (b g) = if f = g then 1 else 0) ∧
      (∀ u ∈ tanPQ μ lam, u = ∑ f, θ f u • b f) ∧
      (∀ i, b (Sum.inl i) ∈ wtPiece (tpqWt μ lam) (eWt μ lam (bdEnum μ lam i).1)) ∧
      (∀ k, b (Sum.inr k) ∈ wtPiece (tpqWt μ lam) (L k)) ∧
      (∀ k, L k TBasis.deg = 0) ∧
      ∑ k, ex (L k) = coordChar (tpqWt μ lam) (kerLam μ lam) := by
  classical
  obtain ⟨hmap, -, hK, -⟩ := derivativeOnto μ lam hμ h0
  have hTP := isWtHom_tanPQ μ lam
  have hL := Onto.isWtMap_Lam μ lam
  -- the vectors `b_{inl i}`
  have hpre : ∀ i, ∃ u, u ∈ tanPQ μ lam ∧ Lam μ lam u = unitE μ lam i ∧
      u ∈ wtPiece (tpqWt μ lam) (eWt μ lam (bdEnum μ lam i).1) := by
    intro i
    have hi : unitE μ lam i ∈ (tanPQ μ lam).map (Lam μ lam) := by
      rw [hmap]; exact unitE_mem_eSpace μ lam i
    obtain ⟨u, hu, hLu⟩ := hi
    refine ⟨wtProj (tpqWt μ lam) (eWt μ lam (bdEnum μ lam i).1) u, hTP _ u hu, ?_,
      wtProj_mem _ _ _⟩
    rw [hL, hLu]
    apply wtProj_of_mem
    intro v hv
    rw [unitE, Pi.single_apply, if_neg]
    rintro rfl
    exact hv rfl
  choose bE hbE using hpre
  have hLE : ∀ i, Lam μ lam (bE i) = unitE μ lam i := fun i => (hbE i).2.1
  -- the vectors `b_{inr k}`
  obtain ⟨bK, L, hbK, hbKw, hLs, hbKli, hbKsp, hch⟩ :=
    exists_wtBasis (tpqWt μ lam) (kerLam μ lam) hK N hN
  let b : Fin (bdNum μ lam) ⊕ Fin N → (TPQVar μ lam → ℂ) := Sum.elim bE bK
  have hbT : ∀ f, b f ∈ tanPQ μ lam := by
    rintro (i | k)
    · exact (hbE i).1
    · exact (hbK k).1
  have hLK : ∀ k, Lam μ lam (bK k) = 0 := fun k => (hbK k).2
  -- spanning
  have hsp : ∀ u ∈ tanPQ μ lam, ∃ c : Fin (bdNum μ lam) ⊕ Fin N → ℂ, u = ∑ f, c f • b f := by
    intro u hu
    set u' := u - ∑ i, Lam μ lam u (bdEnum μ lam i).1 • bE i with hu'
    have hu'K : u' ∈ kerLam μ lam := by
      refine ⟨Submodule.sub_mem _ hu (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (hbE i).1), LinearMap.mem_ker.2 ?_⟩
      rw [hu', map_sub, map_sum]
      simp only [map_smul, hLE]
      rw [← eq_sum_unitE μ lam (Onto.Lam_mem_eSpace μ lam u), sub_self]
    obtain ⟨c, hc⟩ := hbKsp u' hu'K
    refine ⟨Sum.elim (fun i => Lam μ lam u (bdEnum μ lam i).1) c, ?_⟩
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, b]
    rw [← hc, hu', add_sub_cancel]
  -- linear independence
  have hli : ∀ c : Fin (bdNum μ lam) ⊕ Fin N → ℂ, ∑ f, c f • b f = 0 → c = 0 := by
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    simp only [Sum.elim_inl, Sum.elim_inr, b] at hc
    have hcl : ∀ i, c (Sum.inl i) = 0 := by
      intro i
      have h1 := congrArg (fun x => Lam μ lam x (bdEnum μ lam i).1) hc
      simp only [map_add, map_sum, map_smul, hLK, smul_zero, Finset.sum_const_zero, add_zero,
        map_zero, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        hLE, unitE_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
        Finset.mem_univ, if_true] at h1
      exact h1
    have hcr : (fun k => c (Sum.inr k)) = 0 := by
      apply hbKli
      simpa [hcl] using hc
    funext f
    rcases f with i | k
    · exact hcl i
    · exact congrFun hcr k
  -- the basis of `T ⊕ Nm_PQ` and its coordinate forms
  let bT : Fin (bdNum μ lam) ⊕ Fin N → tanPQ μ lam := fun f => ⟨b f, hbT f⟩
  have hliT : LinearIndependent ℂ bT := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : ∑ f, c f • b f = 0 := by
      have := congrArg (fun x : tanPQ μ lam => (x : TPQVar μ lam → ℂ)) hc
      simpa [bT, Submodule.coe_sum] using this
    exact congrFun (hli c h1)
  have hspT : ⊤ ≤ Submodule.span ℂ (Set.range bT) := by
    intro x _
    obtain ⟨c, hc⟩ := hsp x x.2
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c, Subtype.ext ?_⟩
    simp only [bT, Submodule.coe_sum, Submodule.coe_smul]
    exact hc.symm
  let BT : Module.Basis (Fin (bdNum μ lam) ⊕ Fin N) ℂ (tanPQ μ lam) := Module.Basis.mk hliT hspT
  have hext : ∀ f, ∃ g : (TPQVar μ lam → ℂ) →ₗ[ℂ] ℂ, g.comp (tanPQ μ lam).subtype = BT.coord f :=
    fun f => LinearMap.exists_extend (BT.coord f)
  choose θ hθ using hext
  have hθb : ∀ f g, θ f (b g) = if f = g then 1 else 0 := by
    intro f g
    have h1 : θ f (b g) = BT.coord f (bT g) := LinearMap.congr_fun (hθ f) (bT g)
    rw [h1, show bT g = BT g from (Module.Basis.mk_apply hliT hspT g).symm,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : f = g
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]
  have hrepr : ∀ u ∈ tanPQ μ lam, u = ∑ f, θ f u • b f := by
    intro u hu
    have h1 := congrArg (fun x : tanPQ μ lam => (x : TPQVar μ lam → ℂ)) (BT.sum_repr ⟨u, hu⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
    have h2 : ∀ f, θ f u = BT.repr ⟨u, hu⟩ f := fun f => LinearMap.congr_fun (hθ f) ⟨u, hu⟩
    refine h1.symm.trans (Finset.sum_congr rfl fun f _ => ?_)
    rw [h2 f, Module.Basis.mk_apply]
  refine ⟨b, θ, L, hbT, hLE, hLK, hθb, hrepr, fun i => (hbE i).2.2, hbKw, ?_, hch⟩
  intro k
  obtain ⟨v, -, hv⟩ := Finset.mem_image.1 (hLs k)
  rw [← hv]
  exact tpqWt_deg μ lam v

end

end Cor44

end WGA

end UnionCorr
