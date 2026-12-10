import StanleyConj.WGAGraded
import StanleyConj.UnionKPolyAlg
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Isotropic subspaces of a form of weight `β`

General linear algebra and combinatorics for the proof that the tangent cone of the union
correspondence at a smooth point has one normal weight `U_b` or `-L_b` for each box `b`
(`SmoothOneHook.lean`), a step of the proof that statement (S) (`StatementS`: the union
correspondence `𝔏` is smooth at `I_T` whenever `c^λ_{μν} = 1`) implies Stanley's Conjecture 8.5.
This file imports no file for `ν = (2, 1^k)`.

**Sources.** The statements are elementary and ours. `finrank_piece_add_finrank_piece` and
`exists_choice` are the counting of weights in the paragraph "The weights of `τ`" of Section 2 of
`stanley85_from_smoothness_note.tex` (note of 9 December 2026, proof of Theorem 1.1 (i)).

* `finrank_add_le_of_pairing`: if `B` is a bilinear form, `L₁ ≤ P`, no nonzero vector of `L₂` is
  orthogonal to `P`, and `B` vanishes on `L₁ × L₂`, then `dim L₁ + dim L₂ ≤ dim P`.
* `finrank_piece_add_finrank_piece`: let `V` be a subspace of `ι → ℂ` homogeneous for the degrees
  `wt` of the coordinates, and let `B` be a bilinear form with `B(x, y) = 0` for `x` of degree `γ`
  and `y` of degree `γ'` unless `γ + γ' = β`, such that no nonzero vector of `V` is orthogonal to
  `V`. If `L ≤ V` is homogeneous, `B` vanishes on `L × L` and `2 dim L = dim V`, then for every
  degree `γ`, `dim L_γ + dim L_{β-γ} = dim V_γ`, where `X_γ = X ∩ wtPiece wt γ`.
* `exists_choice`: let `p b`, `q b` be two weights for each element `b` of a finite set `S` with
  `p b + q b = β`, and let `P` be a multiset of weights with
  `#_γ P + #_{β-γ} P = #_γ (Σ_{b ∈ S} ({p b} + {q b}))` for every `γ`, where `#_γ M` is the
  multiplicity of `γ` in `M`. Then there is `A ⊆ S` with
  `P = Σ_{b ∈ S \ A} {p b} + Σ_{b ∈ A} {q b}`.
* `altSumM_injective`: `∏_{v ∈ M} (1 - e^v)` is injective on finitely supported functions when no
  `v ∈ M` is `0`. The same statement and proof are `Zeta.MacK.altSumM_injective`
  (`Hook21MacKAux.lean`), a file for `ν = (2, 1^k)` that a general file cannot import.
-/

open Module

namespace UnionCorr

namespace Isotropic

open WGA

noncomputable section

/-! ## A pairing bound -/

/-- **Isotropic subspaces of a pairing.** Let `B` be a bilinear form on a finite-dimensional
space `E` and `P`, `L₁`, `L₂` subspaces with `L₁ ≤ P`. If the only vector `w ∈ L₂` with
`B v w = 0` for all `v ∈ P` is `0`, and `B v w = 0` for all `v ∈ L₁`, `w ∈ L₂`, then
`dim L₁ + dim L₂ ≤ dim P`. Proof: the map `R : P → L₂^*`, `v ↦ B(v, ·)`, has rank `dim L₂`, since
its dual map composed with `L₂ ≅ L₂^{**}` is the injective map `w ↦ B(·, w)`, and `L₁` lies in its
kernel. -/
theorem finrank_add_le_of_pairing {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (B : E →ₗ[K] E →ₗ[K] K) {P L₁ L₂ : Submodule K E}
    (hnd : ∀ w ∈ L₂, (∀ v ∈ P, B v w = 0) → w = 0) (hL : L₁ ≤ P)
    (hiso : ∀ v ∈ L₁, ∀ w ∈ L₂, B v w = 0) :
    finrank K L₁ + finrank K L₂ ≤ finrank K P := by
  let R : P →ₗ[K] Module.Dual K L₂ := (B.domRestrict P).compl₂ L₂.subtype
  let S : L₂ →ₗ[K] Module.Dual K P := (B.flip.domRestrict L₂).compl₂ P.subtype
  have hR : ∀ (v : P) (w : L₂), R v w = B v w := fun _ _ => rfl
  have hS : ∀ (w : L₂) (v : P), S w v = B v w := fun _ _ => rfl
  have hSinj : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    apply Subtype.ext
    refine hnd w w.2 fun v hv => ?_
    have := LinearMap.congr_fun hw ⟨v, hv⟩
    rwa [hS, LinearMap.zero_apply] at this
  have hcomp : R.dualMap ∘ₗ (Module.evalEquiv K L₂).toLinearMap = S := by
    ext w v
    rfl
  have hrange : finrank K (LinearMap.range R) = finrank K L₂ := by
    rw [← LinearMap.finrank_range_dualMap_eq_finrank_range,
      ← LinearMap.range_comp_of_range_eq_top R.dualMap
        (LinearEquiv.range (Module.evalEquiv K L₂)), hcomp, LinearMap.finrank_range_of_inj hSinj]
  have hker : finrank K L₁ ≤ finrank K (LinearMap.ker R) := by
    let F : L₁ →ₗ[K] LinearMap.ker R :=
      LinearMap.codRestrict (LinearMap.ker R) (Submodule.inclusion hL) fun v => by
        rw [LinearMap.mem_ker]
        ext w
        rw [hR, LinearMap.zero_apply]
        exact hiso v v.2 w w.2
    refine LinearMap.finrank_le_finrank_of_injective (f := F) fun a b hab => ?_
    have h := congrArg (fun x : LinearMap.ker R => ((x : P) : E)) hab
    exact Subtype.ext h
  have h := LinearMap.finrank_range_add_finrank_ker R
  omega

/-! ## Homogeneous Lagrangian subspaces -/

section Pieces

variable {ι : Type*} [Fintype ι]

/-- `B(x, y) = 0` for every `x ∈ V` when `y` has degree `γ'` and `B(x', y) = 0` for every `x'` of
`V` of degree `β - γ'`. -/
theorem forall_eq_zero_of_piece {wt : ι → TBasis →₀ ℤ} {β γ : TBasis →₀ ℤ}
    (B : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) →ₗ[ℂ] ℂ) {V : Submodule ℂ (ι → ℂ)} (hV : IsWtHom wt V)
    (hwt : ∀ γ₁ γ₂ x y, x ∈ wtPiece wt γ₁ → y ∈ wtPiece wt γ₂ → γ₁ + γ₂ ≠ β → B x y = 0)
    {y : ι → ℂ} (hy : y ∈ wtPiece wt (β - γ)) (h : ∀ x ∈ V ⊓ wtPiece wt γ, B x y = 0) :
    ∀ x ∈ V, B x y = 0 := by
  intro x hx
  rw [← sum_wtProj wt (Finset.univ.image wt) le_rfl x, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = γ
  · subst hδ
    exact h _ ⟨hV δ x hx, wtProj_mem wt δ x⟩
  · refine hwt δ (β - γ) _ y (wtProj_mem wt δ x) hy fun h' => hδ ?_
    have : δ + (β - γ) - (β - γ) = β - (β - γ) := by rw [h']
    rwa [add_sub_cancel_right, sub_sub_cancel] at this

/-- The piece of degree `γ` of a subspace is `0` when no coordinate has degree `γ`. -/
theorem finrank_inf_wtPiece_eq_zero {wt : ι → TBasis →₀ ℤ} (X : Submodule ℂ (ι → ℂ))
    {γ : TBasis →₀ ℤ} (hγ : γ ∉ Finset.univ.image wt) :
    finrank ℂ ↥(X ⊓ wtPiece wt γ) = 0 := by
  rw [wtPiece_eq_bot wt hγ, inf_bot_eq, finrank_bot]

/-- **Homogeneous Lagrangian subspaces.** Let `V ≤ ι → ℂ` be homogeneous for the degrees `wt`,
and `B` a bilinear form with `B(x, y) = 0` whenever `x` has degree `γ₁`, `y` has degree `γ₂` and
`γ₁ + γ₂ ≠ β`, such that the only `y ∈ V` with `B(x, y) = 0` for all `x ∈ V` is `0`. Let `L ≤ V` be
homogeneous with `B = 0` on `L × L` and `2 dim L = dim V`. Then for every degree `γ`,
`dim L_γ + dim L_{β-γ} = dim V_γ`, with `X_γ = X ∩ wtPiece wt γ`. Proof:
`dim L_γ + dim L_{β-γ} ≤ dim V_γ` by `finrank_add_le_of_pairing`, and the sum over all `γ` of the
left sides is `2 dim L = dim V`, the sum of the right sides. -/
theorem finrank_piece_add_finrank_piece (wt : ι → TBasis →₀ ℤ) (β : TBasis →₀ ℤ)
    (B : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) →ₗ[ℂ] ℂ) {V L : Submodule ℂ (ι → ℂ)}
    (hV : IsWtHom wt V) (hL : IsWtHom wt L) (hLV : L ≤ V)
    (hwt : ∀ γ₁ γ₂ x y, x ∈ wtPiece wt γ₁ → y ∈ wtPiece wt γ₂ → γ₁ + γ₂ ≠ β → B x y = 0)
    (hnd : ∀ y ∈ V, (∀ x ∈ V, B x y = 0) → y = 0)
    (hiso : ∀ x ∈ L, ∀ y ∈ L, B x y = 0)
    (hdim : 2 * finrank ℂ L = finrank ℂ V) (γ : TBasis →₀ ℤ) :
    finrank ℂ ↥(L ⊓ wtPiece wt γ) + finrank ℂ ↥(L ⊓ wtPiece wt (β - γ)) =
      finrank ℂ ↥(V ⊓ wtPiece wt γ) := by
  set f : (TBasis →₀ ℤ) → ℕ := fun δ => finrank ℂ ↥(L ⊓ wtPiece wt δ) with hf
  set g : (TBasis →₀ ℤ) → ℕ := fun δ => finrank ℂ ↥(V ⊓ wtPiece wt δ) with hg
  show f γ + f (β - γ) = g γ
  -- the bound for every degree
  have hle : ∀ δ, f δ + f (β - δ) ≤ g δ := by
    intro δ
    refine finrank_add_le_of_pairing B (fun w hw h0 => ?_) (inf_le_inf_right _ hLV)
      (fun v hv w hw => hiso v hv.1 w hw.1)
    exact hnd w (hLV hw.1) (forall_eq_zero_of_piece B hV hwt hw.2 h0)
  set s := Finset.univ.image wt with hs
  set s' := s ∪ s.image (fun δ => β - δ) with hs'
  have hss' : s ⊆ s' := Finset.subset_union_left
  have hf0 : ∀ δ ∉ s, f δ = 0 := fun δ hδ => finrank_inf_wtPiece_eq_zero L hδ
  have hg0 : ∀ δ ∉ s, g δ = 0 := fun δ hδ => finrank_inf_wtPiece_eq_zero V hδ
  have hmem : ∀ δ ∈ s', β - δ ∈ s' := by
    intro δ hδ
    rcases Finset.mem_union.1 hδ with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨ε, hε, rfl⟩ := Finset.mem_image.1 h
      rw [sub_sub_cancel]
      exact Finset.mem_union_left _ hε
  have hsumf : ∑ δ ∈ s', f δ = finrank ℂ L := by
    rw [finrank_eq_sum_pieces hL, ← hs]
    exact (Finset.sum_subset hss' fun δ _ hδ => hf0 δ hδ).symm
  have hsumg : ∑ δ ∈ s', g δ = finrank ℂ V := by
    rw [finrank_eq_sum_pieces hV, ← hs]
    exact (Finset.sum_subset hss' fun δ _ hδ => hg0 δ hδ).symm
  have hsumf' : ∑ δ ∈ s', f (β - δ) = ∑ δ ∈ s', f δ :=
    Finset.sum_nbij' (fun δ => β - δ) (fun δ => β - δ) hmem hmem
      (fun δ _ => sub_sub_cancel β δ) (fun δ _ => sub_sub_cancel β δ) (fun δ _ => rfl)
  have hsum : ∑ δ ∈ s', (f δ + f (β - δ)) = ∑ δ ∈ s', g δ := by
    rw [Finset.sum_add_distrib, hsumf', hsumf, hsumg, ← hdim]
    ring
  by_cases hγ : γ ∈ s'
  · exact (Finset.sum_eq_sum_iff_of_le fun δ _ => hle δ).1 hsum γ hγ
  · have h1 : γ ∉ s := fun h => hγ (hss' h)
    have h2 : β - γ ∉ s := fun h => hγ (by
      have := Finset.mem_union_right s (Finset.mem_image_of_mem (fun δ => β - δ) h)
      rwa [sub_sub_cancel] at this)
    rw [hf0 γ h1, hf0 _ h2, hg0 γ h1]

end Pieces

/-! ## One weight for each element -/

section Choice

variable {α G : Type*} [DecidableEq α] [AddCommGroup G] [DecidableEq G]

/-- `#_γ (a ::ₘ M) + #_{β-γ} (a ::ₘ M) = #_γ M + #_{β-γ} M + [γ = a] + [γ = β - a]`. -/
theorem count_cons_add_count_cons (β a γ : G) (M : Multiset G) :
    (a ::ₘ M).count γ + (a ::ₘ M).count (β - γ) =
      M.count γ + M.count (β - γ) + ((if γ = a then 1 else 0) + if γ = β - a then 1 else 0) := by
  rw [Multiset.count_cons, Multiset.count_cons]
  have h : (β - γ = a) ↔ (γ = β - a) := by
    constructor
    · intro h
      rw [← h]
      abel
    · intro h
      rw [h]
      abel
  simp only [h]
  ring

/-- **One weight for each element.** Let `S` be a finite set with two weights `p b`, `q b` for
each `b ∈ S`, `p b + q b = β`, and let `P` be a multiset of weights such that for every `γ`,
`#_γ P + #_{β-γ} P` is the multiplicity of `γ` in `Σ_{b ∈ S} ({p b} + {q b})`, with `#_γ P` the
multiplicity of `γ` in `P`. Then there is a subset `A ⊆ S` with
`P = Σ_{b ∈ S \ A} {p b} + Σ_{b ∈ A} {q b}`. Proof by induction on `S`: for `b ∈ S` the hypothesis
at `γ = p b` shows that `p b` or `q b = β - p b` lies in `P`, and the hypothesis holds for `S \ {b}`
and `P` with that element removed once. -/
theorem exists_choice (p q : α → G) (β : G) (hpq : ∀ b, p b + q b = β) :
    ∀ (S : Finset α) (P : Multiset G),
      (∀ γ, P.count γ + P.count (β - γ) = (S.val.map p + S.val.map q).count γ) →
        ∃ A ⊆ S, P = (S \ A).val.map p + A.val.map q := by
  have hq : ∀ b, q b = β - p b := fun b => by rw [← hpq b]; abel
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro P h
    refine ⟨∅, subset_refl _, ?_⟩
    simp only [Finset.sdiff_empty, Finset.empty_val, Multiset.map_zero, add_zero]
    ext γ
    have := h γ
    simp only [Finset.empty_val, Multiset.map_zero, add_zero, Multiset.count_zero] at this
    rw [Multiset.count_zero]
    omega
  | @insert a S ha ih =>
    intro P h
    have hval : (insert a S).val = a ::ₘ S.val := Finset.insert_val_of_notMem ha
    have hcount : ∀ γ, (((insert a S).val.map p + (insert a S).val.map q).count γ) =
        (S.val.map p + S.val.map q).count γ +
          ((if γ = p a then 1 else 0) + if γ = β - p a then 1 else 0) := by
      intro γ
      rw [hval, Multiset.map_cons, Multiset.map_cons, Multiset.count_add, Multiset.count_add,
        Multiset.count_cons, Multiset.count_cons, ← hq a]
      ring
    have hpa := h (p a)
    rw [hcount, if_pos rfl] at hpa
    by_cases hp : p a ∈ P
    · -- `p a ∈ P`: `a` goes outside `A`
      obtain ⟨P', rfl⟩ : ∃ P', P = p a ::ₘ P' := ⟨P.erase (p a), (Multiset.cons_erase hp).symm⟩
      obtain ⟨A, hAS, hA⟩ := ih P' fun γ => by
        have h1 := h γ
        rw [count_cons_add_count_cons, hcount] at h1
        omega
      have haA : a ∉ A := fun h' => ha (hAS h')
      refine ⟨A, hAS.trans (Finset.subset_insert a S), ?_⟩
      have hsd : insert a S \ A = insert a (S \ A) := Finset.insert_sdiff_of_notMem S haA
      rw [hsd, Finset.insert_val_of_notMem (fun h' => ha (Finset.mem_sdiff.1 h').1),
        Multiset.map_cons, Multiset.cons_add, hA]
    · -- `q a = β - p a ∈ P`: `a` goes into `A`
      have hqP : q a ∈ P := by
        rw [hq a]
        by_contra hq'
        rw [Multiset.count_eq_zero.2 hp, Multiset.count_eq_zero.2 hq'] at hpa
        omega
      obtain ⟨P', rfl⟩ : ∃ P', P = q a ::ₘ P' := ⟨P.erase (q a), (Multiset.cons_erase hqP).symm⟩
      obtain ⟨A, hAS, hA⟩ := ih P' fun γ => by
        have h1 := h γ
        have hqa : β - q a = p a := by rw [hq a, sub_sub_cancel]
        rw [count_cons_add_count_cons, hcount, hqa, ← hq a] at h1
        omega
      have haA : a ∉ A := fun h' => ha (hAS h')
      refine ⟨insert a A, Finset.insert_subset_insert a hAS, ?_⟩
      have hsd : insert a S \ insert a A = S \ A := by
        rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem ha]
      rw [hsd, Finset.insert_val_of_notMem haA, Multiset.map_cons, Multiset.add_cons, hA]

/-- `exists_choice` with the conclusion `P + (Σ_{b ∈ A} {p b} + Σ_{b ∈ S \ A} {q b}) =
Σ_{b ∈ S} ({p b} + {q b})`. -/
theorem exists_choice_add (p q : α → G) (β : G) (hpq : ∀ b, p b + q b = β) (S : Finset α)
    (P : Multiset G)
    (h : ∀ γ, P.count γ + P.count (β - γ) = (S.val.map p + S.val.map q).count γ) :
    ∃ A ⊆ S, P + (A.val.map p + (S \ A).val.map q) = S.val.map p + S.val.map q := by
  obtain ⟨A, hAS, hA⟩ := exists_choice p q β hpq S P h
  refine ⟨A, hAS, ?_⟩
  have hS : S.val = (S \ A).val + A.val := by
    rw [Finset.sdiff_val, tsub_add_cancel_of_le (Finset.val_le_iff.mpr hAS)]
  rw [hA, hS, Multiset.map_add, Multiset.map_add]
  abel

end Choice

/-! ## `∏ (1 - e^v)` is injective on finitely supported functions -/

section Injective

open StairTC

/-- `D_v f = f - f(· - v)` determines a finitely supported `f` when `v ≠ 0`. The same statement
and proof are `Zeta.MacK.dOp_injective` (`Hook21MacKAux.lean`). -/
theorem dOp_injective {G : Type*} (v : G →₀ ℤ) (hv : v ≠ 0) {f g : (G →₀ ℤ) → ℤ}
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite)
    (h : Geo.dOp v f = Geo.dOp v g) : f = g := by
  funext γ
  by_contra hne
  have hstep : ∀ δ, f δ - g δ = f (δ - v) - g (δ - v) := by
    intro δ
    have := congrFun h δ
    simp only [Geo.dOp] at this
    linarith
  have hiter : ∀ k : ℕ, f (γ - (k : ℤ) • v) - g (γ - (k : ℤ) • v) = f γ - g γ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih, hstep (γ - (k : ℤ) • v)]
      congr 2 <;> · push_cast; rw [add_smul, one_smul, sub_sub]
  have hsub : ∀ k : ℕ, γ - (k : ℤ) • v ∈ Function.support f ∪ Function.support g := by
    intro k
    by_contra hk
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hk
    apply hne
    have := hiter k
    rw [hk.1, hk.2, sub_zero] at this
    linarith
  have hinj : Function.Injective fun k : ℕ => γ - (k : ℤ) • v := by
    intro a b hab
    simp only [sub_right_inj] at hab
    exact_mod_cast smul_left_injective ℤ hv hab
  exact Set.infinite_of_injective_forall_mem hinj hsub (hf.union hg)

/-- `∏_{v ∈ M} (1 - e^v) f` determines a finitely supported `f` when no `v ∈ M` is `0`. The same
statement and proof are `Zeta.MacK.altSumM_injective` (`Hook21MacKAux.lean`). -/
theorem altSumM_injective {G : Type*} (M : Multiset (G →₀ ℤ)) (hM : ∀ v ∈ M, v ≠ 0)
    {f g : (G →₀ ℤ) → ℤ} (hf : (Function.support f).Finite) (hg : (Function.support g).Finite)
    (h : altSumM M f = altSumM M g) : f = g := by
  induction M using Multiset.induction_on with
  | empty => rwa [altSumM_zero, altSumM_zero] at h
  | cons a M ih =>
    rw [altSumM_cons, altSumM_cons] at h
    exact ih (fun v hv => hM v (Multiset.mem_cons_of_mem hv))
      (dOp_injective a (hM a (Multiset.mem_cons_self a M)) (altSumM_support_finite M f hf)
        (altSumM_support_finite M g hg) h)

end Injective

end

end Isotropic

end UnionCorr
