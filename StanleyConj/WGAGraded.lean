import StanleyConj.WGADefs

/-!
# Weighted coordinate spaces: characters and dimensions

Proves linear algebra for §3 of `window_germ_algebraic.tex` (version of 8 December 2026, ours,
unpublished, called the note below; see `WGADefs.lean`). The statements are elementary. A
space with coordinates `ι` of degrees `wt : ι → TBasis →₀ ℤ` is `ι → ℂ`. For homogeneous
subspaces and homogeneous linear maps:

* `coordChar_ker_add_map`: `ch(V ∩ ker f) + ch(f(V)) = ch(V)`;
* `tot_coordChar`: the sum of the coefficients of `ch(V)` is `dim V`;
* `coordChar_coordSpan`: the character of the span of a set `t` of basis vectors is
  `Σ_{i ∈ t} e^{wt i}`;
* `coordChar_comap_inl`: `ch(V ⊕ ℂ^κ) = ch(V) + Σ_j e^{wt' j}`.
-/

open MvPolynomial

namespace UnionCorr

namespace WGA

noncomputable section

variable {ι κ : Type*}

/-! ## Projections -/

theorem wtProj_apply (wt : ι → TBasis →₀ ℤ) (w : TBasis →₀ ℤ) (x : ι → ℂ) (i : ι) :
    wtProj wt w x i = if wt i = w then x i else 0 := rfl

/-- The projection `wtProj wt w x` lies in `wtPiece wt w`. -/
theorem wtProj_mem (wt : ι → TBasis →₀ ℤ) (w : TBasis →₀ ℤ) (x : ι → ℂ) :
    wtProj wt w x ∈ wtPiece wt w := by
  intro i hi
  rw [wtProj_apply, if_neg hi]

/-- The projection onto `wtPiece wt w` fixes the vectors of `wtPiece wt w`. -/
theorem wtProj_of_mem {wt : ι → TBasis →₀ ℤ} {w : TBasis →₀ ℤ} {x : ι → ℂ}
    (hx : x ∈ wtPiece wt w) : wtProj wt w x = x := by
  funext i
  rw [wtProj_apply]
  split_ifs with h
  · rfl
  · exact (hx i h).symm

theorem wtProj_of_mem_ne {wt : ι → TBasis →₀ ℤ} {w w' : TBasis →₀ ℤ} {x : ι → ℂ}
    (hx : x ∈ wtPiece wt w') (h : w' ≠ w) : wtProj wt w x = 0 := by
  funext i
  rw [wtProj_apply]
  split_ifs with hi
  · exact hx i (by rw [hi]; exact h.symm)
  · rfl

/-- A vector is the sum of its components. -/
theorem sum_wtProj [Fintype ι] (wt : ι → TBasis →₀ ℤ) (s : Finset (TBasis →₀ ℤ))
    (hs : Finset.univ.image wt ⊆ s) (x : ι → ℂ) : ∑ w ∈ s, wtProj wt w x = x := by
  funext i
  rw [Finset.sum_apply]
  simp only [wtProj_apply]
  rw [Finset.sum_ite_eq, if_pos (hs (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]

/-- If no coordinate has the degree `w`, then `wtPiece wt w = 0`. -/
theorem wtPiece_eq_bot [Fintype ι] (wt : ι → TBasis →₀ ℤ) {w : TBasis →₀ ℤ}
    (hw : w ∉ Finset.univ.image wt) : wtPiece wt w = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  funext i
  exact hx i fun h => hw (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))

/-! ## Homogeneous maps and subspaces -/

/-- The linear map `f` is homogeneous of degree `0` for the degrees `wt` and `wt'` of the
coordinates: it commutes with the projections onto the parts of each degree. -/
def IsWtMap (wt : ι → TBasis →₀ ℤ) (wt' : κ → TBasis →₀ ℤ) (f : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) : Prop :=
  ∀ w x, f (wtProj wt w x) = wtProj wt' w (f x)

/-- The whole space `ι → ℂ` is homogeneous. -/
theorem isWtHom_top (wt : ι → TBasis →₀ ℤ) : IsWtHom wt (⊤ : Submodule ℂ (ι → ℂ)) :=
  fun _ _ _ => Submodule.mem_top

theorem isWtHom_bot (wt : ι → TBasis →₀ ℤ) : IsWtHom wt (⊥ : Submodule ℂ (ι → ℂ)) := by
  intro w x hx
  rw [Submodule.mem_bot] at hx ⊢
  rw [hx, map_zero]

/-- The intersection of two homogeneous subspaces is homogeneous. -/
theorem IsWtHom.inf {wt : ι → TBasis →₀ ℤ} {V V' : Submodule ℂ (ι → ℂ)} (h : IsWtHom wt V)
    (h' : IsWtHom wt V') : IsWtHom wt (V ⊓ V') :=
  fun w x hx => ⟨h w x hx.1, h' w x hx.2⟩

/-- The kernel of a homogeneous linear map is a homogeneous subspace. -/
theorem IsWtMap.ker {wt : ι → TBasis →₀ ℤ} {wt' : κ → TBasis →₀ ℤ} {f : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (hf : IsWtMap wt wt' f) : IsWtHom wt (LinearMap.ker f) := by
  intro w x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [hf, hx, map_zero]

/-- The image of a homogeneous subspace under a homogeneous linear map is homogeneous. -/
theorem IsWtHom.map {wt : ι → TBasis →₀ ℤ} {wt' : κ → TBasis →₀ ℤ} {f : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    {V : Submodule ℂ (ι → ℂ)} (hV : IsWtHom wt V) (hf : IsWtMap wt wt' f) :
    IsWtHom wt' (V.map f) := by
  rintro w _ ⟨x, hx, rfl⟩
  exact ⟨wtProj wt w x, hV w x hx, hf w x⟩

/-- The preimage of a homogeneous subspace under a homogeneous linear map is homogeneous. -/
theorem IsWtHom.comap {wt : ι → TBasis →₀ ℤ} {wt' : κ → TBasis →₀ ℤ}
    {f : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)} {V' : Submodule ℂ (κ → ℂ)} (hV : IsWtHom wt' V')
    (hf : IsWtMap wt wt' f) : IsWtHom wt (V'.comap f) := by
  intro w x hx
  rw [Submodule.mem_comap] at hx ⊢
  rw [hf]
  exact hV w _ hx

/-- A criterion for `IsWtMap`: the image of the basis vector `e_i` has the degree `wt i`. -/
theorem isWtMap_of_single [Fintype ι] [DecidableEq ι] {wt : ι → TBasis →₀ ℤ}
    {wt' : κ → TBasis →₀ ℤ} {f : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (h : ∀ i, f (Pi.single i 1) ∈ wtPiece wt' (wt i)) : IsWtMap wt wt' f := by
  intro w x
  have hx : ∀ y : ι → ℂ, f y = ∑ i, y i • f (Pi.single i 1) := by
    intro y
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hx (wtProj wt w x), hx x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, wtProj_apply]
  by_cases hi : wt i = w
  · rw [if_pos hi, wtProj_of_mem (hi ▸ h i)]
  · rw [if_neg hi, zero_smul, wtProj_of_mem_ne (h i) hi, smul_zero]

/-! ## Rank and nullity, degree by degree -/

/-- Rank and nullity in each degree. -/
theorem finrank_piece_ker_add_map [Finite ι] {wt : ι → TBasis →₀ ℤ} {wt' : κ → TBasis →₀ ℤ}
    {f : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)} {V : Submodule ℂ (ι → ℂ)} (hV : IsWtHom wt V)
    (hf : IsWtMap wt wt' f) (w : TBasis →₀ ℤ) :
    Module.finrank ℂ ↥(V ⊓ LinearMap.ker f ⊓ wtPiece wt w) +
        Module.finrank ℂ ↥(V.map f ⊓ wtPiece wt' w) =
      Module.finrank ℂ ↥(V ⊓ wtPiece wt w) := by
  set W : Submodule ℂ (ι → ℂ) := V ⊓ wtPiece wt w with hW
  have hmap : V.map f ⊓ wtPiece wt' w = W.map f := by
    apply le_antisymm
    · rintro y ⟨⟨x, hx, rfl⟩, hy⟩
      refine ⟨wtProj wt w x, ⟨hV w x hx, wtProj_mem wt w x⟩, ?_⟩
      rw [hf, wtProj_of_mem hy]
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
      rw [← wtProj_of_mem hx.2, hf]
      exact wtProj_mem wt' w _
  have hker : V ⊓ LinearMap.ker f ⊓ wtPiece wt w = W ⊓ LinearMap.ker f := by
    rw [hW, inf_right_comm]
  have hr : LinearMap.range (f.domRestrict W) = W.map f := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, LinearMap.domRestrict_apply, Subtype.exists,
      exists_prop]
  have hk : (LinearMap.ker (f.domRestrict W)).map W.subtype = W ⊓ LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨⟨x, hx⟩, hx', rfl⟩
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict W)
  have h2 := Submodule.finrank_map_subtype_eq W (LinearMap.ker (f.domRestrict W))
  rw [hk] at h2
  rw [hr, ← h2] at h
  rw [hmap, hker, add_comm]
  exact h

/-! ## Characters -/

/-- The sum defining `coordChar` can be taken over any finite set that contains the degrees of the
coordinates. -/
theorem coordChar_eq_sum [Fintype ι] (wt : ι → TBasis →₀ ℤ) (V : Submodule ℂ (ι → ℂ))
    (s : Finset (TBasis →₀ ℤ)) (hs : Finset.univ.image wt ⊆ s) :
    coordChar wt V = ∑ w ∈ s, (Module.finrank ℂ ↥(V ⊓ wtPiece wt w) : ℤ) • ex w := by
  rw [coordChar]
  apply Finset.sum_subset hs
  intro w _ hw
  have h0 : V ⊓ wtPiece wt w = ⊥ := by rw [wtPiece_eq_bot wt hw, inf_bot_eq]
  rw [h0, finrank_bot, Nat.cast_zero, zero_smul]

/-- **Rank and nullity for characters**: for a homogeneous subspace `V` and a homogeneous map `f`,
`ch(V ∩ ker f) + ch(f(V)) = ch(V)`. -/
theorem coordChar_ker_add_map [Fintype ι] [Fintype κ] {wt : ι → TBasis →₀ ℤ}
    {wt' : κ → TBasis →₀ ℤ} {f : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)} {V : Submodule ℂ (ι → ℂ)}
    (hV : IsWtHom wt V) (hf : IsWtMap wt wt' f) :
    coordChar wt (V ⊓ LinearMap.ker f) + coordChar wt' (V.map f) = coordChar wt V := by
  rw [coordChar_eq_sum wt _ (Finset.univ.image wt ∪ Finset.univ.image wt') Finset.subset_union_left,
    coordChar_eq_sum wt' _ (Finset.univ.image wt ∪ Finset.univ.image wt')
      Finset.subset_union_right,
    coordChar_eq_sum wt V (Finset.univ.image wt ∪ Finset.univ.image wt') Finset.subset_union_left,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← add_smul, ← finrank_piece_ker_add_map hV hf w, Nat.cast_add]

/-- The sum of the coefficients of a character (`u = v = 1`). -/
def tot : Char →+* ℤ :=
  (AddMonoidAlgebra.lift ℤ ℤ (TBasis →₀ ℤ) (1 : Multiplicative (TBasis →₀ ℤ) →* ℤ)).toRingHom

/-- The sum of the coefficients of `e^w` is `1`. -/
@[simp] theorem tot_ex (w : TBasis →₀ ℤ) : tot (ex w) = 1 := by
  simp [tot, ex, AddMonoidAlgebra.lift_single]

/-- A homogeneous subspace is the direct sum of its parts: the dimensions add up. -/
theorem finrank_eq_sum_pieces [Fintype ι] {wt : ι → TBasis →₀ ℤ} {V : Submodule ℂ (ι → ℂ)}
    (hV : IsWtHom wt V) :
    Module.finrank ℂ V =
      ∑ w ∈ Finset.univ.image wt, Module.finrank ℂ ↥(V ⊓ wtPiece wt w) := by
  set s := Finset.univ.image wt with hs
  let Φ : V →ₗ[ℂ] (∀ w : s, ↥(V ⊓ wtPiece wt w)) :=
    { toFun := fun x w => ⟨wtProj wt w x, hV w x x.2, wtProj_mem wt w x⟩
      map_add' := fun x y => by
        funext w
        apply Subtype.ext
        simp
      map_smul' := fun a x => by
        funext w
        apply Subtype.ext
        simp }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    rw [← sum_wtProj wt s (subset_of_eq hs.symm) (x : ι → ℂ)]
    rw [Submodule.coe_zero]
    apply Finset.sum_eq_zero
    intro w hw
    have := congrArg (fun y : (∀ w : s, ↥(V ⊓ wtPiece wt w)) => ((y ⟨w, hw⟩ : ↥(V ⊓ wtPiece wt w)) :
      ι → ℂ)) hx
    simpa [Φ] using this
  have hsurj : Function.Surjective Φ := by
    intro y
    refine ⟨⟨∑ w : s, ((y w : ↥(V ⊓ wtPiece wt w)) : ι → ℂ),
      Submodule.sum_mem _ fun w _ => (y w).2.1⟩, ?_⟩
    funext w'
    apply Subtype.ext
    show wtProj wt w' (∑ w : s, ((y w : ↥(V ⊓ wtPiece wt w)) : ι → ℂ)) = _
    rw [map_sum, Finset.sum_eq_single w']
    · exact wtProj_of_mem (y w').2.2
    · intro w _ hne
      exact wtProj_of_mem_ne (y w).2.2 fun h => hne (Subtype.ext h)
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [(LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_coe_sort s fun w => Module.finrank ℂ ↥(V ⊓ wtPiece wt w)]

/-- The sum of the coefficients of the character of a homogeneous subspace is its dimension. -/
theorem tot_coordChar [Fintype ι] {wt : ι → TBasis →₀ ℤ} {V : Submodule ℂ (ι → ℂ)}
    (hV : IsWtHom wt V) : tot (coordChar wt V) = (Module.finrank ℂ V : ℤ) := by
  rw [coordChar, map_sum, finrank_eq_sum_pieces hV, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [zsmul_eq_mul, map_mul, tot_ex, mul_one]
  simp

/-! ## Spans of basis vectors -/

/-- The span of the basis vectors `e_i`, `i ∈ t`. -/
def coordSpan (t : Set ι) : Submodule ℂ (ι → ℂ) where
  carrier := {x | ∀ i, i ∉ t → x i = 0}
  add_mem' := fun {x y} hx hy i hi => by rw [Pi.add_apply, hx i hi, hy i hi, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun a x hx i hi => by rw [Pi.smul_apply, hx i hi, smul_zero]

/-- A vector lies in the span of the basis vectors `e_i`, `i ∈ t`, exactly when its coordinates
outside `t` are `0`. -/
theorem mem_coordSpan {t : Set ι} {x : ι → ℂ} : x ∈ coordSpan t ↔ ∀ i, i ∉ t → x i = 0 := Iff.rfl

/-- The span of a set of basis vectors is homogeneous for every choice of degrees. -/
theorem isWtHom_coordSpan (wt : ι → TBasis →₀ ℤ) (t : Set ι) : IsWtHom wt (coordSpan t) := by
  intro w x hx i hi
  rw [wtProj_apply, hx i hi, ite_self]

theorem coordSpan_univ : coordSpan (Set.univ : Set ι) = ⊤ := by
  rw [eq_top_iff]
  intro x _ i hi
  exact absurd (Set.mem_univ i) hi

theorem finrank_coordSpan [DecidableEq ι] (t : Finset ι) :
    Module.finrank ℂ (coordSpan (t : Set ι)) = t.card := by
  let e : coordSpan (t : Set ι) ≃ₗ[ℂ] (t → ℂ) :=
    { toFun := fun x i => (x : ι → ℂ) i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨fun i => if h : i ∈ t then y ⟨i, h⟩ else 0, fun i hi =>
        dif_neg (by simpa using hi)⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext i
        by_cases h : i ∈ t
        · simp [h]
        · simp only [dif_neg h]
          exact (x.2 i (by simpa using h)).symm
      right_inv := fun y => by
        funext i
        simp }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- The character of the span of the basis vectors `e_i`, `i ∈ t`, is `Σ_{i ∈ t} e^{wt i}`. -/
theorem coordChar_coordSpan [Fintype ι] [DecidableEq ι] (wt : ι → TBasis →₀ ℤ) (t : Finset ι) :
    coordChar wt (coordSpan (t : Set ι)) = ∑ i ∈ t, ex (wt i) := by
  have hp : ∀ w, coordSpan (t : Set ι) ⊓ wtPiece wt w =
      coordSpan ((t.filter fun i => wt i = w : Finset ι) : Set ι) := by
    intro w
    ext x
    simp only [Submodule.mem_inf, mem_coordSpan, Finset.mem_coe, Finset.mem_filter, not_and]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases h : i ∈ t
      · exact h2 i (hi h)
      · exact h1 i h
    · intro h
      exact ⟨fun i hi => h i fun h' => absurd h' hi, fun i hi => h i fun _ => hi⟩
  have hfr : ∀ w, Module.finrank ℂ ↥(coordSpan (t : Set ι) ⊓ wtPiece wt w) =
      (t.filter fun i => wt i = w).card := by
    intro w
    rw [hp, finrank_coordSpan]
  rw [coordChar]
  simp only [hfr]
  rw [← Finset.sum_fiberwise_of_maps_to (s := t) (t := Finset.univ.image wt) (g := wt)
    (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℤ]

/-- The character of the whole space is `Σ_i e^{wt i}`. -/
theorem coordChar_top [Fintype ι] [DecidableEq ι] (wt : ι → TBasis →₀ ℤ) :
    coordChar wt (⊤ : Submodule ℂ (ι → ℂ)) = ∑ i, ex (wt i) := by
  rw [← coordSpan_univ, ← Finset.coe_univ, coordChar_coordSpan]

/-! ## A direct sum with a coordinate space -/

/-- The projection `ℂ^ι ⊕ ℂ^κ → ℂ^ι` onto the first component is homogeneous for the degrees
`wt`, `wt'` on `ι ⊕ κ` and `wt` on `ι`. -/
theorem isWtMap_funLeft_inl (wt : ι → TBasis →₀ ℤ) (wt' : κ → TBasis →₀ ℤ) :
    IsWtMap (Sum.elim wt wt') wt (LinearMap.funLeft ℂ ℂ (Sum.inl : ι → ι ⊕ κ)) := by
  intro w x
  funext i
  rfl

theorem isWtMap_funLeft_inr (wt : ι → TBasis →₀ ℤ) (wt' : κ → TBasis →₀ ℤ) :
    IsWtMap (Sum.elim wt wt') wt' (LinearMap.funLeft ℂ ℂ (Sum.inr : κ → ι ⊕ κ)) := by
  intro w x
  funext i
  rfl

/-- `ch(V ⊕ ℂ^κ) = ch(V) + Σ_j e^{wt' j}`: the character of the space of the vectors of
`ℂ^ι ⊕ ℂ^κ` whose first component lies in the homogeneous subspace `V`. -/
theorem coordChar_comap_inl [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (wt : ι → TBasis →₀ ℤ) (wt' : κ → TBasis →₀ ℤ) {V : Submodule ℂ (ι → ℂ)}
    (hV : IsWtHom wt V) :
    coordChar (Sum.elim wt wt') (V.comap (LinearMap.funLeft ℂ ℂ (Sum.inl : ι → ι ⊕ κ))) =
      coordChar wt V + ∑ j, ex (wt' j) := by
  have hf := isWtMap_funLeft_inl wt wt'
  have hsurj : Function.Surjective (LinearMap.funLeft ℂ ℂ (Sum.inl : ι → ι ⊕ κ)) := by
    intro x
    exact ⟨Sum.elim x 0, rfl⟩
  have h := coordChar_ker_add_map (hV.comap hf) hf
  rw [Submodule.map_comap_eq_of_surjective hsurj] at h
  have hk : V.comap (LinearMap.funLeft ℂ ℂ (Sum.inl : ι → ι ⊕ κ)) ⊓
      LinearMap.ker (LinearMap.funLeft ℂ ℂ (Sum.inl : ι → ι ⊕ κ)) =
      coordSpan ((Finset.univ.image (Sum.inr : κ → ι ⊕ κ) : Finset (ι ⊕ κ)) : Set (ι ⊕ κ)) := by
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_comap, LinearMap.mem_ker, mem_coordSpan,
      Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, not_exists]
    constructor
    · rintro ⟨_, h2⟩ i hi
      rcases i with i | j
      · exact congrFun h2 i
      · exact absurd rfl (hi j)
    · intro h
      have h0 : LinearMap.funLeft ℂ ℂ (Sum.inl : ι → ι ⊕ κ) x = 0 := by
        funext i
        exact h (Sum.inl i) (fun j hj => by cases hj)
      exact ⟨by rw [h0]; exact V.zero_mem, h0⟩
  rw [hk, coordChar_coordSpan, Finset.sum_image fun a _ b _ hab => Sum.inr_injective hab] at h
  simp only [Sum.elim_inr] at h
  rw [← h, add_comm]

end

end WGA

end UnionCorr
