import StanleyConj.GenStanleySumsObs
import StanleyConj.GenGeometricWeyl

/-!
# Stanley chambers of a framed cone

A chamber is a class of generic frame weights with the same initial ideal. The Weyl
symmetry group (WSG) of the frame is `frameSymm`: the coordinate permutations of monomial
symmetries of the cone that preserve the pairing of the frame. The full geometric Weyl
group need not preserve a fixed pairing. For a separating diagonal symmetry group,
`frameSymmEquiv` identifies the WSG with the corresponding subgroup of the normalizer quotient.

The frame-preserving group acts on chambers for every frame and ideal. It sends any
existing Stanley expansion to an expansion of the transformed chamber.
`HasStanleyExpansions` assumes existence and nonnegativity in every chamber.
Lean proves uniqueness and equivariance of the resulting expansions.
The set of diagrams of largest multiplicity is equivariant, including in chambers with
ties. A diagram is attracting exactly when it is the only maximizer.
-/

open MvPolynomial

namespace UnionCorr.FrameSums

noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {F : Frame σ} {I : Ideal (MvPolynomial σ ℂ)}

/-- The WSG of a frame, expressed inside the diagonal normalizer quotient of its ideal. -/
def pairingWeylSubgroup (F : Frame σ)
    (hs : MonSymm.SeparatesCoordinates (MonSymm.diagonalSymm I)) :
    Subgroup (MonSymm.geometricWeylGroup (MonSymm.diagonalSymm I)) :=
  (frameSymm F I).comap
    ((MonSymm.monSymm I).subtype.comp (MonSymm.diagonalWeylEquiv hs).toMonoidHom)

/-- Under the diagonal normalizer comparison, the WSG consists of the Weyl elements
whose coordinate permutations preserve the unordered pairs, not necessarily the upper labels. -/
def frameSymmEquiv (F : Frame σ)
    (hs : MonSymm.SeparatesCoordinates (MonSymm.diagonalSymm I)) :
    pairingWeylSubgroup F hs ≃* frameSymm F I :=
  let f : pairingWeylSubgroup F hs →* frameSymm F I :=
    { toFun := fun w => ⟨(MonSymm.diagonalWeylEquiv hs w.val).val, w.property⟩
      map_one' := Subtype.ext (congrArg ((↑) : MonSymm.monSymm I → Equiv.Perm σ)
        (map_one (MonSymm.diagonalWeylEquiv hs)))
      map_mul' := fun a b =>
        Subtype.ext (congrArg ((↑) : MonSymm.monSymm I → Equiv.Perm σ)
          (map_mul (MonSymm.diagonalWeylEquiv hs) a.val b.val)) }
  MulEquiv.ofBijective f
    ⟨fun a b hab => Subtype.ext ((MonSymm.diagonalWeylEquiv hs).injective
      (Subtype.ext (congrArg ((↑) : frameSymm F I → Equiv.Perm σ) hab))),
      fun e => by
        let p : MonSymm.monSymm I := ⟨e.val, (Subgroup.mem_inf.mp e.property).1⟩
        have hp := (MonSymm.diagonalWeylEquiv hs).apply_symm_apply p
        refine ⟨⟨(MonSymm.diagonalWeylEquiv hs).symm p, ?_⟩, ?_⟩
        · change (MonSymm.diagonalWeylEquiv hs ((MonSymm.diagonalWeylEquiv hs).symm p)).val ∈
            frameSymm F I
          rw [hp]
          exact e.property
        · exact Subtype.ext (congrArg ((↑) : MonSymm.monSymm I → Equiv.Perm σ) hp)⟩

/-- A generic weight in the fixed frame. -/
abbrev GenericWeight (F : Frame σ) (I : Ideal (MvPolynomial σ ℂ)) :=
  {ω : σ → ℕ // IsGeneric F I ω}

/-- Generic weights define the same chamber exactly when their initial ideals agree. -/
def chamberSetoid (F : Frame σ) (I : Ideal (MvPolynomial σ ℂ)) : Setoid (GenericWeight F I) where
  r ω η := limit ω.val I = limit η.val I
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- A chamber of the fixed frame, represented by any one of its generic weights. -/
def Chamber (F : Frame σ) (I : Ideal (MvPolynomial σ ℂ)) := Quotient (chamberSetoid F I)

namespace Chamber

/-- The chamber of a generic weight. -/
def ofWeight (ω : GenericWeight F I) : Chamber F I := Quotient.mk _ ω

/-- The initial ideal is independent of the choice of weight in the chamber. -/
def ideal (τ : Chamber F I) : Ideal (MvPolynomial σ ℂ) :=
  Quotient.lift (fun ω : GenericWeight F I => limit ω.val I) (fun _ _ h => h) τ

/-- The ideal of the chamber represented by `ω` is the weight initial ideal at `ω`. -/
@[simp] theorem ideal_ofWeight (ω : GenericWeight F I) : (ofWeight ω).ideal = limit ω.val I := rfl

/-- Two chambers of a fixed framed ideal are equal when their initial ideals agree. -/
theorem ideal_injective : Function.Injective (ideal (F := F) (I := I)) := by
  intro τ υ
  refine Quotient.inductionOn₂ τ υ fun ω η h => ?_
  exact Quotient.sound h

/-- The weight of the transformed chamber is obtained by inverse precomposition. -/
def transform (e : frameSymm F I) (ω : GenericWeight F I) : GenericWeight F I :=
  ⟨ω.val ∘ (e⁻¹).val, (genericComp_holds F I _ (e⁻¹).property _).2 ω.property⟩

private theorem transform_comp (e : frameSymm F I) (ω : GenericWeight F I) :
    (transform e ω).val ∘ e.val = ω.val := by
  funext i
  exact congrArg ω.val (e.val.symm_apply_apply i)

private theorem ideal_transform (e : frameSymm F I) (ω : GenericWeight F I)
    {c : σ → ℂ} (hc : ∀ i, c i ≠ 0) (hI : I.map (MonSymm.monHom e.val c) ≤ I) :
    limit (transform e ω).val I = (limit ω.val I).map (MonSymm.monHom e.val c) := by
  have h := ActionAux.limit_map_monHom e.val c hc I hI (transform e ω).val
  rw [transform_comp] at h
  exact h.symm

private theorem transform_rel (e : frameSymm F I) {ω η : GenericWeight F I}
    (h : limit ω.val I = limit η.val I) :
    limit (transform e ω).val I = limit (transform e η).val I := by
  obtain ⟨c, hc, hI⟩ := (Subgroup.mem_inf.mp e.property).1
  rw [ideal_transform e ω hc hI, ideal_transform e η hc hI, h]

/-- The WSG acts on chambers by inverse precomposition of the weights. -/
instance : MulAction (frameSymm F I) (Chamber F I) where
  smul e τ := Quotient.map (transform e) (fun _ _ h => transform_rel e h) τ
  one_smul τ := Quotient.inductionOn τ fun ω => congrArg ofWeight (Subtype.ext rfl)
  mul_smul e f τ := Quotient.inductionOn τ fun ω => congrArg ofWeight (Subtype.ext (by
    funext i
    change ω.val (((e * f)⁻¹).val i) = _
    rw [mul_inv_rev]
    rfl))

/-- The WSG action sends the chamber of a generic weight to the chamber of the transformed
weight. -/
@[simp] theorem smul_ofWeight (e : frameSymm F I) (ω : GenericWeight F I) :
    e • ofWeight ω = ofWeight (transform e ω) := rfl

/-- The WSG reindexes the frame `K`-polynomial of the initial ideal. -/
theorem kPoly_smul (e : frameSymm F I) (τ : Chamber F I) (γ : Option σ →₀ ℤ) :
    Geo.kPoly (frameWt F) (e • τ).ideal
        (ActionAux.latticeEquiv F e.val (ActionAux.comm_of_mem e.property) γ) =
      Geo.kPoly (frameWt F) τ.ideal γ := by
  refine Quotient.inductionOn τ fun ω => ?_
  obtain ⟨c, hc, hI⟩ := (Subgroup.mem_inf.mp e.property).1
  change Geo.kPoly (frameWt F) (e • ofWeight ω).ideal _ =
    Geo.kPoly (frameWt F) (ofWeight ω).ideal γ
  rw [smul_ofWeight, ideal_ofWeight, ideal_transform e ω hc hI, ideal_ofWeight]
  exact ActionAux.kPoly_map_monHom _ _ c hc _ _
    (fun m => (ActionAux.latticeEquiv_frameWt F (ActionAux.comm_of_mem e.property) m).symm) γ

/-- The frame grading is positive: the sum of twice the `c` exponent and the box exponents
is one on each coordinate. -/
theorem frameWt_positive (F : Frame σ) : Geo.IsPositiveGrading (frameWt F) := by
  let v := Finsupp.liftAddHom (fun b : Option σ => AddMonoidHom.mulLeft
    (if b = none then (2 : ℤ) else 1))
  have h (b : Option σ) : v (Finsupp.single b 1) = if b = none then 2 else 1 := by
    simp [v, Finsupp.liftAddHom_apply]
  refine ⟨v, ?_⟩
  intro m
  by_cases hm : m ∈ F.upper <;> simp [frameWt, hm, h]

omit [Fintype σ] [DecidableEq σ] in
/-- The total-degree initial ideal can be computed with any grading of the ideal
whose torus contains the scalings. -/
theorem limit_eq_initIdeal {G : Type*} (w : σ → G →₀ ℤ)
    (hw : ContainsScalings w) (hI : Geo.IsHomogeneousIdeal w I) (ω : σ → ℕ) :
    limit ω I = Geo.initIdeal w ω I := by
  obtain ⟨v, d, hd, hv⟩ := hw
  let i : ℤ →+ Unit →₀ ℤ := Finsupp.singleAddHom ()
  let m : (Unit →₀ ℤ) →+ Unit →₀ ℤ :=
    i.comp ((AddMonoidHom.mulLeft d).comp (Finsupp.applyAddHom ()))
  have hi : Function.Injective m := by
    intro a b hab
    apply Finsupp.ext
    rintro ⟨⟩
    have hab' := congrArg (fun x : Unit →₀ ℤ => x ()) hab
    simpa [m, i, mul_right_inj' hd.ne'] using hab'
  have hcomp : (fun j => m (totDeg σ j)) = fun j => (i.comp v) (w j) := by
    funext j
    simp [m, i, totDeg, hv]
  unfold limit
  rw [← StairTC.initIdeal_comp_injective (totDeg σ) m hi, hcomp,
    StairTC.initIdeal_comp w _ _ I hI]

/-- After specialization to a common grading containing the scalings, every chamber computes
the full `K`-polynomial of the original ideal. The original ideal need not be frame-homogeneous. -/
theorem kPush_frameWt_eq {G : Type*} (ζ : (Option σ →₀ ℤ) →+ (G →₀ ℤ))
    (hw : ContainsScalings (ζ ∘ frameWt F)) (hI : Geo.IsHomogeneousIdeal (ζ ∘ frameWt F) I)
    (τ : Chamber F I) :
    Geo.kPush ζ (frameWt F) τ.ideal = Geo.kPoly (ζ ∘ frameWt F) I := by
  refine Quotient.inductionOn τ fun ω => ?_
  change Geo.kPush ζ (frameWt F) (ofWeight ω).ideal = _
  rw [ideal_ofWeight, ← StairTC.kPoly_comp _ _ (frameWt_positive F)
    hw.isPositiveGrading _ ω.property.2, limit_eq_initIdeal _ hw hI]
  exact StairTC.kPoly_initIdeal _ hw.isPositiveGrading _ _

/-- The chamber action transports any expansion. No existence hypothesis is needed. -/
theorem expansion_smul (e : frameSymm F I) (τ : Chamber F I) {s : Finset σ →₀ ℤ}
    (h : IsStanleyExpansion F τ.ideal s) :
    IsStanleyExpansion F (e • τ).ideal (act e.val s) := by
  revert h
  refine Quotient.inductionOn τ fun ω h => ?_
  change IsStanleyExpansion F (limit (transform e ω).val I) _
  apply expansionComp_holds F I e.val e.property _ s (transform e ω).property
  rw [transform_comp]
  exact h

/-- Under the explicit assumption `HasStanleyExpansions`, each chamber has exactly one
Stanley expansion. Existence is assumed. Uniqueness follows from `expansionUnique_holds`
and does not require nonnegativity. -/
theorem existsUnique_expansion (h : HasStanleyExpansions F I) (τ : Chamber F I) :
    ∃! s : Finset σ →₀ ℤ, IsStanleyExpansion F τ.ideal s := by
  refine Quotient.inductionOn τ fun ω => ?_
  obtain ⟨s, _, hs⟩ := h ω.val ω.property
  exact ⟨s, hs, fun _ ht => expansionUnique_holds F _ _ _ ht hs⟩

/-- The unique Stanley expansion of the chamber's initial ideal under `HasStanleyExpansions`.
Its coefficients are unsigned multiplicities. -/
def expansion (h : HasStanleyExpansions F I) (τ : Chamber F I) : Finset σ →₀ ℤ :=
  (τ.existsUnique_expansion h).exists.choose

/-- The function selected by `Chamber.expansion` is a Stanley expansion of the chamber's
initial ideal. -/
theorem isStanleyExpansion_expansion (h : HasStanleyExpansions F I) (τ : Chamber F I) :
    IsStanleyExpansion F τ.ideal (τ.expansion h) :=
  (τ.existsUnique_expansion h).exists.choose_spec

/-- The coefficients of the unique expansion are nonnegative by `HasStanleyExpansions`. -/
theorem expansion_nonneg (h : HasStanleyExpansions F I) (τ : Chamber F I) (A : Finset σ) :
    0 ≤ τ.expansion h A := by
  refine Quotient.inductionOn τ fun ω => ?_
  obtain ⟨s, hn, hs⟩ := h ω.val ω.property
  change 0 ≤ (ofWeight ω).expansion h A
  rw [expansionUnique_holds F _ _ _ ((ofWeight ω).isStanleyExpansion_expansion h) hs]
  exact hn A

/-- Under `HasStanleyExpansions`, the expansion of the transformed chamber is the
original expansion with its transversals permuted by the WSG element. -/
theorem expansion_smul_eq (h : HasStanleyExpansions F I) (e : frameSymm F I) (τ : Chamber F I) :
    (e • τ).expansion h = act e.val (τ.expansion h) :=
  expansionUnique_holds F _ _ _ ((e • τ).isStanleyExpansion_expansion h)
    (τ.expansion_smul e (τ.isStanleyExpansion_expansion h))

end Chamber

/-- Transversals whose multiplicity is maximal. Ties are retained. -/
def maximalDiagrams (F : Frame σ) (s : Finset σ →₀ ℤ) : Set (Finset σ) :=
  {A | IsTransversal F A ∧ ∀ B, IsTransversal F B → s B ≤ s A}

/-- Every function on transversals has a maximizer, since the set of transversals is finite
and contains the set of upper coordinates. -/
theorem maximalDiagrams_nonempty (F : Frame σ) (s : Finset σ →₀ ℤ) :
    (maximalDiagrams F s).Nonempty := by
  have h : (transversals F).Nonempty :=
    ⟨F.upper, Finset.mem_filter.mpr ⟨Finset.mem_univ _, F.mem_upper⟩⟩
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image (transversals F) s h
  exact ⟨A, (Finset.mem_filter.mp hA).2,
    fun B hB => hmax B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)⟩

/-- A diagram is attracting exactly when it is the unique transversal of largest
multiplicity. A tie for the largest multiplicity excludes an attracting diagram. -/
theorem isAttracting_iff_maximalDiagrams_eq {s : Finset σ →₀ ℤ} {X : Finset σ} :
    IsAttracting F s X ↔ maximalDiagrams F s = {X} := by
  constructor
  · intro h
    ext A
    change (IsTransversal F A ∧ ∀ B, IsTransversal F B → s B ≤ s A) ↔ A = X
    constructor
    · exact fun hA => by
        by_contra hne
        exact (not_le_of_gt (h.2 A hA.1 hne)) (hA.2 X h.1)
    · intro hAX
      subst A
      refine ⟨h.1, fun B hB => ?_⟩
      by_cases hBX : B = X
      · rw [hBX]
      · exact (h.2 B hB hBX).le
  · intro h
    have hX : X ∈ maximalDiagrams F s := h ▸ Set.mem_singleton X
    refine ⟨hX.1, fun A hA hne => lt_of_le_of_ne (hX.2 A hA) ?_⟩
    intro heq
    have ha : A ∈ maximalDiagrams F s := ⟨hA, fun B hB => heq ▸ hX.2 B hB⟩
    exact hne (Set.mem_singleton_iff.mp (h ▸ ha))

/-- A permutation preserving the frame pairs sends the full set of maximizers to the
set of maximizers of the permuted coefficient function. -/
theorem maximalDiagrams_act (e : Equiv.Perm σ) (he : ∀ k, F.δ (e k) = e (F.δ k))
    (s : Finset σ →₀ ℤ) :
    maximalDiagrams F (act e s) = (fun A : Finset σ => A.map e.toEmbedding) '' maximalDiagrams F s := by
  ext A
  constructor
  · intro hA
    refine ⟨A.map e.symm.toEmbedding, ⟨isTransversal_map F e.symm (symm_comm F e he) hA.1, ?_⟩,
      map_symm_map e A⟩
    intro B hB
    rw [← act_apply e s A, ← act_apply_map e s B]
    exact hA.2 _ (isTransversal_map F e he hB)
  · rintro ⟨B, hB, rfl⟩
    refine ⟨isTransversal_map F e he hB.1, fun A hA => ?_⟩
    rw [act_apply_map, act_apply]
    exact hB.2 _ (isTransversal_map F e.symm (symm_comm F e he) hA)

/-- The set of maximal diagrams of a chamber, with the geometric existence hypothesis. -/
def Chamber.maxima (h : HasStanleyExpansions F I) (τ : Chamber F I) : Set (Finset σ) :=
  maximalDiagrams F (τ.expansion h)

/-- Under `HasStanleyExpansions`, every chamber has a maximal diagram, which need not
be unique. -/
theorem Chamber.maxima_nonempty (h : HasStanleyExpansions F I) (τ : Chamber F I) :
    (τ.maxima h).Nonempty :=
  maximalDiagrams_nonempty F _

/-- Under `HasStanleyExpansions`, the WSG sends the set of maximal diagrams of a chamber
to that of the transformed chamber, whether or not the maximum is unique. -/
theorem Chamber.maxima_smul (h : HasStanleyExpansions F I) (e : frameSymm F I) (τ : Chamber F I) :
    (e • τ).maxima h = (fun A : Finset σ => A.map e.val.toEmbedding) '' τ.maxima h := by
  rw [maxima, expansion_smul_eq]
  exact maximalDiagrams_act e.val (comm_of_mem_frameSymm e.property) _

end

end UnionCorr.FrameSums
