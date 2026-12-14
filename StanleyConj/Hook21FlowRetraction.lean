import StanleyConj.Hook21FlowMatching

/-!
# The corrected differential after repeated-edge cancellation

See `notes/inprogress/macdonald_flow_polytope/hook_chain_cancellation.md`, §§2–3.
We use the direct sum of all homological degrees. The first two factors
are the upper and lower matched generators in corresponding order.
The third factor consists of the retained generators. A square-zero
linear map with the support and units of the hook matching retracts onto
this last factor. The hypotheses on the matrix and the original
differential are explicit. The statement does not construct the initial
geometric resolution.
-/

noncomputable section
namespace MacdonaldFlow.Hook

variable {R X C : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup C] [Module R C]

/-- A retraction of square-zero operators with homotopy between the
identity on the original module and inclusion after projection.
One obtains the total modules here by summing the homological degrees. -/
structure Retraction {E : Type*} [AddCommGroup E] [Module R E]
    (d : E →ₗ[R] E) (r : C →ₗ[R] C) where
  /-- Inclusion of the retained complex with the necessary upper correction. -/
  incl : C →ₗ[R] E
  /-- Projection along the upper generators and their boundaries. -/
  proj : E →ₗ[R] C
  /-- Inverse of the matched block, extended by zero. -/
  homotopy : E →ₗ[R] E
  /-- The transferred differential squares to zero. -/
  square : ∀ c, r (r c) = 0
  /-- Inclusion commutes with the differential. -/
  incl_chain : ∀ c, d (incl c) = incl (r c)
  /-- Projection commutes with the differential. -/
  proj_chain : ∀ x, proj (d x) = r (proj x)
  /-- Projection undoes inclusion. -/
  left : ∀ c, proj (incl c) = c
  /-- The difference of the identity from inclusion after projection
  is the sum of the two composites with the homotopy. -/
  contraction : ∀ x, incl (proj x) = x - d (homotopy x) - homotopy (d x)

namespace Cancellation

variable (d : X × X × C →ₗ[R] X × X × C) (g : X →ₗ[R] X)

/-- The block from the upper to the lower generators. -/
def matchedBlock : X →ₗ[R] X :=
  (LinearMap.fst R X C).comp
    ((LinearMap.snd R X (X × C)).comp (d.comp (LinearMap.inl R X (X × C))))

/-- Send the lower coordinates back to the upper copy by g. -/
def lift : X × X × C →ₗ[R] X × X × C where
  toFun x := (g x.2.1,0,0)
  map_add' := by intros; simp [Prod.mk_add_mk]
  map_smul' := by intros; simp [Prod.smul_mk]

/-- Embed the retained generators as the third summand. -/
def embed : C →ₗ[R] X × X × C where
  toFun c := (0,0,c)
  map_add' := by intros; simp [Prod.mk_add_mk]
  map_smul' := by intros; simp [Prod.smul_mk]

/-- Adjust inclusion so that its boundary has zero lower component. -/
def includeRetained : C →ₗ[R] X × X × C :=
  embed - (lift g).comp (d.comp embed)

/-- Remove the boundary lifting the lower component and read the
retained coordinates. -/
def project : X × X × C →ₗ[R] C :=
  ((LinearMap.snd R X C).comp (LinearMap.snd R X (X × C))).comp
    (LinearMap.id - d.comp (lift g))

/-- The new differential is the retained block minus the path through
the inverse of the matched block. -/
def reduced : C →ₗ[R] C :=
  ((LinearMap.snd R X C).comp (LinearMap.snd R X (X × C))).comp
    (d.comp (includeRetained d g))

/-- In coordinates the second term accounts for paths through matched
generators. Dropping it can destroy the square-zero identity. -/
theorem reduced_apply (c : C) :
    reduced d g c = (d (0,0,c)).2.2 - (d (g (d (0,0,c)).2.1,0,0)).2.2 := by
  change (d ((0,0,c) - (g (d (0,0,c)).2.1,0,0))).2.2 = _
  rw [map_sub]
  rfl

/-- A vector with no lower component and no lower component in its
boundary is determined by its retained coordinates. -/
theorem include_of_lower_zero (hl : ∀ u, g (matchedBlock d u) = u)
    (x : X × X × C) (hx : x.2.1 = 0) (hdx : (d x).2.1 = 0) :
    includeRetained d g x.2.2 = x := by
  rcases x with ⟨u,v,c⟩
  change v = 0 at hx
  subst v
  have he : d (u,0,0) + d (0,0,c) = d (u,0,c) := by rw [← map_add]; simp [Prod.mk_add_mk]
  have h : matchedBlock d u + (d (0,0,c)).2.1 = 0 :=
    (congrArg (fun z => z.2.1) he).trans hdx
  have hg := congrArg g h
  rw [map_add,hl,map_zero] at hg
  change ((0,0,c) : X × X × C) - ((g (d (0,0,c)).2.1,0,0) : X × X × C) = (u,0,c)
  simp [Prod.mk_sub_mk,eq_neg_of_add_eq_zero_left hg]

/-- If g inverts the matched block, the Schur complement is a
square-zero operator with an explicit deformation retraction. -/
def retract (hd : ∀ x, d (d x) = 0) (hl : ∀ u, g (matchedBlock d u) = u)
    (hr : ∀ v, matchedBlock d (g v) = v) :
    Retraction d (reduced d g) := by
  have hs (x) : (d (lift g x)).2.1 = x.2.1 := hr _
  have hinc (c) : (d (includeRetained d g c)).2.1 = 0 := by
    change (d (embed c - lift g (d (embed c)))).2.1 = 0
    rw [map_sub,Prod.snd_sub,Prod.fst_sub,hs,sub_self]
  have hi (c) : d (includeRetained d g c) = includeRetained d g (reduced d g c) :=
    (include_of_lower_zero d g hl _ (hinc c) (by rw [hd]; rfl)).symm
  have hp (c) : project d g (includeRetained d g c) = c := by
    simp [project,includeRetained,lift,embed]
    exact congrArg (fun z => z.2.2) (map_zero d)
  have hc (x) : includeRetained d g (project d g x) = x - d (lift g x) - lift g (d x) := by
    let y := x - d (lift g x) - lift g (d x)
    have hy : y.2.1 = 0 := by
      change x.2.1 - (d (lift g x)).2.1 - 0 = 0
      rw [hs,sub_self,sub_self]
    have hdy : (d y).2.1 = 0 := by
      unfold y
      rw [map_sub,map_sub,hd,sub_zero,Prod.snd_sub,Prod.fst_sub,hs,sub_self]
    have he : y.2.2 = project d g x := sub_zero _
    rw [← he]
    exact include_of_lower_zero d g hl y hy hdy
  have hinj : Function.Injective (includeRetained d g) := Function.LeftInverse.injective hp
  refine ⟨includeRetained d g,project d g,lift g,?_,hi,?_,hp,hc⟩
  · intro c
    apply hinj
    rw [← hi,← hi,hd,map_zero]
  · intro x
    apply hinj
    rw [← hi,hc,hc,map_sub,map_sub,hd,hd,map_zero,sub_zero,sub_zero]

end Cancellation

open Cancellation in
/-- Simultaneous cancellation for a finite family of repeated-edge pairs.
The given differential must square to zero and its upper-to-lower block
must have the deletion support and unit diagonal of the hook complex.
The resulting differential on the retained generators is `reduced`.
The conclusion includes both comparison maps and the contracting homotopy. -/
theorem Triangulation.Maximizes.matched_retraction
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {D : Triangulation n} {w : (Box n → ℤ) →+ ℝ} (hw : D.Maximizes w)
    {a : ι → Marking n} {deg : ι → ℕ} {M : Matrix ι ι R}
    (ha : ∀ i, Upper (a i)) (ht : ∀ i, D.OnFace (through (a i)))
    (hm : MatchedSupport a deg M) (hu : ∀ i, IsUnit (M i i))
    (d : (ι → R) × (ι → R) × C →ₗ[R] (ι → R) × (ι → R) × C)
    (hd : ∀ x, d (d x) = 0) (hb : matchedBlock d = Matrix.toLin' M) :
    ∃ g : (ι → R) →ₗ[R] (ι → R),
      (∀ u, g (matchedBlock d u) = u) ∧ (∀ v, matchedBlock d (g v) = v) ∧
      Nonempty (Retraction d (reduced d g)) := by
  have h : IsUnit (matchedBlock d) := by
    rw [hb,Matrix.isUnit_toLin'_iff]
    exact hw.matched_isUnit ha ht hm hu
  obtain ⟨e,he⟩ := h
  let g : (ι → R) →ₗ[R] (ι → R) := ↑e⁻¹
  have hl (u) : g (matchedBlock d u) = u := by
    rw [← he]
    exact DFunLike.congr_fun e.inv_val u
  have hr (v) : matchedBlock d (g v) = v := by
    rw [← he]
    exact DFunLike.congr_fun e.val_inv v
  exact ⟨g,hl,hr,⟨retract d g hd hl hr⟩⟩

end MacdonaldFlow.Hook
