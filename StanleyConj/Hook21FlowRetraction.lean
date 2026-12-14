import StanleyConj.Hook21FlowMatching

/-!
# The transferred differential after repeated-box cancellation

Notation is as in `Hook21FlowMatching`. Following
`notes/inprogress/macdonald_flow_polytope/hook_chain_cancellation.md`, §3, write the total
module, the direct sum over all homological degrees, as X ⊕ Y ⊕ C. Here X is spanned by the
upper matched generators, Y by their lower partners and C by the retained generators. The
module X is unrelated to the node values X of `Hook21FlowMeszaros`. Identify Y with X by the
matching, so that the total module is X × X × C in Lean. For an operator d on it and summands
S and S′, d_{S′S} denotes the component of d from S to S′; the matched block is d_{YX}.

If d² = 0 and g is a two-sided inverse of d_{YX}, then the Schur complement
    d_new := d_{CC} − d_{CX} g d_{YC}
squares to zero, and the maps
    π(x) := x_C − d_{CX} g x_Y,   ι(c) := (−g d_{YC} c, 0, c),   θ(x) := (g x_Y, 0, 0)
satisfy π ι = 1 and ι π = 1 − d θ − θ d, with ι and π commuting with the operators
(`Cancellation.retract`). `Triangulation.Maximizes.matched_retraction` combines this with
`Triangulation.Maximizes.matched_isUnit`: if the matched block is a matrix with the matched
support and unit diagonal, then the inverse g exists. The hypotheses on the matrix and on d are
explicit. Lean does not construct the resolution and does not record gradings; the note checks
that the maps respect them.

**Source.** The open-face expansion behind the matching is the lemma `thm:triexpansion` of
Mickler, *Macdonald Littlewood–Richardson coefficients via congruences*, unpublished manuscript
`hidden_structure_2/wall_factorization.tex`, version of 5 September 2026 (Git blob
`01e14a87271fab179fea2e302f5acce9b64ee76a`, commit `340f07f6`). The cancellation argument and
its proofs are ours.
-/

noncomputable section
namespace MacdonaldFlow.Hook

variable {R X C : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup C] [Module R C]

/-- Retraction data from a module E with an operator d onto a module C with an operator r: maps
ι : C → E and π : E → C that commute with the operators, and a map θ : E → E, such that r² = 0,
π ι = 1 and ι π = 1 − d θ − θ d. Gradings are not recorded; in the application E and C are
direct sums over all homological degrees. -/
structure Retraction {E : Type*} [AddCommGroup E] [Module R E]
    (d : E →ₗ[R] E) (r : C →ₗ[R] C) where
  /-- The inclusion ι : C → E. -/
  incl : C →ₗ[R] E
  /-- The projection π : E → C. -/
  proj : E →ₗ[R] C
  /-- The homotopy θ : E → E. -/
  homotopy : E →ₗ[R] E
  /-- The operator r on C squares to zero. -/
  square : ∀ c, r (r c) = 0
  /-- The inclusion commutes with the operators: d ι = ι r. -/
  incl_chain : ∀ c, d (incl c) = incl (r c)
  /-- The projection commutes with the operators: π d = r π. -/
  proj_chain : ∀ x, proj (d x) = r (proj x)
  /-- The projection is a left inverse of the inclusion: π ι = 1. -/
  left : ∀ c, proj (incl c) = c
  /-- The composite ι π differs from the identity by the homotopy: ι π = 1 − d θ − θ d. -/
  contraction : ∀ x, incl (proj x) = x - d (homotopy x) - homotopy (d x)

namespace Cancellation

variable (d : X × X × C →ₗ[R] X × X × C) (g : X →ₗ[R] X)

/-- The matched block d_{YX}: the component of d from the upper summand X to the lower summand
Y = X. -/
def matchedBlock : X →ₗ[R] X :=
  (LinearMap.fst R X C).comp
    ((LinearMap.snd R X (X × C)).comp (d.comp (LinearMap.inl R X (X × C))))

/-- The homotopy θ(x) := (g x_Y, 0, 0), which sends the lower component of x to the upper
summand by g. -/
def lift : X × X × C →ₗ[R] X × X × C where
  toFun x := (g x.2.1,0,0)
  map_add' := by intros; simp [Prod.mk_add_mk]
  map_smul' := by intros; simp [Prod.smul_mk]

/-- The inclusion c ↦ (0, 0, c) of the retained summand. -/
def embed : C →ₗ[R] X × X × C where
  toFun c := (0,0,c)
  map_add' := by intros; simp [Prod.mk_add_mk]
  map_smul' := by intros; simp [Prod.smul_mk]

/-- The inclusion ι(c) := (0, 0, c) − θ(d(0, 0, c)) = (−g d_{YC} c, 0, c). When g is a right
inverse of d_{YX}, the lower component of d(ι(c)) is zero. -/
def includeRetained : C →ₗ[R] X × X × C :=
  embed - (lift g).comp (d.comp embed)

/-- The projection π(x) := (x − d(θ(x)))_C = x_C − d_{CX} g x_Y. -/
def project : X × X × C →ₗ[R] C :=
  ((LinearMap.snd R X C).comp (LinearMap.snd R X (X × C))).comp
    (LinearMap.id - d.comp (lift g))

/-- The transferred operator d_new(c) := (d(ι(c)))_C = d_{CC} c − d_{CX} g d_{YC} c on C. -/
def reduced : C →ₗ[R] C :=
  ((LinearMap.snd R X C).comp (LinearMap.snd R X (X × C))).comp
    (d.comp (includeRetained d g))

/-- In coordinates, d_new(c) = (d(0, 0, c))_C − (d(g (d(0, 0, c))_Y, 0, 0))_C. The second term
is the contribution of paths through the matched generators. The note, §5, gives an example at
n = 3 in which the operator without this term does not square to zero. -/
theorem reduced_apply (c : C) :
    reduced d g c = (d (0,0,c)).2.2 - (d (g (d (0,0,c)).2.1,0,0)).2.2 := by
  change (d ((0,0,c) - (g (d (0,0,c)).2.1,0,0))).2.2 = _
  rw [map_sub]
  rfl

/-- Assume g d_{YX} = 1. If x and d(x) both have zero lower component, then x = ι(x_C). -/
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

/-- Assume d² = 0 and that g is a two-sided inverse of d_{YX}. Then ι, π and θ are retraction
data from the total module with d onto C with the Schur complement d_new; in particular
d_new² = 0. -/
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
/-- Simultaneous cancellation for a finite family of repeated-box pairs. Let w be maximizing for
D, let a(i), for i in a finite index set I (the Lean type ι), be upper members whose through
tables are on faces of D, and let M be a matrix over R with the matched support and unit
diagonal. Let d be an operator on Rᴵ × Rᴵ × C with d² = 0 whose matched block d_{YX} is M. Then
d_{YX} has a two-sided inverse g, and ι, π and θ are retraction data from Rᴵ × Rᴵ × C with d
onto C with d_new = d_{CC} − d_{CX} g d_{YC}. -/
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
