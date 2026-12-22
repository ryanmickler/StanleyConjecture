import StanleyConj.MacdonaldFlowCommutatorRank

/-!
# Tangent directions for the selected generators

For the coordinate section in §4 of
`notes/geometric_symmetries/component_twists/equivariant_polytope_sum.md`
(19 December 2026), combine the dual linear functionals of the section
with the free translations, then project to one joint character.
-/

noncomputable section
open Finset Geo UnionCorr UnionCorr.Window UnionCorr.StairTC MvPolynomial
open MacdonaldFlow.Cone.Generators UnionCorr.ConeCoords

namespace MacdonaldFlow.Component
open Classical

variable {τ σ : Type} [Fintype τ] [DecidableEq τ] {J : Ideal (MvPolynomial τ ℂ)}
    {T S : Finset τ}

/-- A functional on linear forms that vanishes on the linear equations. -/
def Kills (J : Ideal (MvPolynomial τ ℂ)) (l : MvPolynomial τ ℂ →ₗ[ℂ] ℂ) : Prop :=
  ∀ f ∈ J, f.IsHomogeneous 1 → l f = 0

/-- Translations give coefficient functionals on the free variables. -/
theorem free_reads (free : FreeSection J T) (hp : J ≠ ⊤) (t : T) :
    ∃ l, Kills J l ∧ ∀ s : T, l (X s.val) = if t = s then 1 else 0 := by
  obtain ⟨u,hu,he⟩ := free
  let l : MvPolynomial τ ℂ →ₗ[ℂ] ℂ :=
    ∑ i, u t i • ((LinearMap.proj i).comp coeffVecₗ)
  refine ⟨l,?_,?_⟩
  · intro f hf h1
    have h := hu t f hf
    have hC : C (l f) ∈ J := by
      simpa only [l,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
        LinearMap.proj_apply,smul_eq_mul,map_sum,map_mul,Lineality.dirDeriv,
        pderiv_of_isHomogeneous_one h1,smul_eq_C_mul,coeffVecₗ,coeffVec,
        LinearMap.coe_mk,AddHom.coe_mk] using h
    by_contra hn
    exact hp (Ideal.eq_top_of_isUnit_mem _ hC ((isUnit_iff_ne_zero.mpr hn).map C))
  · intro s
    have hx : coeffVecₗ (X s.val) = Pi.single s.val 1 := by
      rw [← WtCoords.linForm_single s.val]; exact funext (WtCoords.coeff_linForm _)
    simp [l,LinearMap.sum_apply,hx,Pi.single_apply,he]

/-- The selected and free coordinates together have independent linear classes. -/
theorem combined_reads (free : FreeSection J T)
    (hp : J ⊔ Ideal.span (Set.range fun j : T => X j.val) ≠ ⊤)
    (hs : ∀ j : S, ∃ l, Kills (J ⊔ Ideal.span (Set.range fun t : T => X t.val)) l ∧
      ∀ k : S, l (X k.val) = if j = k then 1 else 0) :
    let v := Sum.elim (fun t : T => t.val) (fun s : S => s.val)
    ∀ i, ∃ l, Kills J l ∧ ∀ j, l (X (v j)) = if i = j then 1 else 0 := by
  intro v
  choose a ha hb using hs
  have hz (s : S) (t : T) : a s (X t.val) = 0 :=
    ha s _ (Ideal.mem_sup_right (Ideal.subset_span ⟨t,rfl⟩)) (isHomogeneous_X _ _)
  rintro (t|s)
  · obtain ⟨b,hb',ht⟩ := free_reads free (fun h => hp (by rw [h,top_sup_eq])) t
    refine ⟨b - ∑ s : S, b (X s.val) • a s,?_,?_⟩
    · intro f hf h1
      simp [LinearMap.sum_apply,hb' _ hf h1,fun s => ha s _ (Ideal.mem_sup_left hf) h1]
    · rintro (t'|s) <;> simp [v,LinearMap.sum_apply,hz,ht,hb]
  · refine ⟨a s,fun f hf h1 => ha s f (Ideal.mem_sup_left hf) h1,?_⟩
    rintro (t|s') <;> simp [v,hz,hb]

omit [Fintype τ] [DecidableEq τ] in
/-- Projection to the chosen character preserves vanishing on homogeneous ideals. -/
theorem project_reads {G : Type} (z : τ → G →₀ ℤ) (hj : IsHomogeneousIdeal z J)
    (l : MvPolynomial τ ℂ →ₗ[ℂ] ℂ) (hl : Kills J l) (w : G →₀ ℤ) :
    ∃ k, Kills J k ∧ ∀ i, k (X i) = if z i = w then l (X i) else 0 := by
  refine ⟨l.comp (weightedHomogeneousComponent z w),?_,?_⟩
  · intro f hf h1
    apply hl _ (hj _ hf w)
    intro m hm
    apply h1
    rw [coeff_weightedHomogeneousComponent] at hm
    split at hm
    · exact hm
    · exact False.elim (hm rfl)
  · intro i
    rw [LinearMap.comp_apply]
    rw [weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_X ℂ z i)]
    simp [eq_comm,apply_ite l]

omit [Fintype τ] [DecidableEq τ] in
/-- Dual coordinate tests give the multiplicity bound in a finite space of directions. -/
theorem reads_bound {E G : Type} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
    [Fintype σ] [DecidableEq σ] [DecidableEq G] (v : σ → τ) (z : τ → G →₀ ℤ) (w : G →₀ ℤ)
    (hj : IsHomogeneousIdeal z J)
    (hr : ∀ i, ∃ l, Kills J l ∧ ∀ j, l (X (v j)) = if i = j then 1 else 0)
    (π : E →ₗ[ℂ] (τ → ℂ))
    (lift : ∀ l, Kills J l → (∀ i, z i ≠ w → l (X i) = 0) → ∃ x, π x = fun i => l (X i)) :
    (univ.val.map (z ∘ v)).count w ≤ Module.finrank ℂ E := by
  rw [← fibre_dim,Module.finrank_pi]
  let I := {i // (z ∘ v) i = w}
  have aux (i : I) : ∃ x, ∀ j : I, π x (v j.val) = if i = j then 1 else 0 := by
    obtain ⟨l,hl,he⟩ := hr i.val
    obtain ⟨k,hk,hp⟩ := project_reads z hj l hl w
    obtain ⟨x,hx⟩ := lift k hk (fun a ha => by rw [hp]; simp [ha])
    refine ⟨x, fun j => ?_⟩
    have hj' : z (v j.val) = w := j.property
    simp only [hx,hp,hj',he,↓reduceIte]
    split <;> split <;> grind
  choose x hx using aux
  have hi : LinearIndependent ℂ x := by
    rw [Fintype.linearIndependent_iff]
    intro c h i
    have e := congrArg (fun p => π p (v i.val)) h
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,hx,map_zero,Pi.zero_apply] at e
    rw [sum_eq_single i] at e
    · simpa using e
    · intro j _ hji; simp [hji]
    · simp
  exact hi.fintype_card_le_finrank


open WGA

variable {μ ν lam : YoungDiagram}

/-- A functional on the extended cone gives a tangent direction of the window graph. -/
theorem graph_direction (l : MvPolynomial (WindowVars μ ν lam) ℂ →ₗ[ℂ] ℂ)
    (hl : Kills ((tangentConeIdeal (Aideal ν μ lam)).map (rename Sum.inl)) l) :
    ∀ f ∈ Aideal ν μ lam, lin1 (fun i => l (X (.inl i))) f = 0 := by
  intro f hf
  have he := hl _ (Ideal.mem_map_of_mem (rename Sum.inl) (first_mem hf))
    (homogeneousComponent_isHomogeneous 1 f).rename_isHomogeneous
  rw [← he,lin1,LinCone.eq_sum_of_isHomogeneous_one (homogeneousComponent_isHomogeneous 1 f)]
  simp only [map_sum,map_mul,eval_C,eval_X,rename_C,rename_X]
  simp only [← smul_eq_C_mul,map_smul,smul_eq_mul]

/-- Differentiate XY = YX without imposing a vanishing vertical variation. -/
theorem graph_commutator {x : ACoord ν μ lam → ℂ}
    (h : ∀ f ∈ Aideal ν μ lam, lin1 x f = 0) :
    variation x .x * skewMat ν lam .y + skewMat ν lam .x * variation x .y =
    variation x .y * skewMat ν lam .x + skewMat ν lam .y * variation x .x := by
  let A := generic ν μ lam .x
  let B := generic ν μ lam .y
  have he : (A*B).map (lin1 x) = (B*A).map (lin1 x) := by
    ext i j
    have hf : (A*B) i j - (B*A) i j ∈ Aideal ν μ lam := by
      intro z hz
      rw [aeval_eq_eval,map_sub,sub_eq_zero]
      change ((A*B).map (eval z)) i j = ((B*A).map (eval z)) i j
      rw [Matrix.map_mul,Matrix.map_mul]
      simp only [A,B,eval_generic,hz.1]
    exact sub_eq_zero.mp ((lin1_sub x _ _).symm.trans (h _ hf))
  rw [add_comm,add_comm (variation x .y * _)]
  simpa only [A,B,linear_product,constant_generic,linear_generic] using he

/-- The chart part has trivial component weight. -/
def chartBlock (μ : YoungDiagram) (w : JointWt ν lam) : Submodule ℂ (ChartVar μ → ℂ) :=
  if trivialWeight (Gap ν lam) (plane w) = w then
    chartPiece μ (plane w - Finsupp.single .deg 1) else ⊥

/-- Chart directions use at most the tangent multiplicities of μ. -/
theorem chart_bound (μ : YoungDiagram) (w : JointWt ν lam) :
    Module.finrank ℂ (chartBlock μ w) ≤
      ((tangentWts μ).map (trivialWeight (Gap ν lam) ∘ addDeg)).count w := by
  unfold chartBlock
  by_cases h : trivialWeight (Gap ν lam) (plane w) = w
  · rw [ite_eq_left h]
    let f := trivialWeight (Gap ν lam) ∘ addDeg
    have hi : Function.Injective f := by
      intro a b he
      have eq : addDeg a = addDeg b := by ext i; exact DFunLike.congr_fun he (.inl i)
      exact add_right_cancel eq
    have he : f (plane w - Finsupp.single .deg 1) = w := by
      simp only [f,Function.comp_apply,addDeg,sub_add_cancel,h]
    rw [chartPiece_dim]
    exact le_of_eq ((Multiset.count_map_eq_count' f _ hi _).symm.trans (by rw [he]))
  · rw [ite_eq_right h,finrank_bot]; exact Nat.zero_le _

/-- An individual graph tangent vector of weight w restricts to the chart block. -/
theorem chart_mem {x : ACoord ν μ lam → ℂ} (w : JointWt ν lam)
    (h : ∀ f ∈ Aideal ν μ lam, lin1 x f = 0)
    (hs : ∀ i, frameWeight μ ν lam i ≠ w → x i = 0) :
    x ∘ Sum.inr ∈ chartBlock μ w := by
  unfold chartBlock
  have eq (i) (he : frameWeight μ ν lam (.inr i) = w) :
      chartWt μ i = plane w - Finsupp.single .deg 1 ∧
        trivialWeight (Gap ν lam) (plane w) = w := by
    rw [← he,plane_frameWeight]
    exact ⟨by simp [refineW,wA],rfl⟩
  split
  · exact ⟨chart_tangent h,fun i hi => hs (.inr i) (fun e => hi (eq i e).1)⟩
  next hn =>
    rw [Submodule.mem_bot]
    funext i; exact hs (.inr i) (fun e => hn (eq i e).2)


variable (L : Fin (2 * ν.size + μ.size) → Weight) (w : JointWt ν lam)

/-- The smooth coordinate weights in the window product. -/
abbrev smoothJoint (L : Fin (2 * ν.size + μ.size) → Weight) :=
  trivialWeight (Gap ν lam) ∘ refineW .deg L

/-- Solutions of the necessary linear equations in the window product. -/
abbrev Directions (μ ν lam : YoungDiagram) (L : Fin (2 * ν.size + μ.size) → Weight)
    (w : JointWt ν lam) :=
  LinearMap.ker (differential w) × chartBlock μ w × ({i // smoothJoint L i = w} → ℂ)

/-- Read a direction in the original coordinates, putting zero outside the weight. -/
def readout : Directions μ ν lam L w →ₗ[ℂ] (WindowVars μ ν lam → ℂ) where
  toFun p := Sum.elim (Sum.elim
    (fun v => match v.1 with
      | .x => place _ w p.1.val.1 v.2.1 v.2.2
      | .y => place _ w p.1.val.2 v.2.1 v.2.2) p.2.1.val)
    (fun i => if h : smoothJoint L i = w then p.2.2 ⟨i,h⟩ else 0)
  map_add' p q := by
    funext i
    rcases i with ((⟨_ | _,i,j⟩|i)|i) <;> simp
    split <;> simp
  map_smul' c p := by
    funext i
    rcases i with ((⟨_ | _,i,j⟩|i)|i) <;> simp

/-- Every homogeneous linear functional of this weight factors through
the chart tangent, commutator kernel and smooth slots. -/
theorem lift_direction (l : MvPolynomial (WindowVars μ ν lam) ℂ →ₗ[ℂ] ℂ)
    (hl : Kills ((tangentConeIdeal (Aideal ν μ lam)).map (rename Sum.inl)) l)
    (hs : ∀ i, windowWeight μ ν lam L i ≠ w → l (X i) = 0) :
    ∃ p, readout L w p = fun i => l (X i) := by
  let x : ACoord ν μ lam → ℂ := fun i => l (X (.inl i))
  have hx : ∀ i, frameWeight μ ν lam i ≠ w → x i = 0 := fun i => hs (.inl i)
  let b (r : Dir) : Block (dirWt r) w := fun t => x (.inl (r,t.val))
  have he (r : Dir) : place _ w (b r) = variation x r := by
    ext i j
    by_cases h : slot (dirWt r) (i,j) = w
    · simp [place,h,b,variation]
    · simp [place,h,variation,hx (.inl (r,i,j)) h]
  have hg := graph_direction l hl
  have hk : (b .x,b .y) ∈ LinearMap.ker (differential w) := by
    rw [LinearMap.mem_ker]
    simp only [differential,LinearMap.coe_mk,AddHom.coe_mk,he,sub_eq_zero]
    exact graph_commutator hg
  refine ⟨(⟨_,hk⟩,⟨_,chart_mem w hg hx⟩,fun t => l (X (.inr t.val))),?_⟩
  funext i
  rcases i with ((⟨r,i,j⟩|i)|i)
  · cases r <;> simp [readout,he,variation,x]
  · rfl
  · change (if h : smoothJoint L i = w then l (X (.inr i)) else 0) = _
    split
    · rfl
    next h => exact (hs (.inr i) h).symm

end MacdonaldFlow.Component
