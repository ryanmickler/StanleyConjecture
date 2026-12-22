import StanleyConj.MacdonaldFlowPhysicalBalance

/-!
# Rank of the linearized commutator by joint weight

For §4 of `notes/geometric_symmetries/component_twists/equivariant_polytope_sum.md`
(19 December 2026), pair a commutator equation with a matrix by trace.
The transpose kernel is detected by the simultaneous centralizer.
-/

noncomputable section
open Finset Geo UnionCorr UnionCorr.Window YoungDiagram
open MacdonaldFlow.Cone MacdonaldFlow.Cone.Generators

namespace MacdonaldFlow.Component
open Classical

variable {ν lam : YoungDiagram}
local notation "CellS" => Skew ν lam
local notation "Mat" => Matrix CellS CellS ℂ

/-- Joint character lattice of the component grading. -/
abbrev JointWt (ν lam : YoungDiagram) := (TBasis ⊕ Gap ν lam) →₀ ℤ

/-- Matrix slots are indexed by target and source, in that order. -/
def slot (d : Weight) (p : CellS × CellS) : JointWt ν lam :=
  joint (d + cellWt p.2.val - cellWt p.1.val,labels ν lam (index p.2) - labels ν lam (index p.1))

/-- Entry coordinates at a fixed joint weight. -/
abbrev Block (d : Weight) (w : JointWt ν lam) :=
  {p : CellS × CellS // slot d p = w} → ℂ

/-- Fill the complementary entries with zeros. -/
def place (d : Weight) (w : JointWt ν lam) : Block d w →ₗ[ℂ] Mat where
  toFun x := Matrix.of fun i j => if h : slot d (i,j) = w then x ⟨(i,j),h⟩ else 0
  map_add' x y := by ext i j; simp only [Matrix.of_apply,Matrix.add_apply]; split <;> simp
  map_smul' c x := by ext i j; simp only [Matrix.of_apply,RingHom.id_apply,Matrix.smul_apply]; split <;> simp

/-- A matrix in a block determines its entries uniquely. -/
theorem place_injective (d : Weight) (w : JointWt ν lam) : Function.Injective (place d w) := by
  intro x y he
  funext p
  obtain ⟨⟨i,j⟩,h⟩ := p
  simpa [place,h] using congrArg (fun M : Mat => M i j) he

/-- The dimension of a coordinate fibre is the multiplicity of the weight. -/
theorem fibre_dim {σ G : Type} [Fintype σ] [DecidableEq G] (z : σ → G) (w : G) :
    Module.finrank ℂ ({i // z i = w} → ℂ) = (univ.val.map z).count w := by
  rw [Module.finrank_pi,Fintype.card_subtype,card,filter_val,Multiset.count_map]
  simp only [eq_comm]

/-- Matrix blocks have the multiplicities of their labelled character. -/
theorem block_dim (d : Weight) (w : JointWt ν lam) :
    Module.finrank ℂ (Block d w) =
      ((matrixLabels (labels ν lam) d).map joint).count w := by
  rw [fibre_dim,matrixLabels,Multiset.map_map]
  exact congrArg (Multiset.count w) (map_slots (Equiv.prodComm _ _) _ _ (fun _ => rfl))

/-- Matrix units of the specified weight are available for trace tests. -/
theorem place_single {d : Weight} {w : JointWt ν lam} {i j : CellS}
    (h : slot d (i,j) = w) : ∃ x, place d w x = Matrix.single i j 1 := by
  refine ⟨fun p => if p.val = (i,j) then 1 else 0,?_⟩
  ext u v
  by_cases e : (u,v) = (i,j)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simp [place,h,Matrix.single]
  simp only [Prod.mk.injEq] at e
  have e' : ¬(i = u ∧ j = v) := fun h => e ⟨h.1.symm,h.2.symm⟩
  simp [place,Matrix.single,e,e']

/-- A skew shift preserves the component label. -/
theorem shift_label {i j : CellS} {r : Dir} (h : i.val = step r j.val) :
    labels ν lam (index i) = labels ν lam (index j) := by
  cases r with
  | x => exact labels_row i j (by rw [h]; rfl)
  | y =>
    have he : index i = index j := by
      apply (column ν lam).injective
      rw [column_index,column_index,h]; rfl
    rw [he]

/-- Outside the complementary weight both products in the adjoint vanish. -/
theorem adjoint_zero (r : Dir) (d : Weight) (hd : d + dirWt r = wt2 1 1)
    {w : JointWt ν lam} (z : Block (wt2 1 1) w) (i j : CellS)
    (h : slot d (i,j) ≠ w) :
    let M := (place _ w z).transpose
    let B := skewMat ν lam r
    (M * B) j i = (B * M) j i := by
  intro M B
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  have hl : M j k * B k i = 0 := by
    by_cases e : k.val = step r i.val
    · have he : slot (wt2 1 1) (k,j) = slot d (i,j) := by
        simp only [slot,e,WGA.Onto.cellWt_step,shift_label e,← hd]
        congr 2
        abel
      simp [M,place,he,h]
    simp [B,skewMat,e]
  rw [hl]
  by_cases e : j.val = step r k.val
  · have he : slot (wt2 1 1) (i,k) = slot d (i,j) := by
      simp only [slot,e,WGA.Onto.cellWt_step,shift_label e,← hd]
      congr 2
      abel
    simp [M,place,he,h]
  simp [B,skewMat,e]

/-- Variations of the two matrices at a joint weight. -/
abbrev PairBlock (w : JointWt ν lam) := Block (dirWt .x) w × Block (dirWt .y) w

/-- Linear part of XY − YX at the monomial point. -/
def differential (w : JointWt ν lam) : PairBlock w →ₗ[ℂ] Mat where
  toFun p := place _ w p.1 * skewMat ν lam .y + skewMat ν lam .x * place _ w p.2 -
    (place _ w p.2 * skewMat ν lam .x + skewMat ν lam .y * place _ w p.1)
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,Matrix.add_mul,Matrix.mul_add]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,Matrix.smul_mul,Matrix.mul_smul,
      smul_add,smul_sub,RingHom.id_apply]

/-- Trace pairing with the transpose of an equation coefficient matrix. -/
def pairing (w : JointWt ν lam) : Block (wt2 1 1) w →ₗ[ℂ] Module.Dual ℂ Mat where
  toFun z :=
    { toFun := fun B => Matrix.trace ((place _ w z).transpose * B)
      map_add' := by intros; rw [Matrix.mul_add,Matrix.trace_add]
      map_smul' := by intros; rw [Matrix.mul_smul,Matrix.trace_smul]; rfl }
  map_add' := by intros; ext1; simp [Matrix.add_mul]
  map_smul' := by intros; ext1; simp

/-- The adjoint kernel commutes with both shifts. Matrix units test the
complementary entries and the remaining ones vanish by weight. -/
theorem adjoint_commutes {w : JointWt ν lam} (z : Block (wt2 1 1) w)
    (hz : ∀ p, pairing w z (differential w p) = 0) (r : Dir) :
    let M := (place _ w z).transpose
    M * skewMat ν lam r = skewMat ν lam r * M := by
  intro M
  ext j i
  cases r with
  | y =>
    have hd : dirWt .x + dirWt .y = wt2 1 1 := by ext b; cases b <;> simp [dirWt,wt2]
    by_cases h : slot (dirWt .x) (i,j) = w
    · obtain ⟨x,hx⟩ := place_single h
      have he := hz (x,0)
      change Matrix.trace (M * (differential w (x,0))) = 0 at he
      simp only [differential,LinearMap.coe_mk,AddHom.coe_mk,hx,map_zero,
        Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,Matrix.mul_sub,Matrix.trace_sub,
        sub_eq_zero] at he
      rw [← Matrix.mul_assoc,Matrix.trace_mul_cycle,← Matrix.mul_assoc] at he
      simpa [Matrix.trace_mul_single] using he.symm
    exact adjoint_zero _ _ hd z i j h
  | x =>
    have hd : dirWt .y + dirWt .x = wt2 1 1 := by ext b; cases b <;> simp [dirWt,wt2]
    by_cases h : slot (dirWt .y) (i,j) = w
    · obtain ⟨y,hy⟩ := place_single h
      have he := hz (0,y)
      change Matrix.trace (M * (differential w (0,y))) = 0 at he
      simp only [differential,LinearMap.coe_mk,AddHom.coe_mk,hy,map_zero,
        Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,Matrix.mul_sub,Matrix.trace_sub,
        sub_eq_zero] at he
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc M (Matrix.single _ _ _),
        Matrix.trace_mul_cycle M (Matrix.single _ _ _)] at he
      simpa [Matrix.trace_mul_single] using he
    exact adjoint_zero _ _ hd z i j h


/-- The twisted dual label determines the original character. -/
theorem dual_joint_injective {ι : Type} [Fintype ι] :
    Function.Injective (joint ∘ areaDual (ι := ι)) := by
  intro v u h
  apply Prod.ext
  · have he : addDeg (wt2 1 1 - v.1) = addDeg (wt2 1 1 - u.1) := by
      ext b
      exact DFunLike.congr_fun h (.inl b)
    simpa [addDeg] using he
  · exact neg_injective (show -v.2 = -u.2 from funext fun b => DFunLike.congr_fun h (.inr b))

/-- The transpose of an equation slot has the dual centralizer weight. -/
theorem slot_dual (i j : CellS) :
    slot (wt2 1 1) (i,j) = joint (areaDual (entry (labels ν lam) i j)) := by
  simp only [slot,areaDual,entry,neg_sub]
  congr 2
  abel

/-- Multiplicity bound for the kernel of the trace adjoint. -/
theorem adjoint_bound (w : JointWt ν lam) :
    Module.finrank ℂ (LinearMap.ker ((differential w).dualMap.comp (pairing w))) ≤
    (((centralizer ν lam (labels ν lam)).map areaDual).map joint).count w := by
  by_cases hw : ∃ v : Label (Gap ν lam), (joint ∘ areaDual) v = w
  · obtain ⟨v,rfl⟩ := hw
    let d := (joint ∘ areaDual) v
    let K := LinearMap.ker ((differential d).dualMap.comp (pairing d))
    let l : K →ₗ[ℂ] commuting ν lam (labels ν lam) v :=
      { toFun := fun z => ⟨(place _ d z.val).transpose,by
          refine ⟨adjoint_commutes z.val (fun p => DFunLike.congr_fun z.property p),?_⟩
          intro i j h
          have he : slot (wt2 1 1) (i,j) ≠ d := by
            rw [slot_dual]
            exact fun e => h (dual_joint_injective e)
          simp [place,he]⟩
        map_add' := by intros; apply Subtype.ext; simp
        map_smul' := by intros; apply Subtype.ext; simp }
    have hi : Function.Injective l := by
      intro x y h
      exact Subtype.ext (place_injective _ d (Matrix.transpose_injective
        (congrArg Subtype.val h)))
    let _ : DecidableEq (Gap ν lam → ℤ) := Classical.decEq _
    rw [Multiset.map_map,Multiset.count_map_eq_count' _ _ dual_joint_injective,count_centralizer]
    exact LinearMap.finrank_le_finrank_of_injective hi
  · have hz : Module.finrank ℂ (Block (wt2 1 1) w) = 0 := by
      rw [fibre_dim,Multiset.count_eq_zero]
      intro h
      obtain ⟨⟨i,j⟩,_,he⟩ := Multiset.mem_map.mp h
      exact hw ⟨_,(slot_dual i j).symm.trans he⟩
    exact (Submodule.finrank_le _).trans (hz.trans_le (Nat.zero_le _))

/-- Rank-nullity gives the bound on the weight space of solutions of
the linearized commutator, with the simultaneous centralizer correction. -/
theorem differential_bound (w : JointWt ν lam) :
    Module.finrank ℂ (LinearMap.ker (differential w)) +
      Module.finrank ℂ (Block (wt2 1 1) w) ≤
    Module.finrank ℂ (PairBlock w) +
      (((centralizer ν lam (labels ν lam)).map areaDual).map joint).count w := by
  have h := adjoint_bound w
  have h₁ := (differential w).finrank_range_add_finrank_ker
  have h₂ := ((differential w).dualMap.comp (pairing w)).finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_mono
    (LinearMap.range_comp_le_range (pairing w) (differential w).dualMap)
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range] at h₃
  omega

end MacdonaldFlow.Component
