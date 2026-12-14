import StanleyConj.Hook21FlowStaircase

/-!
# Dimensions and feasible directions at zero

Mickler, *Macdonald Littlewood-Richardson coefficients via congruences*,
`hidden_structure_2/wall_factorization.tex`, blob
`01e14a87271fab179fea2e302f5acce9b64ee76a`, `eq:cone` and the sentence
following it. We prove the cone dimension and identify its place in
the polyhedral tangent cone of the full bounded flow model. This cone
of directions concerns the polytope, separately from the scheme TC_T.
-/

noncomputable section
open Finset Module EnumerativeCombinatorics

namespace MacdonaldFlow.Hook

variable {n : ℕ}

/-- The full real polytope written in the coordinates (P,m) of the
direct table and the pair of through margins. -/
def region (n : ℕ) : Set ((Box n → ℝ) × Pair n ℝ) :=
  {p | assemble p.1 p.2 ∈ polytope n 1 1}

/-- Scaling every edge scales every margin by the same amount. -/
theorem boundary_smul (a : ℝ) (T : Box n → ℝ) :
    boundary (a • T) = a • boundary T := by
  ext <;> simp [boundary,Finset.mul_sum]

/-- A pair of margins in Mickler's cone is exactly a nonnegative
combination of the rays pᵢⱼ, with the table giving the coefficients. -/
theorem mickler2026_cone_eq_image (n : ℕ) :
    {m : Pair n ℝ | InCone m} = boundary '' {T : Box n → ℝ | 0 ≤ T} := by
  ext m
  exact ⟨fun hm => ⟨overlap m,(overlap_spec m hm).1,(overlap_spec m hm).2.2⟩,
    by rintro ⟨T,hT,rfl⟩; exact boundary_inCone hT⟩

/-- Every direction in the product of the nonnegative orthant and
Mickler's cone reaches the bounded polytope after positive rescaling.
The return table can be taken to be the scaled sum P + overlap(m).
Conversely every ray meeting the polytope belongs to this product. -/
theorem feasible_direction (P : Box n → ℝ) (m : Pair n ℝ) :
    (∃ t : ℝ, 0 < t ∧ t • (P,m) ∈ region n) ↔ 0 ≤ P ∧ InCone m := by
  simp only [region,Set.mem_ofPred_eq,Prod.smul_fst,Prod.smul_snd,mem_polytope_assemble]
  constructor
  · rintro ⟨t,ht,⟨hp,_⟩,⟨hr,hc,he⟩,_⟩
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,← mul_sum] at he
    exact ⟨fun e => nonneg_of_mul_nonneg_right (hp e) ht,
      fun i => nonneg_of_mul_nonneg_right (hr i) ht,
      fun j => nonneg_of_mul_nonneg_right (hc j) ht,mul_left_cancel₀ ht.ne' he⟩
  · rintro ⟨hp,hm⟩
    obtain ⟨T,ht,rfl⟩ := (show m ∈ boundary '' {T : Box n → ℝ | 0 ≤ T} by rw [← mickler2026_cone_eq_image]; exact hm)
    let c := 1 + ∑ e, (P + T) e
    have hu : 0 ≤ P + T := add_nonneg hp ht
    have hc : 0 < c := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun e _ => hu e)
    have hb (e : Box n) : (P + T) e ≤ c :=
      (single_le_sum (fun f _ => hu f) (mem_univ e)).trans (le_add_of_nonneg_left zero_le_one)
    refine ⟨c⁻¹,inv_pos.mpr hc,⟨fun e => mul_nonneg (inv_pos.mpr hc).le (hp e),
      fun e => (inv_mul_le_iff₀ hc).mpr ?_⟩,?_,c⁻¹ • (P + T),
      ⟨fun e => mul_nonneg (inv_pos.mpr hc).le (hu e),fun e => (inv_mul_le_iff₀ hc).mpr ?_⟩,?_⟩
    · rw [mul_one]
      exact (le_add_of_nonneg_right (ht e)).trans (hb e)
    · rw [← boundary_smul]
      exact boundary_inCone fun e => mul_nonneg (inv_pos.mpr hc).le (ht e)
    · rw [mul_one]
      exact hb e
    · rw [boundary_smul,boundary_add,smul_add,boundary_smul]

/-- Difference of the two total margins, the single linear relation. -/
def imbalance (n : ℕ) : Pair n ℝ →ₗ[ℝ] ℝ where
  toFun m := (∑ i, m.1 i) - ∑ i, m.2 i
  map_add' := by intros; simp [sum_add_distrib]; ring
  map_smul' := by intros; simp [mul_sum,mul_sub]

/-- A constant large enough to translate any finite vector into its
nonnegative orthant. -/
private theorem shift {ι : Type} [Fintype ι] (v : ι → ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i, 0 ≤ v i + c := by
  refine ⟨∑ i, |v i|,sum_nonneg (fun _ _ => abs_nonneg _),fun i => ?_⟩
  have h := single_le_sum (f := fun j => |v j|) (fun _ _ => abs_nonneg _) (mem_univ i)
  linarith [neg_le_abs (v i)]

/-- The cone spans the entire balance hyperplane. A common positive shift
preserves the balance relation. -/
theorem span_cone (n : ℕ) :
    Submodule.span ℝ {m : Pair n ℝ | InCone m} = LinearMap.ker (imbalance n) := by
  apply le_antisymm
  · exact Submodule.span_le.mpr fun m hm => LinearMap.mem_ker.mpr (sub_eq_zero.mpr hm.2.2)
  intro m hm
  obtain ⟨a,ha,hr⟩ := shift m.1
  obtain ⟨b,hb,hc⟩ := shift m.2
  let v : Pair n ℝ := (fun _ => a+b,fun _ => a+b)
  have hv : InCone v := ⟨fun _ => add_nonneg ha hb,fun _ => add_nonneg ha hb,rfl⟩
  have he : ∑ i, m.1 i = ∑ i, m.2 i := sub_eq_zero.mp (LinearMap.mem_ker.mp hm)
  have hu : InCone (m+v) := by
    simp only [InCone,v,Prod.fst_add,Prod.snd_add,Pi.add_apply,sum_add_distrib,he]
    exact ⟨fun i => by linarith [hr i],fun i => by linarith [hc i],trivial⟩
  rw [← add_sub_cancel_right m v]
  exact Submodule.sub_mem _ (Submodule.subset_span hu) (Submodule.subset_span hv)

/-- Mickler, `eq:cone`. For n positive the dimension of ∇ₙ is 2n−1. -/
theorem mickler2026_cone_dimension (hn : 0 < n) :
    finrank ℝ (Submodule.span ℝ {m : Pair n ℝ | InCone m}) = 2*n - 1 := by
  have h : LinearMap.range (imbalance n) = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    exact ⟨(Pi.single ⟨0,hn⟩ x,0),by simp [imbalance,Pi.single_apply]⟩
  have he := (imbalance n).finrank_range_add_finrank_ker
  rw [h,finrank_top,finrank_self,finrank_prod,finrank_pi,Fintype.card_fin] at he
  rw [span_cone]
  omega

/-- The span of the bounded flow polytope in hook coordinates is the
direct table space times the span of the through cone. The origin is
in the region, so this is also the direction of its affine span. -/
theorem span_region (n : ℕ) :
    Submodule.span ℝ (region n) =
      (⊤ : Submodule ℝ (Box n → ℝ)).prod (Submodule.span ℝ {m : Pair n ℝ | InCone m}) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro ⟨P,m⟩ h
    exact ⟨Submodule.mem_top,Submodule.subset_span ((mem_polytope_assemble P m).mp h).2.1⟩
  have step (P : Box n → ℝ) (m : Pair n ℝ) (hp : 0 ≤ P) (hm : InCone m) :
      (P,m) ∈ Submodule.span ℝ (region n) := by
    obtain ⟨t,ht,h⟩ := (feasible_direction P m).mpr ⟨hp,hm⟩
    exact ((Submodule.span ℝ (region n)).smul_mem_iff ht.ne').mp (Submodule.subset_span h)
  rintro ⟨P,m⟩ ⟨hP,hm⟩
  clear hP
  change m ∈ Submodule.span ℝ {m : Pair n ℝ | InCone m} at hm
  have hm' : (0,m) ∈ Submodule.span ℝ (region n) := by
    induction hm using Submodule.span_induction with
    | mem x hx => exact step 0 x le_rfl hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => simpa [Prod.mk_add_mk] using Submodule.add_mem _ hx hy
    | smul t x _ hx => simpa [Prod.smul_mk] using Submodule.smul_mem _ t hx
  obtain ⟨a,ha,hp⟩ := shift P
  let v : Box n → ℝ := fun _ => a
  have hz : InCone (0 : Pair n ℝ) := by simp [InCone]
  have h := Submodule.sub_mem _ (step (P+v) 0 hp hz) (step v 0 (fun _ => ha) hz)
  simpa using Submodule.add_mem _ h hm'

/-- The full polytope has dimension n² + 2n − 1 for n positive. The
direct cube contributes n² independent directions at the origin. -/
theorem region_dimension (hn : 0 < n) :
    finrank ℝ (Submodule.span ℝ (region n)) = n^2 + (2*n - 1) := by
  let U := Submodule.span ℝ {m : Pair n ℝ | InCone m}
  let e : ((⊤ : Submodule ℝ (Box n → ℝ)).prod U) ≃ₗ[ℝ] (Box n → ℝ) × U :=
    { toFun := fun x => (x.val.1,⟨x.val.2,x.property.2⟩)
      invFun := fun x => ⟨(x.1,x.2.val),Submodule.mem_top,x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [span_region,e.finrank_eq,finrank_prod,finrank_pi,
    Fintype.card_prod,Fintype.card_fin,pow_two]
  exact congrArg (n*n + ·) (mickler2026_cone_dimension hn)

end MacdonaldFlow.Hook
