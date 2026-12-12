import StanleyConj.WGATangent
import StanleyConj.WGAFlatCotangent
import StanleyConj.UnionChartFamily

/-!
# Tangent dimension on the whole monomial-basis chart

Fogarty's smoothness and dimension theorem is recorded in Haiman, *Hilbert
schemes, polygraphs and the Macdonald positivity conjecture*, Proposition
3.2.2. We bound the tangent dimension at any complex chart point using its
cyclic pair of multiplication matrices. The differential of the commutator
and the infinitesimal changes of basis contribute complementary rank bounds.
-/

open Matrix MvPolynomial
namespace UnionCorr.Isospectral
open WGA
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {μ : YoungDiagram}
local notation "Mat" => Matrix (Cell μ) (Cell μ) ℂ

/-- A matrix which commutes with the coordinate operators on each interior
column and kills the unit column vanishes. The interior columns determine
all other columns recursively along the rows and the first column of the
diagram. This uses only the monomial basis rules and holds at every chart point. -/
private theorem zero_of_interior_columns (z : ChartVar μ → ℂ) (h0 : (0,0) ∈ μ.cells)
    (C : Mat) (hbase : ∀ k, C k ⟨(0,0), h0⟩ = 0)
    (hcomm : ∀ (d : Dir) (k c : Cell μ), step d c.1 ∈ μ.cells →
      (C * mulMat μ z d) k c = (mulMat μ z d * C) k c) : C = 0 := by
  have next (d : Dir) (c : Cell μ) (hs : step d c.1 ∈ μ.cells)
      (hc : ∀ k, C k c = 0) (k : Cell μ) : C k ⟨step d c.1, hs⟩ = 0 := by
    have h := hcomm d k c hs
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    simp only [hc, mul_zero, Finset.sum_const_zero] at h
    let e : Cell μ := ⟨step d c.1, hs⟩
    rw [Finset.sum_eq_single e] at h
    · simpa [e, mulMat, hs] using h
    · intro b _ hb
      have hn : b.val ≠ step d c.1 := fun he => hb (Subtype.ext he)
      simp only [mulMat, dif_neg (not_not.mpr hs), if_neg hn, mul_zero]
    · simp
  have hy (i : ℕ) (hi : (i,0) ∈ μ.cells) : ∀ k, C k ⟨(i,0),hi⟩ = 0 := by
    induction i with
    | zero => exact hbase
    | succ i ih =>
      have hp := μ.up_left_mem (Nat.le_succ i) le_rfl hi
      exact next .y ⟨(i,0), hp⟩ hi (ih hp)
  have hxy (i j : ℕ) (hc : (i,j) ∈ μ.cells) : ∀ k, C k ⟨(i,j),hc⟩ = 0 := by
    induction j with
    | zero => exact hy i hc
    | succ j ih =>
      have hp := μ.up_left_mem le_rfl (Nat.le_succ j) hc
      exact next .x ⟨(i,j), hp⟩ hc (ih hp)
  ext k c
  exact hxy c.1.1 c.1.2 c.2 k

/-- The differential of the commuting equation on the full space of matrix
pairs at the coordinate matrices of a chart point. -/
private def commutatorDifferential (z : ChartVar μ → ℂ) : (Mat × Mat) →ₗ[ℂ] Mat where
  toFun p := (p.1 * mulMat μ z .y - mulMat μ z .y * p.1) +
    (mulMat μ z .x * p.2 - p.2 * mulMat μ z .x)
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, add_mul, mul_add]; abel
  map_smul' _ _ := by simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.mul_smul,
    RingHom.id_apply, smul_sub, smul_add]

/-- The annihilator of the image of the commutator differential has dimension
at most the colength. The trace form identifies each annihilating functional
with a simultaneous centralizer element, which is determined by its unit column. -/
private theorem commutator_annihilator_finrank_le (z : ChartVar μ → ℂ) (h0 : (0,0) ∈ μ.cells) :
    Module.finrank ℂ (LinearMap.range (commutatorDifferential z)).dualAnnihilator ≤ μ.size := by
  let V := (LinearMap.range (commutatorDifferential z)).dualAnnihilator
  let col : V →ₗ[ℂ] (Cell μ → ℂ) :=
    { toFun := fun f k => f.1 (Matrix.single (⟨(0,0),h0⟩ : Cell μ) k 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective col := by
    apply (LinearMap.ker_eq_bot.mp _)
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    obtain ⟨C,hC⟩ := WGA.Tangent.dual_repr f.1
    have hann (a b : Mat) : Matrix.trace (C * (commutatorDifferential z (a,b))) = 0 := by
      rw [← hC]
      exact (Submodule.mem_dualAnnihilator _).mp f.2 _ (LinearMap.mem_range_self _ _)
    have hx : C * mulMat μ z .x = mulMat μ z .x * C := by
      apply sub_eq_zero.mp
      apply WGA.Tangent.eq_zero_of_trace_mul
      intro b
      have h := hann 0 b
      change Matrix.trace (C * ((0 * _ - _ * 0) + (_ * b - b * _))) = 0 at h
      rw [WGA.Tangent.trace_id] at h
      simpa using h
    have hy : mulMat μ z .y * C = C * mulMat μ z .y := by
      apply sub_eq_zero.mp
      apply WGA.Tangent.eq_zero_of_trace_mul
      intro a
      have h := hann a 0
      change Matrix.trace (C * ((a * _ - _ * a) + (_ * 0 - 0 * _))) = 0 at h
      rw [WGA.Tangent.trace_id] at h
      simpa using h
    have hbase (k : Cell μ) : C k ⟨(0,0),h0⟩ = 0 := by
      have h := congrFun hf k
      change f.1 (Matrix.single _ _ _) = 0 at h
      rwa [hC, WGA.Tangent.trace_mul_std] at h
    have hzero := zero_of_interior_columns z h0 C hbase (fun d k c _ => by
      cases d <;> first | rw [hx] | rw [hy])
    apply Subtype.ext
    ext a
    simp [hC, hzero]
  simpa [Module.finrank_fintype_fun_eq_card, YoungDiagram.size] using LinearMap.finrank_le_finrank_of_injective hi

/-- A chart coordinate has the corresponding component of the tangent vector
as its directional derivative, at every evaluation point. -/
private theorem derivAt_coordinate {α : Type*} [Fintype α] (p v : α → ℂ) (i : α) :
    derivAt p (X i) v = v i := by
  classical
  simp [derivAt_apply, pderiv_X, Pi.single_apply]

/-- The derivative of a commutator equation in a chart direction is the
corresponding entry of the full matrix differential. The chart tangent
matrices vanish on the prescribed interior columns. -/
private theorem tangent_pair_mem_ker (z : ChartVar μ → ℂ) (v : tanAt (chartIdeal μ) z) :
    (tanMat μ .x v.val, tanMat μ .y v.val) ∈ LinearMap.ker (commutatorDifferential z) := by
  have he (d : Dir) (i j : Cell μ) : eval z (genMat μ d i j) = mulMat μ z d i j := by
    simp only [genMat, mulMat]
    split_ifs <;> first | exact eval_X _ _ | simp
  have ht (d : Dir) (i j : Cell μ) : derivAt z (genMat μ d i j) v.val = tanMat μ d v.val i j := by
    by_cases hn : step d j.1 ∉ μ.cells
    · simp only [genMat, mulMat, dif_pos hn, WGA.Tangent.tanMat_apply]
      exact derivAt_coordinate z v.val (⟨(d,i,j), hn⟩ : ChartVar μ)
    · simp only [genMat, mulMat, dif_neg hn, WGA.Tangent.tanMat_apply]
      split_ifs <;> simp [derivAt_apply]
  change commutatorDifferential z _ = 0
  ext i j
  have hh := mem_tanAt.mp v.2 _ (Ideal.subset_span (Set.mem_range_self (i,j)))
  change derivAt z ((genMat μ .x * genMat μ .y - genMat μ .y * genMat μ .x) i j) v.val = 0 at hh
  simp only [Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, LinearMap.sub_apply,
    LinearMap.sum_apply, derivAt_mul, LinearMap.add_apply, LinearMap.smul_apply, ht, he,
    smul_eq_mul, Finset.sum_add_distrib] at hh
  change ((tanMat μ .x _ * mulMat μ z .y - mulMat μ z .y * tanMat μ .x _) +
    (mulMat μ z .x * tanMat μ .y _ - tanMat μ .y _ * mulMat μ z .x)) i j = 0
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply]
  have flip (d e : Dir) :
      (∑ k, tanMat μ d v.val i k * mulMat μ z e k j) =
        ∑ k, mulMat μ z e k j * tanMat μ d v.val i k :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [flip, flip]
  linear_combination hh

/-- Infinitesimal conjugation is a solution of the linearized commuting
equation at every commuting pair, including pairs supported at collisions. -/
private def changeOfBasisTangent (z : ChartVar μ → ℂ) (hz : IsChartPoint μ z) :
    Mat →ₗ[ℂ] LinearMap.ker (commutatorDifferential z) where
  toFun C := ⟨(C * mulMat μ z .x - mulMat μ z .x * C, C * mulMat μ z .y - mulMat μ z .y * C), by
    rw [LinearMap.mem_ker]
    dsimp [commutatorDifferential]
    change mulMat μ z .x * mulMat μ z .y = mulMat μ z .y * mulMat μ z .x at hz
    linear_combination (norm := noncomm_ring) C * hz - hz * C⟩
  map_add' _ _ := by apply Subtype.ext; apply Prod.ext <;> dsimp <;> simp only [add_mul, mul_add] <;> abel
  map_smul' _ _ := by apply Subtype.ext; apply Prod.ext <;> dsimp <;> simp [smul_sub]

/-- A chart tangent vector and an infinitesimal change of basis together
are recovered from their combined matrix variation and the variation of
the cyclic vector. This removes all change-of-basis directions from the
dimension count without choosing a complement. -/
private theorem chart_frame_tangent_injective (z : ChartVar μ → ℂ) (hz : IsChartPoint μ z)
    (h0 : (0,0) ∈ μ.cells) :
    ∃ F : (tanAt (chartIdeal μ) z × Mat) →ₗ[ℂ] (LinearMap.ker (commutatorDifferential z) × (Cell μ → ℂ)),
      Function.Injective F := by
  let T := tanAt (chartIdeal μ) z
  let L : T →ₗ[ℂ] LinearMap.ker (commutatorDifferential z) :=
    ((tanMat μ .x).prod (tanMat μ .y)).comp T.subtype |>.codRestrict _ (tangent_pair_mem_ker z)
  let U : Mat →ₗ[ℂ] (Cell μ → ℂ) :=
    { toFun := fun C k => C k ⟨(0,0),h0⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let F := (L.coprod (changeOfBasisTangent z hz)).prod (U.comp (LinearMap.snd ℂ T Mat))
  refine ⟨F, LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)⟩
  rintro ⟨v,C⟩ h
  have hbase := congrArg Prod.snd h
  have hpair := congrArg Subtype.val (congrArg Prod.fst h)
  have hx := congrArg Prod.fst hpair
  have hy := congrArg Prod.snd hpair
  change tanMat μ .x v.val + (C * mulMat μ z .x - mulMat μ z .x * C) = 0 at hx
  change tanMat μ .y v.val + (C * mulMat μ z .y - mulMat μ z .y * C) = 0 at hy
  have hC : C = 0 := by
    apply zero_of_interior_columns z h0 C (fun k => congrFun hbase k)
    intro d k c hc
    cases d
    · simpa [Matrix.add_apply, Matrix.sub_apply, WGA.Tangent.tanMat_of_mem _ _ _ _ hc, sub_eq_zero] using
        congrFun (congrFun hx k) c
    · simpa [Matrix.add_apply, Matrix.sub_apply, WGA.Tangent.tanMat_of_mem _ _ _ _ hc, sub_eq_zero] using
        congrFun (congrFun hy k) c
  subst C
  exact Prod.ext (Subtype.ext (WGA.Tangent.tan_inj _ (by simpa using hx) (by simpa using hy))) rfl

/-- The Zariski tangent space to a monomial-basis chart at any complex
point has dimension at most twice the colength. The trace pairing bounds
the cokernel of the matrix differential by the colength. Adding the cyclic
vector and removing changes of basis leaves the claimed bound. This is
the tangent estimate in Fogarty's theorem (Haiman, Proposition 3.2.2). -/
theorem finrank_chart_tangent_le (z : ChartVar μ → ℂ) (hz : IsChartPoint μ z) :
    Module.finrank ℂ (tanAt (chartIdeal μ) z) ≤ 2 * μ.size := by
  by_cases h0 : (0,0) ∈ μ.cells
  · obtain ⟨F,hF⟩ := chart_frame_tangent_injective z hz h0
    have h := LinearMap.finrank_le_finrank_of_injective hF
    have hr := LinearMap.finrank_range_add_finrank_ker (commutatorDifferential z)
    have ha := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (commutatorDifferential z))
    have hc := commutator_annihilator_finrank_le z h0
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h hr
    change _ + _ ≤ _ + μ.size at h
    omega
  · have : IsEmpty (Cell μ) := ⟨fun c => h0 (μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) c.2)⟩
    let : IsEmpty (ChartVar μ) := ⟨fun v => isEmptyElim v.1.2.1⟩
    have h := Submodule.finrank_le (tanAt (chartIdeal μ) z)
    simpa using h.trans (show Module.finrank ℂ (ChartVar μ → ℂ) ≤ 2 * μ.size by simp)

end
end UnionCorr.Isospectral
