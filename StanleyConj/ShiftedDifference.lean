import StanleyConj.ShiftedOneBox
import StanleyConj.ShiftedCorner

/-!
# A finite difference at a removable box

On the interpolation nodes, withdrawing the box at (t,j) subtracts
a fixed constant from each power sum. The constant for p₁ is one.
Thus a first difference lowers degree, with highest component the
ordinary partial derivative with respect to p₁. This is §3 of
`notes/shifted_jack/shifted_strong_stanley.md` (12 December 2026), proved by
induction on products of power sums.
-/

open SymFun MvPolynomial Finset UnionCorr.GrojProofs
open scoped Classical

noncomputable section
namespace ShiftedJack

local notation "K" => RatFunc ℚ
local notation "α" => jackAlpha
local notation "J" => jackJ α
variable {μ ν lam η β γ : YoungDiagram} {P : YoungDiagram → SymFun K}

namespace Difference
variable {N t j d : ℕ}

/-- A realization on all nodes admitting this cut, with its degree bound
and degree d−1 symbol. A constant has identically zero difference. -/
structure Drop (N t j d : ℕ) (F G : NodePoly N) (f : SymFun K) : Prop where
  sym : G.IsSymmetric
  deg : G.totalDegree ≤ d-1
  zero : d = 0 → G = 0
  top : homogeneousComponent (d-1) G = toPoly N (pderiv 1 f)
  val : ∀ ρ τ, Cut ρ τ (t,j) → eval (node N ρ) G =
    eval (node N ρ) F - eval (node N τ) F

/-- The change of a single power sum at a cut, in translated node coordinates. -/
def changeAt (N t j : ℕ) (r : ℕ+) : K :=
  let x : K := j + α⁻¹ * ((N-1-t : ℕ) : K)
  (x+1)^(r : ℕ) - x^(r : ℕ)

/-- The evaluation difference on pᵣ comes from its t-th summand alone. -/
theorem eval_power (ht : t < N) (h : Cut μ η (t,j)) (r : ℕ+) :
    eval (node N μ) (toPoly N (p r : SymFun K)) -
    eval (node N η) (toPoly N (p r : SymFun K)) = changeAt N t j r := by
  simp only [p,toPoly,aeval_X,psum,map_sum,map_pow,eval_X,← sum_sub_distrib]
  rw [sum_eq_single (⟨t,ht⟩ : Fin N)]
  · simp only [node, h.before.row,h.row,changeAt,Nat.cast_add,Nat.cast_one]
    congr 2
    ring
  · intro i _ hi
    have hn : i.val ≠ t := fun he => hi (Fin.ext he)
    simp [node,h.row_eq hn]
  · simp

/-- Multiplication by a power sum combines the previous difference
times the translated generator with the generator difference times
the original monomial. -/
theorem mul_power (ht : t < N) {G : NodePoly N} {f : SymFun K}
    (h : Drop N t j d (toPoly N f) G f) (hf : SymFun.IsHomogeneous f d) (r : ℕ+) :
    ∃ H, Drop N t j (d+r) (toPoly N (f * p r)) H (f * p r) := by
  let u := changeAt N t j r
  let Y := toPoly N (p r : SymFun K)
  let F := toPoly N f
  have hy : Y.IsHomogeneous (r : ℕ) :=
    isHomogeneous_toPoly N (isWeightedHomogeneous_X K (fun k : ℕ+ => (k : ℕ)) r)
  have hF : F.IsHomogeneous d := isHomogeneous_toPoly N hf
  have hpos := r.pos
  have hd : (Y - C u).totalDegree ≤ (r : ℕ) :=
    (totalDegree_sub _ _).trans (max_le hy.totalDegree_le (by simp))
  have hdeg : (G * (Y - C u)).totalDegree ≤ d+r-1 := by
    by_cases hz : d = 0
    · simp [h.zero hz]
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add h.deg hd).trans (by omega))
  have htop : homogeneousComponent (d+r-1) (G * (Y-C u)) =
      toPoly N (pderiv 1 f) * Y := by
    by_cases hz : d = 0
    · rw [← h.top,h.zero hz]; simp
    rw [show d+(r : ℕ)-1 = d-1+r by omega,top_mul h.deg hd,h.top,map_sub,
      homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hy),if_pos rfl,
      homogeneousComponent_of_mem (isHomogeneous_C _ _),if_neg (by omega),sub_zero]
  refine ⟨G * (Y-C u) + u • F,?_,?_,fun he => by omega,?_,?_⟩
  · exact (h.sym.mul ((toPoly_isSymmetric N _).sub (IsSymmetric.C u))).add
      ((toPoly_isSymmetric N f).smul u)
  · exact (totalDegree_add _ _).trans (max_le hdeg
      ((totalDegree_smul_le u F).trans (hF.totalDegree_le.trans (by omega))))
  · rw [map_add,htop,map_smul,homogeneousComponent_of_mem
      ((mem_homogeneousSubmodule _ _).mpr hF),pderiv_mul,map_add,map_mul,map_mul]
    by_cases he : r = 1
    · subst r
      have hu : u = 1 := by simp [u,changeAt]
      simp [p,Y,F,hu]
    have hr : (r : ℕ) ≠ 1 := fun hx => he (Subtype.ext hx)
    rw [if_neg (by omega),smul_zero,show pderiv 1 (p r : SymFun K) = 0 from
      pderiv_X_of_ne he,map_zero,mul_zero]
  · intro ρ τ hc
    have hu : eval (node N ρ) Y - eval (node N τ) Y = u := eval_power ht hc r
    rw [map_add,map_mul,map_sub,eval_C,h.val _ _ hc,smul_eq_C_mul,map_mul,eval_C,
      map_mul,map_mul,map_mul,← hu]
    unfold F Y
    ring

/-- Power-sum monomials admit the difference polynomial. -/
theorem mon (ht : t < N) (ρ : PowType) :
    ∃ G, Drop N t j ρ.size (toPoly N (pMon ρ : SymFun K)) G (pMon ρ) := by
  induction ρ using Finsupp.induction₂ with
  | zero =>
    have h0 : (pMon 0 : SymFun K) = 1 := by simp [pMon]
    rw [h0]
    exact ⟨0,IsSymmetric.zero,by simp,fun _ => rfl,by simp,fun _ _ _ => by simp⟩
  | add_single r m σ _ _ ih =>
    clear * - ih ht
    induction m with
    | zero => simpa using ih
    | succ m ih' =>
      have aux (τ : PowType) : SymFun.IsHomogeneous (pMon τ : SymFun K) τ.size :=
        isWeightedHomogeneous_monomial _ _ _ (by
          simp [Finsupp.weight_apply, PowType.size, Finsupp.sum, mul_comm])
      obtain ⟨G,hG⟩ := ih'
      rw [Finsupp.single_add,← add_assoc,PowType.size_add _ (Finsupp.single r 1),
        PowType.size_single,mul_one,show (pMon (σ + Finsupp.single r m + Finsupp.single r 1) :
        SymFun K) = pMon (σ + Finsupp.single r m) * p r by simp [p,pMon,X,monomial_mul]]
      exact mul_power ht hG (aux _) r

/-- Linear extension of the calculation for power sums. -/
theorem homogeneous (ht : t < N) {f : SymFun K} (hf : SymFun.IsHomogeneous f d) :
    ∃ G, Drop N t j d (toPoly N f) G f := by
  have H (ρ : PowType) := mon (j := j) ht ρ
  choose G hg using H
  let g := fun ρ => coeff ρ f • G ρ
  refine ⟨∑ ρ ∈ f.support, g ρ,?_,?_,?_,?_,?_⟩
  · intro e
    rw [map_sum]
    exact sum_congr rfl fun ρ _ => ((hg ρ).sym.smul (coeff ρ f)) e
  · exact totalDegree_finsetSum_le fun ρ hρ =>
      (totalDegree_smul_le _ _).trans ((hg ρ).deg.trans_eq (by rw [size_of_mem hf hρ]))
  · intro he
    exact sum_eq_zero fun ρ hρ => by simp [g,(hg ρ).zero ((size_of_mem hf hρ).trans he)]
  · conv_rhs => rw [sum_mon f,map_sum,map_sum]
    rw [map_sum]
    refine sum_congr rfl fun ρ hρ => ?_
    unfold g
    rw [map_smul,← size_of_mem hf hρ,(hg ρ).top,(pderiv 1).map_smul,map_smul]
  · intro ρ τ hc
    conv_rhs => rw [sum_mon f,map_sum,map_sum,map_sum,← sum_sub_distrib]
    rw [map_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [map_smul (toPoly N)]
    simp only [g,smul_eq_C_mul,map_mul,eval_C,(hg s).val _ _ hc,mul_sub]

/-- Removing the leading part of a symmetric polynomial and repeating
the difference calculation affects only smaller degrees. -/
theorem polynomial (ht : t < N) {F : NodePoly N} {f : SymFun K}
    (hf : SymFun.IsHomogeneous f d) (hs : F.IsSymmetric) (hd : F.totalDegree ≤ d)
    (he : homogeneousComponent d F = toPoly N f) :
    ∃ G, Drop N t j d F G f := by
  induction d generalizing F f with
  | zero =>
    have h : homogeneousComponent 0 F = F := by
      ext s
      rw [coeff_homogeneousComponent]
      split
      · rfl
      · next hn =>
        by_contra hne
        have hx : Finsupp.degree s ≤ 0 := (le_totalDegree
          (mem_support_iff.mpr (Ne.symm hne))).trans hd
        omega
    rw [← h,he]
    exact homogeneous ht hf
  | succ d ih =>
    obtain ⟨G,hG⟩ := homogeneous (j := j) ht hf
    let R := F - toPoly N f
    have hs' : R.IsSymmetric := hs.sub (toPoly_isSymmetric _ _)
    have hd' : R.totalDegree ≤ d := by
      have ht' := isHomogeneous_toPoly N hf
      have hp := support_sub_lift (f := F) (d := d+1)
        (fun m hm => Nat.lt_succ_of_le ((le_totalDegree hm).trans hd))
        ht'.totalDegree_le (by rw [he, homogeneousComponent_of_mem
          ((mem_homogeneousSubmodule _ _).mpr ht'),if_pos rfl])
      exact Finset.sup_le fun s hs => Nat.le_of_lt_succ (hp s hs)
    obtain ⟨r,hr,hr'⟩ := exists_homogeneous_toPoly_eq
      (KnopTopPart.isSymmetric_homogeneousComponent hs' d)
      (homogeneousComponent_isHomogeneous d R)
    obtain ⟨Q,hQ⟩ := ih hr hs' hd' hr'.symm
    refine ⟨Q+G,hQ.sym.add hG.sym, (totalDegree_add _ _).trans
      (max_le (hQ.deg.trans (by omega)) hG.deg),by simp,?_,?_⟩
    · rw [map_add,hG.top]
      suffices homogeneousComponent (d+1-1) Q = 0 by rw [this,zero_add]
      by_cases e : d = 0
      · rw [hQ.zero e,map_zero]
      have := hQ.deg
      exact homogeneousComponent_eq_zero _ _ (by omega)
    · intro ρ τ hc
      rw [map_add,hQ.val _ _ hc,hG.val _ _ hc]
      unfold R
      rw [map_sub,map_sub]
      ring

end Difference
end ShiftedJack
