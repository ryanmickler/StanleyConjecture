import StanleyConj.HoneycombIncidence
import StanleyConj.WGAChartNested
import StanleyConj.ShiftedCorner

/-!
# First-order incidence in the union correspondence

The output ideal lies inside each input ideal. Reducing an exterior
monomial first in the output and then in an input gives a polynomial
identity on the disjoint graph. Differentiating at the origin gives
the incidence equations in the proof of the simultaneous hook lemma.
-/

open Module YoungDiagram UnionCorr
open UnionCorr.StanleySmooth UnionCorr.StanleySmooth.Honeycomb
open UnionCorr.WGA UnionCorr.KTT
open scoped Classical

noncomputable section
namespace ShiftedJack.Incidence

variable {μ ν lam ρ : YoungDiagram} {T : Honeycomb.Triple} {t j a l : ℕ}

open MvPolynomial Finset
open scoped Matrix

/-- The linear term of reduction of m at the standard monomial p in
the selected chart of the ambient product. -/
def linear (ρ : YoungDiagram) (ι : ChartVar ρ → TVar μ ν lam)
    (m : ℕ × ℕ) (p : Cell ρ) :=
  derivAt 0 (piCol ρ (X ∘ ι : ChartVar ρ → MvPolynomial (TVar μ ν lam) ℂ) m p)

/-- Reduction matrices commute with evaluation at a point. -/
theorem eval_pi (ρ : YoungDiagram) (ι : ChartVar ρ → TVar μ ν lam)
    (m : ℕ × ℕ) (p : Cell ρ) (z : TVar μ ν lam → ℂ) :
    eval z (piCol ρ (X ∘ ι) m p) = piCol ρ (z ∘ ι) m p := by
  have H := congrFun (ChartNum.comp_piCol (eval z) ρ (X ∘ ι) m) p
  simpa [Function.comp_def] using H

/-- A zero vector on one input gives zero differential for all its
reduction coefficients, even at nonminimal exterior monomials. -/
theorem linear_zero (ι : ChartVar ρ → TVar μ ν lam)
    (m : ℕ × ℕ) (p : Cell ρ) {v : TVar μ ν lam → ℂ} (hv : v ∘ ι = 0) :
    linear ρ ι m p v = 0 := by
  have h : Horn.dualAt v ∘ (X ∘ ι) = (0 : ChartVar ρ → DualNumber ℂ) := by
    ext i
    all_goals simp [Function.comp,Horn.dualAt_X,show v (ι i) = 0 from congrFun hv i]
  have H := congrFun (ChartNum.comp_piCol (Horn.dualAt v) ρ (X ∘ ι) m) p
  rw [h,ChartNum.piCol_zero] at H
  have he := congrArg (fun x : DualNumber ℂ => x.snd) H
  simpa [linear,Horn.dualAt,ChartNum.eAt,apply_ite] using he

/-- At a right border the reduction coefficient is a chart variable. -/
theorem border (ι : ChartVar ρ → TVar μ ν lam) (c p : Cell ρ)
    (h : step .x c.val ∉ ρ.cells) (v : TVar μ ν lam → ℂ) :
    linear ρ ι (step .x c.val) p v = v (ι ⟨(.x,p,c),h⟩) := by
  let z : ChartVar ρ → MvPolynomial (TVar μ ν lam) ℂ := X ∘ ι
  have H : piCol ρ z (step .x c.val) = mulMat ρ z .x *ᵥ piCol ρ z c.val := by
    simp only [step,piCol,cellMat,pow_succ',mul_assoc,Matrix.mulVec_mulVec]
  unfold linear
  rw [H,piCol_mem,Matrix.mulVec_single_one,Matrix.col_apply,mulMat,dif_pos h]
  exact by simpa [z,Function.comp_def] using derivAt_X_sub_C (0 : TVar μ ν lam → ℂ) (ι ⟨(.x,p,c),h⟩) v

/-- A choice of one input projection for which the output ideal is
contained in the input ideal on the disjoint graph. -/
def Input (ρ : YoungDiagram) (ι : ChartVar ρ → TVar μ ν lam) : Prop :=
  ∀ z ∈ unionSet μ ν lam, IsChartPoint ρ (z ∘ ι) ∧
    pointIdeal lam (comp3 z) ≤ pointIdeal ρ (z ∘ ι)

/-- The first chart is an input. -/
theorem first (μ ν lam : YoungDiagram) :
    Input μ (Sum.inl : ChartVar μ → TVar μ ν lam) :=
  fun _ hz => ⟨hz.1,hz.2.2.2.2.le.trans inf_le_left⟩

/-- The second chart is an input. -/
theorem second (μ ν lam : YoungDiagram) :
    Input ν (fun i => Sum.inr (Sum.inl i) : ChartVar ν → TVar μ ν lam) :=
  fun _ hz => ⟨hz.2.1,hz.2.2.2.2.le.trans inf_le_right⟩

/-- The two differentials at a common target agree on the union tangent.
All intermediate nonstandard monomials disappear by the product rule. -/
theorem nested {ι : ChartVar ρ → TVar μ ν lam} (hι : Input ρ ι)
    (p : Cell ρ) (q : Cell lam) (hp : p.val = q.val) {m : ℕ × ℕ} (hm : m ∉ lam.cells)
    {v : TVar μ ν lam → ℂ} (hv : v ∈ tanAt (unionIdeal μ ν lam) 0) :
    linear ρ ι m p v = linear lam (fun i => Sum.inr (Sum.inr i)) m q v := by
  let out : ChartVar lam → TVar μ ν lam := fun i => Sum.inr (Sum.inr i)
  let A := MvPolynomial (TVar μ ν lam) ℂ
  let g := fun c : Cell lam => piCol ρ (X ∘ ι : ChartVar ρ → A) c.val p
  let f := fun c : Cell lam => piCol lam (X ∘ out : ChartVar lam → A) m c
  have hmem : piCol ρ (X ∘ ι : ChartVar ρ → A) m p - ∑ c, g c * f c ∈
      unionIdeal μ ν lam := by
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    obtain ⟨hr,hsub⟩ := hι z hz
    have h₀ := ρ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) p.property
    have h₁ := lam.up_left_mem (Nat.zero_le _) (Nat.zero_le _) q.property
    have H := ChartNest.piLam_phi hr hz.2.2.1 h₀ h₁ hsub (cellMono m)
    rw [ChartNest.phi_cellMono hr h₀,ChartNest.phi_cellMono hz.2.2.1 h₁] at H
    rw [aeval_eq_eval,map_sub,sub_eq_zero]
    simp only [map_sum,map_mul,g,f]
    rw [eval_pi]
    refine Eq.trans (congrFun H p).symm ?_
    simp only [Matrix.mulVec,dotProduct]
    apply sum_congr rfl
    intro c _
    rw [eval_pi,eval_pi]
    rfl
  have H := mem_tanAt.mp hv _ hmem
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero,map_sum,LinearMap.sum_apply] at H
  refine H.trans ?_
  have hf (c : Cell lam) : eval (0 : TVar μ ν lam → ℂ) (f c) = 0 := by
    have hne : c.val ≠ m := fun e => hm (e ▸ c.property)
    unfold f
    rw [eval_pi,show (0 : TVar μ ν lam → ℂ) ∘ out = 0 from rfl,
      ChartNum.piCol_zero,ChartNum.eAt,if_neg hne]
  have hg (c : Cell lam) : eval (0 : TVar μ ν lam → ℂ) (g c) =
      if c = q then 1 else 0 := by
    unfold g
    rw [eval_pi,show (0 : TVar μ ν lam → ℂ) ∘ ι = 0 from rfl,ChartNum.piCol_zero]
    simp only [ChartNum.eAt,hp,Subtype.ext_iff,eq_comm]
  rw [sum_eq_single q]
  · rw [derivAt_mul,hf,hg,if_pos rfl,one_smul,zero_smul,add_zero]; rfl
  · intro c _ hne
    rw [derivAt_mul,hf,hg,if_neg hne,zero_smul,zero_smul,add_zero,LinearMap.zero_apply]
  · simp

end ShiftedJack.Incidence
