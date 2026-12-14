import StanleyConj.Hook21FlowInput
import StanleyConj.Hook21FlowStaircase
import StanleyConj.Hook21Schur
import StanleyConj.MacdonaldFlowLatticeFormula

/-!
# The Macdonald pairing from any triangulation of the hook cone

This module takes the hook μ = (2,1^k), of size k + 2, as the first input and ν as the
second input; the project's main convention takes ν = (2,1^k). For ν ⊆ λ with
|λ| = |ν| + k + 2, let T = (μ, ν; λ), let n be the number of growing columns of λ/ν,
and let G_T := ⟨J_μ J_ν, J_λ⟩_{q,t} be the integral Macdonald pairing. We combine the
two first-column words of `Hook21FlowInput` and `Hook21FlowWeights` with the bounded
flow formula G_T = E₁ · 𝒩₁(T), where E₁ is the endpoint factor and 𝒩₁(T) is the
cleared numerator. Then 𝒩₁(T) is the bounded sum with weight F_{k,n} at the physical
nodes, and by `Triangulation.bounded_eq_faces` it is a sum over the faces of any
triangulation of Mickler's cone. Off the walls we express 𝒩₁(T) through Mickler's
lattice factor 𝔤ₙ, with the column correction as a separate term and for arbitrary
column heights in λ/ν. Only this last form needs 1 − M_e ≠ 0. These comparisons are
ours.

**Notation.** We use the notation of `Hook21FlowWall`: the lattice monomials
M_e = Z_i X_j, Δ = ∏_e (1 − M_e), the set V(G) of rows and columns met by a face G, the
weight Σₙ and the bounded sum with a weight. Here B = t/q, β = q/t, η = 1 − t/q,
H_k = (q − 1) ∏_{i=1}^{k} (tⁱ − 1), v(m) is the number of positive entries of the
through margins m, and

  F_{k,n}(h) := H_k ((q t^{k+1} − 1) β^{n−1} Σₙ(h) − (t^{k+2} − 1) [h = 0]).

The second term is the column correction. The physical nodes are
X_j := t^{λ′_{a_j}} q^{−a_j} and Z_i := q^{a_i+1} t^{−ν′_{a_i}−1}, where a_j is the
zero-based index of the j-th growing column (`MacdonaldFlow.Xnode`,
`MacdonaldFlow.Znode`).

**Source.** Mickler, *Macdonald Littlewood–Richardson coefficients via
congruences*, unpublished manuscript `hidden_structure_2/wall_factorization.tex`,
version of 5 September 2026 (Git blob `01e14a87271fab179fea2e302f5acce9b64ee76a`,
commit `340f07f6`). `def:gfrak`, `def:master` and the lemma `thm:triexpansion` define
the lattice factor 𝔤ₙ and give its open-face expansion.
-/

noncomputable section

open Finset YoungDiagram SymFun UnionCorr Hook21
namespace MacdonaldFlow.Hook

variable {n k : ℕ} {ν lam : YoungDiagram} {P : YoungDiagram → SymFun QQt}

/-- For μ = (2,1^k) the flow polytope of the triple is 𝒫_{n,1,1}, with one
intermediate vertex and one level of direct edges. The statement is a heterogeneous
equality because the type of edges depends on R = |μ| − ℓ(μ) and s = μ′₂. -/
theorem triplePolytope_hook (k : ℕ) (ν lam : YoungDiagram) :
    HEq (triplePolytope (hook21 k) ν lam) (polytope (growingColumns ν lam) 1 1) := by
  have h (r s : ℕ) (hr : r = 1) (hs : s = 1) :
      HEq (polytope (growingColumns ν lam) r s) (polytope (growingColumns ν lam) 1 1) := by
    subst r s
    rfl
  exact h _ _ (hook_parameters k).2.1 (hook_parameters k).2.2

/-- If |λ| = |ν| + k + 2, then λ/ν has at least one growing column, so n > 0. -/
theorem growing_pos (hs : (hook21 k).size + ν.size = lam.size) : 0 < growingColumns ν lam := by
  rw [hook21_size_eq] at hs
  apply card_pos.mpr
  apply Finset.Nonempty.image
  exact sdiff_nonempty.mpr fun h => by
    have hle : lam.size ≤ ν.size := card_le_card h
    omega

/-- If λ/ν is a vertical (k+2)-strip, then n = c^λ_{ν,μ} + 1, where c^λ_{ν,μ} is the
ordinary Littlewood–Richardson coefficient. So the lattice square has side C + 1 when
the coefficient is C. -/
theorem growing_eq_lr_add_one (hv : lam ∈ vStrips ν (k+2)) :
    (growingColumns ν lam : ℚ) = lrCoeff ν (hook21 k) lam + 1 := by
  rw [lrCoeff_hook21_of_vertical hv,sub_add_cancel]
  rfl

/-- The weight of the two first-column words as a function of the number h of
occupied through endpoints:

  F_{k,n}(h) := H_k ((q t^{k+1} − 1) β^{n−1} Σₙ(h) − (t^{k+2} − 1) [h = 0]).

The first term comes from the one-box word. The second, the column correction,
comes from the empty word and contributes only when h = 0. -/
def hookCoefficient (k n h : ℕ) : QQt :=
  hookScalar k * ((macQ * macT^(k+1) - 1) * beta^(n-1) * sigma n eta h -
    (macT^(k+2) - 1) * (if h = 0 then 1 else 0))

/-- Let P be a Macdonald family and n > 0. For every integral point f of 𝒫_{n,1,1},
the signed weight is W_μ(f) = (−1)^{|P_f|} F_{k,n}(v(m_f)), where P_f is the direct
mask and m_f the through margins of f. The only sign is the parity of the mask. -/
theorem signedWeight_hook (hP : IsMacdonaldP macQ macT P) (k : ℕ) (hn : 0 < n)
    {f : Flow n 1 1} (hf : f ∈ flows n 1 1) :
    signedWeight P (hook21 k) f = (-1 : QQt)^(mask f).card *
      hookCoefficient k n (occupied (via f)) := by
  classical
  obtain ⟨Q,m,rfl⟩ := exists_assemble hf
  have hm := ((mem_flows_assemble Q m).mp hf).1
  have hne : (⊥ : YoungDiagram) ≠ rect 1 1 := fun he => by
    have h := oneBox_data.1
    rw [← he,MacCongruence.size_bot'] at h
    contradiction
  rw [signedWeight,words_one,sum_pair hne,(input_hook hP k).1,(input_hook hP k).2,
    empty_word Q hm,oneBox_word hn Q hm,via_assemble,mask_assemble,hookCoefficient]
  ring

/-- The signed numerator ∑_f W_μ(f) Z^{r(f)} X^{c(f)} over the integral points f of
𝒫_{n,R,s}, for arbitrary node values X, Z. Each integral point occurs once. -/
def weighted (P : YoungDiagram → SymFun QQt) (μ : YoungDiagram) (R s : ℕ)
    (X Z : Fin n → QQt) : QQt :=
  ∑ f ∈ flows n R s, signedWeight P μ f * kernel X Z (margins f)

/-- For a Macdonald family P, n > 0 and arbitrary node values X, Z, the signed
numerator of μ = (2,1^k) is the bounded sum with weight F_{k,n}. -/
theorem weighted_hook (hP : IsMacdonaldP macQ macT P) (k : ℕ) (hn : 0 < n)
    (X Z : Fin n → QQt) :
    weighted P (hook21 k) 1 1 X Z = bounded (hookCoefficient k n) X Z := by
  apply sum_congr rfl
  intro f hf
  rw [signedWeight_hook hP k hn hf,mul_assoc]

/-- For a Macdonald family P and n > 0, the cleared numerator 𝒩₁(T) is the bounded sum
with weight F_{k,n} at the physical nodes. No upper factor 1 − M_e needs to be
nonzero. -/
theorem numerator_hook (hP : IsMacdonaldP macQ macT P) (k : ℕ)
    (hn : 0 < growingColumns ν lam) :
    clearedNumerator P (hook21 k) ν lam =
      bounded (hookCoefficient k (growingColumns ν lam)) (Xnode ν lam) (Znode ν lam) := by
  change weighted P (hook21 k) ((hook21 k).size - (hook21 k).length)
    ((hook21 k).colLen 1) (Xnode ν lam) (Znode ν lam) = _
  rw [(hook_parameters k).2.1,(hook_parameters k).2.2,weighted_hook hP k hn]

/-- Let P be a Macdonald family, ν ⊆ λ and |λ| = |ν| + k + 2. For every triangulation D
of Mickler's cone,

  G_T = E₁ · ∑_{G ∈ D} F_{k,n}(|V(G)|) ∏_{e ∈ G} M_e ∏_{e ∉ G} (1 − M_e)

at the physical nodes, with the empty face included. No upper factor needs to be
nonzero, and the identity also holds when E₁ = 0. -/
theorem macPair_eq_faces (hP : IsMacdonaldP macQ macT P)
    (hs : (hook21 k).size + ν.size = lam.size) (hle : ν ≤ lam)
    (D : Triangulation (growingColumns ν lam)) :
    macPair macQ macT P (hook21 k) ν lam = endpointFactor ν lam 1 *
      ∑ G ∈ D.faces, clearedFace (hookCoefficient k (growingColumns ν lam))
        (node (Xnode ν lam) (Znode ν lam)) G := by
  have hm : 0 < (hook21 k).size := by rw [hook21_size_eq]; omega
  rw [macPair_eq_endpointFactor_mul_latticeSum hP hm hs hle,(hook_parameters k).2.2,
    numerator_hook hP k (growing_pos hs),D.bounded_eq_faces]

/-- Let X, Z be node values with 1 − M_e ≠ 0 for every box e. Then the bounded sum
with weight F_{k,n} is

  H_k Δ ((q t^{k+1} − 1) β^{n−1} 𝔤ₙ − (t^{k+2} − 1)),

with 𝔤ₙ at η = 1 − t/q. The one-box word gives Δ · 𝔤ₙ (`Triangulation.bounded_sigma`)
and the column correction gives Δ (`Triangulation.bounded_zero`). -/
theorem bounded_hook_eq_latticeFactor (k : ℕ) {X Z : Fin n → QQt}
    (hm : ∀ e, 1 - node X Z e ≠ 0) :
    bounded (hookCoefficient k n) X Z = hookScalar k * delta (node X Z) *
      ((macQ * macT^(k+1) - 1) * beta^(n-1) * latticeFactor eta X Z - (macT^(k+2) - 1)) := by
  calc
    _ = hookScalar k * ((macQ * macT^(k+1) - 1) * beta^(n-1) * bounded (sigma n eta) X Z -
        (macT^(k+2) - 1) * bounded (fun h => if h = 0 then 1 else 0) X Z) := by
      simp only [bounded,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro f _
      unfold hookCoefficient
      ring
    _ = _ := by
      rw [(staircase n).bounded_sigma eta_ne hm,(staircase n).bounded_zero]
      ring

/-- Let P be a Macdonald family, ν ⊆ λ and |λ| = |ν| + k + 2, and suppose that
1 − M_e ≠ 0 for every box e at the physical nodes. Then

  G_T = E₁ · H_k Δ ((q t^{k+1} − 1) β^{n−1} 𝔤ₙ − (t^{k+2} − 1)).

The subtracted term is the column correction, which the flow sum contributes at
zero through flow. -/
theorem macPair_eq_latticeFactor (hP : IsMacdonaldP macQ macT P)
    (hs : (hook21 k).size + ν.size = lam.size) (hle : ν ≤ lam)
    (hm : ∀ e, 1 - node (Xnode ν lam) (Znode ν lam) e ≠ 0) :
    macPair macQ macT P (hook21 k) ν lam = endpointFactor ν lam 1 *
      (hookScalar k * delta (node (Xnode ν lam) (Znode ν lam)) *
        ((macQ * macT^(k+1) - 1) * beta^(growingColumns ν lam-1) *
          latticeFactor eta (Xnode ν lam) (Znode ν lam) - (macT^(k+2) - 1))) := by
  rw [macPair_eq_faces hP hs hle (staircase _),← (staircase _).bounded_eq_faces,
    bounded_hook_eq_latticeFactor k hm]

end MacdonaldFlow.Hook
