import StanleyConj.MacdonaldFlowKernelFibres
import StanleyConj.MacdonaldFlowPairing

/-!
# The clearing identity for every difference word

We evaluate the sink generating polynomials on the finite range of
attainable demands, then commute the finite sum with the linear
difference word. This proves the comparison with the cleared
operator of `f8eca6e:notes/bdd_triple_kernel.md`, §3, (6).
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open Classical

variable {n R s : ℕ} {κ : YoungDiagram} {x : Fin n → QQt}

/-- The finite product of sink evaluations expands over all demand
vectors in the box. Each sink has degree at most ns. -/
theorem demands_eval (x Z : Fin n → QQt) {a : Fin n → ℕ} (ha : ∀ i, a i ≤ s) :
    ∑ r ∈ demands n s, (∏ i, Z i ^ r i) * sinkProduct s r x a =
      ∏ i, ∏ j, clearedBox s (a j) (Z i * x j) := by
  simp_rw [← sink_evaluation ha x]
  rw [prod_univ_sum]
  exact sum_congr rfl fun r _ => by rw [prod_mul_distrib,mul_comm]; rfl

/-- For a word κ with |κ| ≤ R and ℓ(κ) ≤ s, evaluate the edge and block
sum on the projected polytope at a regular source alphabet x and
any sink alphabet Z. It equals the difference word applied to the
product of the cleared boxes over all ordered sink-source pairs.

Group by sink demand using `lattice_by_sink`, apply `restricted_sum`
at each demand and commute the finite sum with the linear operator.
`demands_eval` restores the terminal product on every reachable shift.
The proof includes the empty word and needs no diagram containment. -/
theorem lattice_word (hx : Regular x) (Z : Fin n → QQt)
    (hr : κ.size ≤ R) (hs : κ.length ≤ s) :
    (latticeSum fun f : Flow n R s => wordWeight κ f * kernel x Z (margins f)) =
      pathSum x (fun a => ∏ i, ∏ j, clearedBox s (a j) (Z i * x j)) κ.rowLens 0 := by
  let F := ∑ r ∈ demands n s, (∏ i, Z i ^ r i) • sinkProduct s r x
  rw [lattice_by_sink]
  trans pathMap x κ.rowLens 0 F
  · unfold F
    rw [map_sum]
    refine sum_congr rfl fun r hr' => ?_
    rw [restricted_sum hx hr hs (total_le hr'),map_smul,smul_eq_mul]
    rfl
  · have he (a : Fin n → ℕ) (ha : ∀ i, a i ≤ s) :
        1 * F a = 1 * ∏ i, ∏ j, clearedBox s (a j) (Z i * x j) := by
      simpa only [one_mul,F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using demands_eval x Z ha
    change pathSum x F κ.rowLens 0 = _
    simpa only [one_mul] using pathSum_congr x F
      (fun a => ∏ i, ∏ j, clearedBox s (a j) (Z i * x j)) 1 1 s he κ.rowLens 0
      (by simpa [YoungDiagram.length] using fun _ : Fin n => hs)

end MacdonaldFlow.Kernel

namespace MacdonaldFlow

/-- Equation (6) of `f8eca6e:notes/bdd_triple_kernel.md`, §3, at the
physical nodes. For every word of size at most R and length at most s,
its projected edge sum equals its cleared shift evaluation. The source
letters satisfy `Kernel.Regular` for arbitrary endpoint diagrams.
This step takes place before multiplication by the endpoint factor,
so excess overlap causes no exception. -/
theorem clearedWordIdentity (ν lam : YoungDiagram) {R s : ℕ} {κ : YoungDiagram}
    (hr : κ.size ≤ R) (hs : κ.length ≤ s) : ClearedWordIdentity ν lam R s κ :=
  Kernel.lattice_word (Kernel.regular_Xnode ν lam) (Znode ν lam) hr hs

end MacdonaldFlow
