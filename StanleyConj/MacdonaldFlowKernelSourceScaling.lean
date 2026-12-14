import StanleyConj.MacdonaldFlowKernelVanishingOrder

/-!
# The order of a shift sum when a set of sources is scaled

The modules `MacdonaldFlowKernel*` prove
`MacdonaldFlow.clearedWordIdentity` in four steps, numbered as in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. Step 3 imposes the return-table cuts. This
module proves the lower bound on the order used for one cut. Multiply
the letters of a set B of sources by u^m. The shift coefficients then
have order at least 0. At a sink with demand rᵢ, at most s |Bᶜ| of the
occupied direct levels come from sources outside B, so the coefficient
has order at least rᵢ − s |Bᶜ|. Summing over the sinks gives the bound
δ_{s,r}(B) that appears in the return-table cuts.

## Notation

Work in ℚ(q,t) with u := t⁻¹ and β := q/t. Let x be an alphabet of n
source letters and B ⊆ {0, …, n−1}. For a vector a the alphabet u^a x
has the letters u^(aⱼ) xⱼ, as in `MacdonaldFlowKernelWord`. The scaled
alphabet at the sample m is u^{m 1_B} x (`scale`). Its letters are
u^m xⱼ for j ∈ B and xⱼ otherwise. Orders are those of
`MacdonaldFlowKernelVanishingOrder`. For sink demands
r : {0, …, n−1} → ℕ put

    δ_{s,r}(B) := ∑ᵢ max(0, rᵢ − s |Bᶜ|)   (`forced`),
    Π_{s,r}(x; a) := ∏ᵢ [T^(rᵢ)] 𝔰_a       (`sinkProduct`),

where 𝔰_a is the sink series of `MacdonaldFlowKernelState` for the
alphabet x (`sink`). The first is the total deficit at the sinks. The
second is the terminal function of the shift sum at fixed sink demands,
before the sink letters are evaluated. The linear coefficient ξ_{j,p}
of the direct level p of source j (`slot`) is that of
`MacdonaldFlowKernelSink`. The shift sum 𝒟_w F(a) and the elementary
shift coefficient σ_x(a, I) for the alphabet x are those of
`MacdonaldFlowKernelWord`, and ℓ(w) is the number of entries of the
list w. For letters y and y′ the cross factor of the shift coefficients
(`MacdonaldFlow.Strip.cross`) is (y′ − β y)/(y′ − y).

## Main results

* `MacdonaldFlow.Kernel.shift_order`: for a regular alphabet, every
  shift coefficient σ_y(a, I) of the scaled alphabet y := u^{m 1_B} x has
  order at least 0.
* `MacdonaldFlow.Kernel.sink_order`: for aᵢ ≤ s, the coefficient of T^r
  in the sink series at the scaled alphabet has order at least
  max(0, r − s |Bᶜ|).
* `MacdonaldFlow.Kernel.path_order`: for a regular alphabet and
  aᵢ + ℓ(w) ≤ s, the shift sum 𝒟_w Π_{s,r}(y; ·)(a) at the scaled
  alphabet y := u^{m 1_B} x has order at least δ_{s,r}(B).

## Sources

This is step 3 of
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. A written proof of the corresponding support
bound (7), which scales by a variable tending to infinity, is in the
note `bdd_triple_kernel.md`, §3, subsection “Proof of the support
bound”, on the unpushed branch `codex/bdd-circular-lattice` (commit
`f8eca6e`).
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open Polynomial Classical

variable {n s : ℕ} {x : Fin n → QQt}

/-- The scaled alphabet u^{m 1_B} x at the sample m: the letter xⱼ is multiplied by u^m
for j ∈ B and left unchanged for j ∉ B. -/
def scale (B : Finset (Fin n)) (x : Fin n → QQt) (m : ℕ) (j : Fin n) :=
  if j ∈ B then u^m * x j else x j

/-- Scaling commutes with the shifts: the shifted letters of the scaled
alphabet at a are the scaled shifted letters u^(aᵢ) xᵢ, that is,
u^a (u^{m 1_B} x) = u^{m 1_B} (u^a x). -/
theorem nodes_scale (B : Finset (Fin n)) (x : Fin n → QQt) (m : ℕ) (a : Fin n → ℕ) (i : Fin n) :
    nodes (scale B x m) a i = scale B (nodes x a) m i := by
  simp only [nodes, scale]
  split <;> ring

/-- If x is regular, every scaled alphabet u^{m 1_B} x is regular. It is
the alphabet x with the letters of B shifted m more times. -/
theorem Regular.scale {x : Fin n → QQt} (hx : Regular x) (B : Finset (Fin n)) (m : ℕ) :
    Regular (Kernel.scale B x m) := by
  let b (a : Fin n → ℕ) (j : Fin n) := a j + if j ∈ B then m else 0
  have he (a) : nodes (Kernel.scale B x m) a = nodes x (b a) := by
    funext i
    simp only [nodes,b,Kernel.scale]
    split <;> simp [pow_add,mul_assoc]
  exact ⟨fun a => by rw [he]; exact hx.inj _, fun a i => by rw [he]; exact hx.ne _ _⟩

/-- A quotient m ↦ P(u^m)/Q(u^m) of polynomials has order at least 0 if
Q(0) ≠ 0 and Q(u^m) ≠ 0 for every m. -/
theorem ratio_order (p q : Polynomial QQt) (hq : q.eval 0 ≠ 0)
    (he : ∀ m : ℕ, q.eval (u^m) ≠ 0) :
    HasOrderAtLeast 0 (fun m : ℕ => p.eval (u^m) / q.eval (u^m)) := by
  refine ⟨p,q,hq,fun m => ?_⟩
  rw [pow_zero,one_mul,mul_div_cancel₀ _ (he m)]

/-- For a regular alphabet and i ≠ j, the cross factor
(yⱼ − β yᵢ)/(yⱼ − yᵢ) of the shifted letters yᵢ and yⱼ of
the scaled alphabet has order at least 0. If both or neither of i, j
lie in B the factor does not depend on m. Otherwise it is a quotient of
linear polynomials in u^m with nonzero value at zero. -/
theorem cross_order (hx : Regular x) (B : Finset (Fin n)) (a : Fin n → ℕ)
    {i j : Fin n} (h : i ≠ j) :
    HasOrderAtLeast 0 (fun m => Strip.cross (nodes (scale B x m) a i) (nodes (scale B x m) a j)) := by
  have hh (m : ℕ) :
      nodes (scale B x m) a j - nodes (scale B x m) a i ≠ 0 :=
    sub_ne_zero.mpr ((hx.scale B m).inj a |>.ne (Ne.symm h))
  simp only [nodes_scale, Strip.cross] at hh ⊢
  by_cases hi : i ∈ B <;> by_cases hj : j ∈ B <;> simp only [scale,hi,hj,ite_true,ite_false] at hh ⊢
  · have he (m : ℕ) :
        (u^m * nodes x a j - beta * (u^m * nodes x a i)) /
            (u^m * nodes x a j - u^m * nodes x a i) =
          (nodes x a j - beta * nodes x a i) / (nodes x a j - nodes x a i) := by
      rw [mul_left_comm beta, ← mul_sub, ← mul_sub, mul_div_mul_left _ _ (pow_ne_zero m u_ne)]
    simp only [he]
    exact HasOrderAtLeast.const _
  · convert ratio_order (C (nodes x a j) - C beta * (X*C (nodes x a i)))
        (C (nodes x a j) - X*C (nodes x a i)) (by simp [hx.ne]) (by simpa only [eval_sub,eval_mul,eval_X,eval_C] using hh) using 1
    funext m
    simp only [eval_sub,eval_mul,eval_X,eval_C]
  · convert ratio_order (X*C (nodes x a j) - C beta * C (nodes x a i))
        (X*C (nodes x a j) - C (nodes x a i)) (by simp [hx.ne]) (by simpa only [eval_sub,eval_mul,eval_X,eval_C] using hh) using 1
    funext m
    simp only [eval_sub,eval_mul,eval_X,eval_C]
  · exact HasOrderAtLeast.const _

/-- For a regular alphabet x, every elementary shift coefficient
σ_y(a, I) of the scaled alphabet y := u^{m 1_B} x has order at least 0
as a function of m. -/
theorem shift_order (hx : Regular x) (B : Finset (Fin n)) (a : Fin n → ℕ) (I : Finset (Fin n)) :
    HasOrderAtLeast 0 (fun m => shiftCoeff (scale B x m) a I) := by
  have hh (i : Fin n) (hi : i ∈ I) : HasOrderAtLeast 0 (fun m =>
      ∏ j ∈ Iᶜ, Strip.cross (nodes (scale B x m) a i) (nodes (scale B x m) a j)) := by
    simpa only [sum_const_zero] using HasOrderAtLeast.prod Iᶜ (fun _ => 0)
      (fun j m => Strip.cross (nodes (scale B x m) a i) (nodes (scale B x m) a j))
      (fun j hj => cross_order hx B a (fun he => (mem_compl.mp hj) (he ▸ hi)))
  have hp := HasOrderAtLeast.prod I (fun _ => 0) _ hh
  rw [sum_const_zero] at hp
  exact (HasOrderAtLeast.const (beta ^ I.card.choose 2)).mul hp

/-- The negative −ξ_{j,p} of the linear coefficient of the direct level p of
source j at the scaled alphabet has order at least 1 if the source j lies in B, and
at least 0 otherwise. -/
theorem slot_order (B : Finset (Fin n)) (x : Fin n → QQt) (a : Fin n → ℕ)
    (e : Fin n × Fin s) :
    HasOrderAtLeast (if e.1 ∈ B then 1 else 0) (fun m => -(slot (scale B x m) a e)) := by
  have he (m : ℕ) : -(slot (scale B x m) a e) =
      (u^m)^(if e.1 ∈ B then 1 else 0 : ℕ) * -(slot x a e) := by
    unfold slot scale
    split_ifs <;> ring
  simp only [he]
  exact HasOrderAtLeast.monomial _ _

/-- For a set I of direct levels (j, p), at most s |Bᶜ| of them have source
outside B. Hence |I| − s |Bᶜ| is at most the number of elements of I
with source in B, with truncated subtraction. -/
theorem slots_bound (B : Finset (Fin n)) (I : Finset (Fin n × Fin s)) :
    I.card - s * (Bᶜ).card ≤ ∑ e ∈ I, if e.1 ∈ B then 1 else 0 := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have h := card_filter_add_card_filter_not (s := I) (fun e : Fin n × Fin s => e.1 ∈ B)
  have he : I.filter (fun e => e.1 ∉ B) ⊆ Bᶜ ×ˢ (univ : Finset (Fin s)) :=
    fun e he => mem_product.mpr ⟨mem_compl.mpr (mem_filter.mp he).2, mem_univ _⟩
  have hc := card_le_card he
  rw [card_product,card_univ,Fintype.card_fin,Nat.mul_comm] at hc
  omega

/-- For a shift vector with aᵢ ≤ s for all i, the coefficient of T^r in the
sink series at the scaled alphabet has order at least max(0, r − s |Bᶜ|).
Each term of `sink_coeff` has at least that many occupied levels with
source in B. -/
theorem sink_order (B : Finset (Fin n)) (x : Fin n → QQt) (a : Fin n → ℕ) (ha : ∀ i, a i ≤ s)
    (r : ℕ) :
    HasOrderAtLeast (r - s * (Bᶜ).card) (fun m => PowerSeries.coeff r (sink (scale B x m) s a)) := by
  simp only [sink_coeff ha]
  apply HasOrderAtLeast.sum _ (fun I m => ∏ e ∈ I, -(slot (s := s) (scale B x m) a e))
  intro I hI
  have ht := slots_bound B I
  rw [(mem_powersetCard.mp hI).2] at ht
  exact (HasOrderAtLeast.prod I (fun e => if e.1 ∈ B then 1 else 0)
    (fun e m => -(slot (scale B x m) a e)) (fun e _ => slot_order B x a e)).mono ht

/-- The minimum total source degree on B forced by the sink demands r,
δ_{s,r}(B) := ∑ᵢ max(0, rᵢ − s |Bᶜ|). At the sink i at most s |Bᶜ|
units can come from the sources outside B. Truncated subtraction of
natural numbers gives the maximum with 0. -/
def forced (s : ℕ) (r : Fin n → ℕ) (B : Finset (Fin n)) : ℕ :=
  ∑ i, (r i - s * (Bᶜ).card)

/-- The product Π_{s,r}(x; a) := ∏ᵢ [T^(rᵢ)] 𝔰_a of the coefficients of
the sink series at the shift vector a in the prescribed sink degrees rᵢ.
It is the terminal function of the shift sum at fixed sink demands,
before the sink letters are evaluated. -/
def sinkProduct (s : ℕ) (r : Fin n → ℕ) (x : Fin n → QQt) (a : Fin n → ℕ) : QQt :=
  ∏ i, PowerSeries.coeff (r i) (sink x s a)

/-- Order bound for one cut. Let x be regular, B a set of sources and r the
sink demands, and let aᵢ + ℓ(w) ≤ s for every i. Then the shift sum
𝒟_w Π_{s,r}(y; ·)(a) at the scaled alphabet y := u^{m 1_B} x has
order at least δ_{s,r}(B) as a function of m. The shift
coefficients contribute order at least 0, and the terminal sink
coefficients supply the deficits at the sinks. The bound holds also for
words whose shift sum is zero. -/
theorem path_order (hx : Regular x) (B : Finset (Fin n)) (r : Fin n → ℕ)
    (w : List ℕ) (a : Fin n → ℕ) (ha : ∀ i, a i + w.length ≤ s) :
    HasOrderAtLeast (forced s r B) (fun m =>
      shiftSum (scale B x m) (sinkProduct s r (scale B x m)) w a) := by
  induction w generalizing a with
  | nil =>
    have he : ∀ i, a i ≤ s := by simpa using ha
    exact HasOrderAtLeast.prod univ (fun i => r i - s * (Bᶜ).card)
      (fun i m => PowerSeries.coeff (r i) (sink (scale B x m) s a))
      (fun i _ => sink_order B x a he (r i))
  | cons d w ih =>
    simp only [shiftSum]
    refine HasOrderAtLeast.sum _ (fun I m => shiftCoeff (scale B x m) a I *
      shiftSum (scale B x m) (sinkProduct s r (scale B x m)) w (advance a I)) (fun I _ => ?_)
    have ht (i : Fin n) : advance a I i + w.length ≤ s := by
      have hh := ha i
      rw [List.length_cons] at hh
      unfold advance
      split <;> omega
    exact ((shift_order hx B a I).mul (ih (advance a I) ht)).mono (by simp)
end MacdonaldFlow.Kernel
