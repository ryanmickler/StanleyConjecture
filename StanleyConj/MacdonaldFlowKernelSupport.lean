import StanleyConj.MacdonaldFlowKernelOrder

/-!
# The cut bound on a shift path

Scale the letters in B by a parameter. A cross factor is regular
at zero after cancelling the parameter when both letters are scaled.
A sink of demand r needs at least r − s|Bᶜ| scaled slots, with natural
subtraction. Summing over prescribed sinks yields exactly the lower
bound used in the return-table cuts.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open Polynomial Classical

variable {n s : ℕ} {x : Fin n → QQt}

/-- Scale the letters in the designated set B at the m-th sample. -/
def scale (B : Finset (Fin n)) (x : Fin n → QQt) (m : ℕ) (j : Fin n) :=
  if j ∈ B then u^m * x j else x j

/-- Scaling and the word shifts commute. -/
theorem nodes_scale (B : Finset (Fin n)) (x : Fin n → QQt) (m : ℕ) (a : Fin n → ℕ) (i : Fin n) :
    nodes (scale B x m) a i = scale B (nodes x a) m i := by
  simp only [nodes, scale]
  split <;> ring

/-- Every sample stays regular. -/
theorem Regular.scale {x : Fin n → QQt} (hx : Regular x) (B : Finset (Fin n)) (m : ℕ) :
    Regular (Kernel.scale B x m) := by
  let b (a : Fin n → ℕ) (j : Fin n) := a j + if j ∈ B then m else 0
  have he (a) : nodes (Kernel.scale B x m) a = nodes x (b a) := by
    funext i
    simp only [nodes,b,Kernel.scale]
    split <;> simp [pow_add,mul_assoc]
  exact ⟨fun a => by rw [he]; exact hx.inj _, fun a i => by rw [he]; exact hx.ne _ _⟩

/-- The ratio of two linear polynomials is regular when its denominator
is nonzero at zero and at the samples. -/
theorem ratio_order (p q : Polynomial QQt) (hq : q.eval 0 ≠ 0)
    (he : ∀ m : ℕ, q.eval (u^m) ≠ 0) :
    AtLeast 0 (fun m : ℕ => p.eval (u^m) / q.eval (u^m)) := by
  refine ⟨p,q,hq,fun m => ?_⟩
  rw [pow_zero,one_mul,mul_div_cancel₀ _ (he m)]

/-- Cross ratios introduce no negative powers after scaling. -/
theorem cross_order (hx : Regular x) (B : Finset (Fin n)) (a : Fin n → ℕ)
    {i j : Fin n} (h : i ≠ j) :
    AtLeast 0 (fun m => Strip.cross (nodes (scale B x m) a i) (nodes (scale B x m) a j)) := by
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
    exact AtLeast.const _
  · convert ratio_order (C (nodes x a j) - C beta * (X*C (nodes x a i)))
        (C (nodes x a j) - X*C (nodes x a i)) (by simp [hx.ne]) (by simpa only [eval_sub,eval_mul,eval_X,eval_C] using hh) using 1
    funext m
    simp only [eval_sub,eval_mul,eval_X,eval_C]
  · convert ratio_order (X*C (nodes x a j) - C beta * C (nodes x a i))
        (X*C (nodes x a j) - C (nodes x a i)) (by simp [hx.ne]) (by simpa only [eval_sub,eval_mul,eval_X,eval_C] using hh) using 1
    funext m
    simp only [eval_sub,eval_mul,eval_X,eval_C]
  · exact AtLeast.const _

/-- Every elementary coefficient is regular under the simultaneous
scaling. -/
theorem shift_order (hx : Regular x) (B : Finset (Fin n)) (a : Fin n → ℕ) (I : Finset (Fin n)) :
    AtLeast 0 (fun m => shiftCoeff (scale B x m) a I) := by
  have hh (i : Fin n) (hi : i ∈ I) : AtLeast 0 (fun m =>
      ∏ j ∈ Iᶜ, Strip.cross (nodes (scale B x m) a i) (nodes (scale B x m) a j)) := by
    simpa only [sum_const_zero] using AtLeast.prod Iᶜ (fun _ => 0)
      (fun j m => Strip.cross (nodes (scale B x m) a i) (nodes (scale B x m) a j))
      (fun j hj => cross_order hx B a (fun he => (mem_compl.mp hj) (he ▸ hi)))
  have hp := AtLeast.prod I (fun _ => 0) _ hh
  rw [sum_const_zero] at hp
  exact (AtLeast.const (beta ^ I.card.choose 2)).mul hp

/-- A selected slot contributes a power of the scale precisely when
its source belongs to B. -/
theorem slot_order (B : Finset (Fin n)) (x : Fin n → QQt) (a : Fin n → ℕ)
    (e : Fin n × Fin s) :
    AtLeast (if e.1 ∈ B then 1 else 0) (fun m => -(slot (scale B x m) a e)) := by
  have he (m : ℕ) : -(slot (scale B x m) a e) =
      (u^m)^(if e.1 ∈ B then 1 else 0 : ℕ) * -(slot x a e) := by
    unfold slot scale
    split_ifs <;> ring
  simp only [he]
  exact AtLeast.monomial _ _

/-- At most s times the size of the complement can come from the
unscaled letters in a row of the lattice diagram. -/
theorem slots_bound (B : Finset (Fin n)) (I : Finset (Fin n × Fin s)) :
    I.card - s * (Bᶜ).card ≤ ∑ e ∈ I, if e.1 ∈ B then 1 else 0 := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have h := card_filter_add_card_filter_not (s := I) (fun e : Fin n × Fin s => e.1 ∈ B)
  have he : I.filter (fun e => e.1 ∉ B) ⊆ Bᶜ ×ˢ (univ : Finset (Fin s)) :=
    fun e he => mem_product.mpr ⟨mem_compl.mpr (mem_filter.mp he).2, mem_univ _⟩
  have hc := card_le_card he
  rw [card_product,card_univ,Fintype.card_fin,Nat.mul_comm] at hc
  omega

/-- At demand r, each sink coefficient has order at least r − s|Bᶜ|. -/
theorem sink_order (B : Finset (Fin n)) (x : Fin n → QQt) (a : Fin n → ℕ) (ha : ∀ i, a i ≤ s)
    (r : ℕ) :
    AtLeast (r - s * (Bᶜ).card) (fun m => PowerSeries.coeff r (sink (scale B x m) s a)) := by
  simp only [sink_coeff ha]
  apply AtLeast.sum _ (fun I m => ∏ e ∈ I, -(slot (s := s) (scale B x m) a e))
  intro I hI
  have ht := slots_bound B I
  rw [(mem_powersetCard.mp hI).2] at ht
  exact (AtLeast.prod I (fun e => if e.1 ∈ B then 1 else 0)
    (fun e m => -(slot (scale B x m) a e)) (fun e _ => slot_order B x a e)).mono ht

/-- Minimum total source degree forced on a set B by the sink demands r.
At each sink i at most s |Bᶜ| units can come from the complementary
sources. Sum the positive parts of rᵢ − s |Bᶜ| over all sinks.
The natural-number subtraction performs this truncation at zero. -/
def forced (s : ℕ) (r : Fin n → ℕ) (B : Finset (Fin n)) : ℕ :=
  ∑ i, (r i - s * (Bᶜ).card)

/-- For a shift vector a and fixed sink demands r, take the degree rᵢ
coefficient of the cleared sink series independently for each i
and multiply. This is the terminal function of the shift recursion
before the sink variables Z are evaluated. -/
def sinkProduct (s : ℕ) (r : Fin n → ℕ) (x : Fin n → QQt) (a : Fin n → ℕ) : QQt :=
  ∏ i, PowerSeries.coeff (r i) (sink x s a)

/-- Scale the source letters indexed by B by the same parameter u^m.
On a regular alphabet, provided the current shifts plus the number
of remaining steps fit s, the resulting shift sum has order at least
`forced s r B`. The shift coefficients have nonnegative order.
The terminal sink coefficients supply the deficits at the sinks.
The conclusion is valid even for words whose entire value vanishes. -/
theorem path_order (hx : Regular x) (B : Finset (Fin n)) (r : Fin n → ℕ)
    (w : List ℕ) (a : Fin n → ℕ) (ha : ∀ i, a i + w.length ≤ s) :
    AtLeast (forced s r B) (fun m =>
      pathSum (scale B x m) (sinkProduct s r (scale B x m)) w a) := by
  induction w generalizing a with
  | nil =>
    have he : ∀ i, a i ≤ s := by simpa using ha
    exact AtLeast.prod univ (fun i => r i - s * (Bᶜ).card)
      (fun i m => PowerSeries.coeff (r i) (sink (scale B x m) s a))
      (fun i _ => sink_order B x a he (r i))
  | cons d w ih =>
    simp only [pathSum]
    refine AtLeast.sum _ (fun I m => shiftCoeff (scale B x m) a I *
      pathSum (scale B x m) (sinkProduct s r (scale B x m)) w (advance a I)) (fun I _ => ?_)
    have ht (i : Fin n) : advance a I i + w.length ≤ s := by
      have hh := ha i
      rw [List.length_cons] at hh
      unfold advance
      split <;> omega
    exact ((shift_order hx B a I).mul (ih (advance a I) ht)).mono (by simp)
end MacdonaldFlow.Kernel
