import StanleyConj.HookRibbonConnectedDiagramOrders

/-!
# The length of a planar joined word

We sum the ordered-pair comparison of
`StanleyConj/HookRibbonLiftOpen.lean` on a noncrossing diagram. The
additional terms all vanish. This is equation (1) of GPT Astra 6.3,
unpublished `residual_tour.md` at `2253b1a`, §1, Lemma 1, at both rank
sums. No reference support is needed.
-/

namespace SymFun.HookRibbon.Circle

open Finset Circular Circular.Tours Equiv

variable {p a : ℕ} {x f : ℕ → ℕ} {R : Finset (LSite p)} {σ τ E : Perm ℕ}

/-- The common number of extended inputs and Y indices. The virtual
pair at full first rank is omitted on both sides. -/
theorem extended_size (p a : ℕ) :
    (extendedInputs p a).card = (endpointRange p a).card ∧
    (endpointRange p a).card = if a < p then p+1 else p := by
  constructor
  · exact card_bij (fun i _ => i+1-p) (fun _ h => (x_index p a).1 h)
      (fun _ hi _ hj => (x_index p a).2.1 hi hj)
      (fun _ h => by obtain ⟨i,hi,e⟩ := (x_index p a).2.2 h; exact ⟨i,hi,e⟩)
  split
  next h => simp [endpointRange,h]
  next h =>
    have e : endpointRange p a = Ioc 0 p := by ext i; simp [endpointRange,h]; omega
    simp [e]

/-- On the extended inputs of a planar matching, both orderings of
a pair have no interleaving surcharge. Sum the shortest comparison. -/
theorem Diagram.cost (d : Diagram p a f E) (dbl : Double (range (p+1)) f)
    (cut : CutOrders p a E σ τ) (short : ShortCut p E σ) :
    let U := extendedInputs p a
    (∑ i ∈ U, ∑ j ∈ U, pairCost E σ i j) + U.card * U.card + U.card =
      2 * (∑ i ∈ U, ∑ j ∈ U, openingAt p E i j) := by
  let U := extendedInputs p a
  have e : (∑ i ∈ U, ∑ j ∈ U, (pairCost E σ i j + 1 + if i = j then 1 else 0)) =
      ∑ i ∈ U, ∑ j ∈ U, (openingAt p E i j + openingAt p E j i) := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    have l := mem_extendedInputs.mp hi
    have r := mem_extendedInputs.mp hj
    have zero : addedAt p E i j = 0 := by
      by_cases ne : i = j
      · subst j
        simp [addedAt,added,uncrossed,insideArc,yEnd]
      · exact ite_eq_right (fun h => h.2 (d.planar dbl l r ne))
    rw [(cut.opening_pair l r).2 short,zero,add_zero]
  have diag : (∑ i ∈ U, ∑ j ∈ U, if i = j then 1 else 0) = U.card := by
    calc
      _ = ∑ _i ∈ U, (1 : ℕ) := sum_congr rfl fun i hi => by simp [hi]
      _ = U.card := by simp
  have rev : (∑ i ∈ U, ∑ j ∈ U, openingAt p E j i) =
      ∑ i ∈ U, ∑ j ∈ U, openingAt p E i j := sum_comm
  simp only [sum_add_distrib,diag,rev,sum_const,smul_eq_mul,mul_one,← two_mul] at e
  exact e

/-- The two inversion counts of the shortest planar orders leave
exactly the required number of contacts in the two squares. -/
theorem Diagram.card (d : Diagram p a (previous (range (p+1)) x) (exitPos R))
    (nc : NC (range (p+1)) x) (cnt : count x (range (p+1)) = a+1)
    (ord : OrderedEnds p a (pos (R.disjSum R) false))
    (cut : CutOrders p a (exitPos R) σ τ) (short : ShortCut p (exitPos R) σ)
    (size : R.card + inversions σ (2*p) + inversions τ (2*p) = 2*(p*p)) :
    R.card = p.choose 2 + a := by
  have fixed := cut.fixed_split (cut.first_order short) (cut.second_order short)
  rw [pairCost_sum cut] at fixed
  have cost := d.cost nc.double cut short
  dsimp only at cost
  have total := d.extended_sum cnt
  have rows := sum_congr (s₁ := extendedInputs p a) rfl
    (fun i hi => opening_row ord (mem_extendedInputs.mp hi))
  rw [rows,sum_add_distrib,sum_const,smul_eq_mul] at cost
  have sub : extendedInputs p a ⊆ range (2*p) :=
    fun _ hi => mem_range.mpr (mem_extendedInputs.mp hi).1
  have m := card_sdiff_add_card_eq_card sub
  rw [card_range] at m
  have mul := congrArg (· * p) m
  rw [add_mul,mul_assoc] at mul
  obtain ⟨e,m'⟩ := extended_size p a
  rw [e,m'] at cost mul
  have := two_mul_choose_two_add p
  split at mul <;> rename_i l
  · rw [ite_eq_left l] at cost
    simp only [add_mul,mul_add,one_mul,mul_one] at cost mul
    omega
  · rw [ite_eq_right l] at cost
    omega

end SymFun.HookRibbon.Circle
