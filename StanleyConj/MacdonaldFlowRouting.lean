import StanleyConj.MacdonaldFlowReduction
import StanleyConj.MacdonaldFlowClearing

/-!
# Removing the direct mask from a flow fibre

The direct choices act by exterior shifts, even if the remaining routing
on its own does not admit a bounded return table. We use the image of all
feasible flows under erasing the direct mask. The cuts test only the total
margins, so every routing at the specified through margins can be restored
with any one feasible mask there.
-/

noncomputable section

open Finset SymFun UnionCorr EnumerativeCombinatorics

namespace MacdonaldFlow.Cone

variable {n R s : ℕ}

/-- Replace the direct coordinates by a mask in source, sink, level order. -/
def put (m : Label n s → ℤ) (f : Flow n R s) : Flow n R s
  | .inr (.inr (.inr e)) => m e
  | e => f e

/-- Only the last mask matters. -/
@[simp] theorem put_put (m m' : Label n s → ℤ) (f : Flow n R s) :
    put m (put m' f) = put m f := by
  funext e
  rcases e with _ | _ | _ | _ <;> rfl

/-- Restoring the original mask recovers every coordinate. -/
@[simp] theorem put_self (f : Flow n R s) : put (fibre f).1 f = f := by
  funext e
  rcases e with _ | _ | _ | _ <;> rfl

/-- The margins split into the boundary arrays and the direct entries. -/
theorem margins_put (m : Label n s → ℤ) (f : Flow n R s) :
    margins (put m f) =
      (fun i => (∑ k : Fin R, f (.inr (.inl (k,i)))) + ∑ j, ∑ a, m (j,i,a),
       fun j => (∑ k : Fin R, f (.inl (j,k))) + ∑ i, ∑ a, m (j,i,a)) := by
  apply Prod.ext <;> funext i <;>
    simp only [margins, sum_filter, Forward, Fintype.sum_sum_type, Fintype.sum_prod_type] <;>
    simp [graph, put]

/-- The through margins of a masked flow are those of its routing alone. -/
theorem through_put (m : Label n s → ℤ) (f : Flow n R s) :
    through (fibre (put m f)) = margins (put 0 f) := by
  have h : (fibre (put m f)).1 = m := rfl
  unfold through
  rw [h]
  change (fun i => (margins (put m f)).1 i - _, fun j => (margins (put m f)).2 j - _) = _
  rw [margins_put, margins_put]
  simp

/-- Erasing the original mask computes the through margins. -/
theorem margins_erase (f : Flow n R s) : margins (put 0 f) = through (fibre f) := by
  simpa using (through_put (fibre f).1 f).symm

/-- The mask does not affect the equations at any intermediate vertex. -/
theorem conserved_put {f : Flow n R s} (hf : Conserved (intVec f))
    (m : Label n s → ℤ) : Conserved (intVec (put m f)) := by
  intro k
  specialize hf k
  simp only [outflow, inflow, sum_filter, Forward, Fintype.sum_sum_type, Fintype.sum_prod_type]
    at hf ⊢
  simpa [graph, intVec, put] using hf

/-- Feasibility is preserved when replacing a mask by any mask known to occur
with the same through margins. This uses the cut criterion for total margins. -/
theorem put_mem {f g : Flow n R s} (hf : f ∈ flows n R s) (hg : g ∈ flows n R s)
    (he : through (fibre f) = through (fibre g)) :
    put (fibre g).1 f ∈ flows n R s := by
  have hu := ((mem_flows_iff_cuts f).mp hf).1
  obtain ⟨hv, hc⟩ := (mem_flows_iff_cuts g).mp hg
  have hm : margins (put (fibre g).1 f) = margins g := congrArg Prod.snd
    (fibre_eq_of_through ((through_put _ f).trans ((margins_erase f).trans he)) rfl)
  rw [mem_flows_iff_cuts]
  refine ⟨⟨?_, hv.2.1, conserved_put hu.2.2 _⟩, ?_⟩
  · rintro (x | x | x | x)
    · exact hu.1 (.inl x)
    · exact hu.1 (.inr (.inl x))
    · exact hu.1 (.inr (.inr (.inl x)))
    · exact hv.1 (.inr (.inr (.inr x)))
  · have hs (x : Flow n R s) : sinkMargin (intVec x) = fun i => ((margins x).1 i : ℝ) := by
      funext i
      simp [sinkMargin, inflow, intVec, margins]
    have ht (x : Flow n R s) : sourceMargin (intVec x) = fun i => ((margins x).2 i : ℝ) := by
      funext i
      simp [sourceMargin, outflow, intVec, margins]
    rw [hs, ht, hm, ← hs, ← ht]
    exact hc

/-- The list of routings at a fixed through margin, with no multiplicity
for the masks or return tables witnessing feasibility. -/
def routings (n R s : ℕ) (m : Margins n) :=
  ((flows n R s).image (put 0)).filter fun f => margins f = m

/-- At any feasible fibre, deleting the direct mask gives precisely the
routing list at its through margins. The summand may remember the mask. -/
theorem sum_routings {b : Fibre n s}
    (hb : b ∈ (flows n R s).image fibre) (v : Flow n R s → QQt) :
    ∑ f ∈ flows n R s with fibre f = b, v f =
      ∑ g ∈ routings n R s (through b), v (put b.1 g) := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  refine sum_bij' (fun f _ => put 0 f) (fun g _ => put (fibre x).1 g) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨hf, he⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_image_of_mem _ hf, by rw [margins_erase, he]⟩
  · intro g hg
    obtain ⟨hg, he⟩ := mem_filter.mp hg
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
    rw [put_put]
    exact mem_filter.mpr ⟨put_mem hf hx (by rwa [← margins_erase]),
      fibre_eq_of_through ((through_put _ f).trans he) rfl⟩
  · intro f hf
    rw [put_put, ← (mem_filter.mp hf).2, put_self]
  · intro g hg
    obtain ⟨f, _, rfl⟩ := mem_image.mp (mem_filter.mp hg).1
    rw [put_put, put_put]
  · intro f hf
    rw [put_put, ← (mem_filter.mp hf).2, put_self]

/-- The clearing choices do not enter the block weights. -/
theorem throughput_erase (f : Flow n R s) (k : Fin R) :
    throughput (put 0 f) k = throughput f k := by
  refine sum_congr rfl ?_
  intro e he
  have h := (mem_filter.mp he).2
  rcases e with e | e | e | e
  · rfl
  · rfl
  · rfl
  · cases h

/-- The mask factor in the edge weights, without the node monomials. -/
def maskScalar (f : Flow n R s) : QQt :=
  ∏ e : Label n s, if directBits f e then -(u ^ e.2.2.val) else 1

/-- Direct entries of feasible integral flows are binary. -/
theorem bit_eq {f : Flow n R s} (hf : f ∈ flows n R s) (e : Label n s) :
    (if directBits f e then (1 : ℤ) else 0) = (fibre f).1 e := by
  have h := ((mem_flows_iff_cuts _).mp hf).1
  obtain ⟨j,i,p⟩ := e
  have hlo : 0 ≤ f (direct j i p) := by simpa [intVec] using h.1 (direct j i p)
  have hhi : f (direct j i p) ≤ 1 := by
    have hp := h.2.1 j i p
    unfold intVec at hp
    exact_mod_cast hp
  change (if directBits f (j,i,p) then (1 : ℤ) else 0) = f (direct j i p)
  simp only [directBits, decide_eq_true_eq]
  split <;> omega

/-- Erasing the direct edges splits off their signs and level powers,
independently of the elementary word. -/
theorem wordWeight_split {f : Flow n R s} (hf : f ∈ flows n R s) (κ : YoungDiagram) :
    wordWeight κ f = wordWeight κ (put 0 f) * maskScalar f := by
  have hp : (∏ e, edgeWeight κ e (f e)) =
      (∏ e, edgeWeight κ e (put 0 f e)) * maskScalar f := by
    simp only [Fintype.prod_sum_type, put, maskScalar]
    have hd : (∏ e : Label n s, edgeWeight (n := n) (R := R) (s := s) κ
        (.inr (.inr (.inr e))) (f (.inr (.inr (.inr e))))) = maskScalar f := by
      apply prod_congr rfl
      rintro ⟨j,i,p⟩ _
      change edgeWeight κ (direct j i p) ((fibre f).1 (j,i,p)) = _
      rw [← bit_eq hf]
      cases he : directBits f (j,i,p) <;> simp [edgeWeight, direct]
    rw [hd]
    have hz (e : Label n s) :
        edgeWeight (n := n) (R := R) (s := s) κ (.inr (.inr (.inr e))) ((0 : Label n s → ℤ) e)
          = 1 := by simp [edgeWeight]
    simp only [hz, prod_const_one, mul_one, mul_assoc, maskScalar]
  simp only [wordWeight, activeCount, throughput_erase, hp]
  split <;> ring

/-- Physical weights of occupied direct slots are the signed torus characters
of the corresponding exterior generators. -/
def character (p : ℕ × Weight) : QQt :=
  (-1)^p.1 * macQ ^ p.2 .e1 * macT⁻¹ ^ p.2 .e2

/-- Characters convert addition of refined shifts to multiplication. -/
theorem character_add (p q : ℕ × Weight) :
    character (p+q) = character p * character q := by
  simp only [character, Prod.fst_add, Prod.snd_add, Finsupp.add_apply, pow_add,
    zpow_add₀ macQ_ne_zero, zpow_add₀ (inv_ne_zero macT_ne_zero)]
  ring

/-- Character of a single direct generator, using the physical column numbers. -/
theorem character_slot (ν lam : YoungDiagram) (e : Label (growingColumns ν lam) s) :
    character (1, addDeg (directWeight ν lam e)) =
      -(u ^ e.2.2.val) * (Znode ν lam e.2.1 * Xnode ν lam e.1) := by
  simp [character, directWeight, addDeg, Znode, Xnode, u, wt2_e1, wt2_e2,
    zpow_add₀ macQ_ne_zero, zpow_sub₀ macQ_ne_zero,
    zpow_add₀ (inv_ne_zero macT_ne_zero), zpow_sub₀ (inv_ne_zero macT_ne_zero)]
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  field_simp
  ring

/-- The direct contribution includes the node monomials and the level signs. -/
theorem character_mask {ν lam : YoungDiagram} {f : Flow (growingColumns ν lam) R s}
    (hf : f ∈ flows (growingColumns ν lam) R s) :
    character (maskShift ν lam (fibre f)) =
      maskScalar f * kernel (Xnode ν lam) (Znode ν lam)
        (margins (directFlow (directBits f) : Flow _ R _)) := by
  let M := univ.filter fun e => (fibre f).1 e ≠ 0
  have hm (S : Finset (Label (growingColumns ν lam) s)) :
      character (S.card, ∑ e ∈ S, addDeg (directWeight ν lam e)) =
        ∏ e ∈ S, -(u ^ e.2.2.val) * (Znode ν lam e.2.1 * Xnode ν lam e.1) := by
    induction S using Finset.induction_on with
    | empty => simp [character]
    | @insert e S he ih =>
      rw [card_insert_of_notMem he, sum_insert he, prod_insert he, Nat.add_comm,
        ← character_slot, ← ih, ← character_add]
      rfl
  rw [maskShift, hm M, direct_kernel, maskScalar, ← prod_mul_distrib]
  unfold M
  rw [prod_filter]
  refine prod_congr rfl fun e _ => ?_
  rw [← bit_eq hf]
  cases (directBits f e) <;> simp

variable {μ ν lam : YoungDiagram}

/-- The two factors of a flow monomial split because its margins are sums
of nonnegative routing and direct margins. -/
theorem kernel_split {f : Flow n R s} (hf : f ∈ flows n R s) (X Z : Fin n → QQt) :
    kernel X Z (margins f) = kernel X Z (margins (put 0 f)) *
      kernel X Z (margins (directFlow (directBits f) : Flow n R s)) := by
  let g : Flow n R s := directFlow (directBits f)
  have hd : ∀ e, f e = put 0 f e + g e := by
    rintro (e | e | e | e)
    · exact (add_zero _).symm
    · exact (add_zero _).symm
    · exact (add_zero _).symm
    · rw [show put 0 f (.inr (.inr (.inr e))) = 0 from rfl, zero_add]
      exact (bit_eq hf e).symm
  have hz (e) : 0 ≤ put 0 f e := by
    have h : 0 ≤ f e := by simpa [intVec] using ((mem_flows_iff_cuts _).mp hf).1.1 e
    rcases e with e | e | e | e
    · exact h
    · exact h
    · exact h
    · exact le_rfl
  have hn (e) : 0 ≤ g e := by
    simpa [intVec, g] using ((mem_flows_iff_cuts _).mp
      (directFlow_mem (R := R) (directBits f))).1.1 e
  have he (S : Finset (Forward n R s)) (x : QQt) :
      x ^ (∑ e ∈ S, f e).toNat =
      x ^ (∑ e ∈ S, put 0 f e).toNat * x ^ (∑ e ∈ S, g e).toNat := by
    rw [sum_congr rfl (fun e (_ : e ∈ S) => hd e), sum_add_distrib,
      Int.toNat_add (sum_nonneg fun e _ => hz e) (sum_nonneg fun e _ => hn e), pow_add]
  simp only [kernel, margins, he, prod_mul_distrib, g]
  ring

/-- The signed physical summand factors pointwise. The remaining routing is
evaluated without any restriction on its own return table. -/
theorem physicalSummand_split (P : YoungDiagram → SymFun QQt)
    {f : TripleForward μ ν lam → ℤ}
    (hf : f ∈ flows (growingColumns ν lam) (μ.size - μ.length) (μ.colLen 1)) :
    physicalSummand P μ ν lam f =
      physicalSummand P μ ν lam (put 0 f) * character (maskShift ν lam (fibre f)) := by
  unfold physicalSummand signedWeight
  rw [character_mask hf, kernel_split hf]
  simp_rw [wordWeight_split hf, ← mul_assoc, ← sum_mul]
  ring

/-- The physical kernel coefficient with fixed through margins, before
multiplication by any direct factors. -/
def routingSum (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram)
    (m : Margins (growingColumns ν lam)) : QQt :=
  ∑ g ∈ routings (growingColumns ν lam) (μ.size - μ.length) (μ.colLen 1) m,
    physicalSummand P μ ν lam g

/-- For a feasible fibre b, set the direct entries to zero and subtract
their source and sink totals from the margins. This gives a bijection
with the routings at `through b`. The routing need not have a feasible
return table of its own. Restoring the fixed mask multiplies each
summand by the same signed character `character (maskShift ν lam b)`.
Thus all feasible masks with these through margins share one routing
sum, as in §2 of `aad9254:notes/macdonald_flow_stabilization.md`. -/
theorem fibreSum_eq_routingSum (P : YoungDiagram → SymFun QQt)
    {b : Fibre (growingColumns ν lam) (μ.colLen 1)} (hb : b ∈ fibres μ ν lam) :
    fibreSum P μ ν lam b =
      routingSum P μ ν lam (through b) * character (maskShift ν lam b) := by
  unfold fibreSum
  let g (f : TripleForward μ ν lam → ℤ) :=
    physicalSummand P μ ν lam (put 0 f) * character (maskShift ν lam b)
  trans ∑ f ∈ flows (growingColumns ν lam) (μ.size - μ.length) (μ.colLen 1) with fibre f = b, g f
  · refine sum_congr rfl fun f hf => ?_
    obtain ⟨hf, he⟩ := mem_filter.mp hf
    rw [physicalSummand_split P hf, he]
  · rw [sum_routings hb, routingSum, sum_mul]
    refine sum_congr rfl fun f hf => ?_
    obtain ⟨x, _, rfl⟩ := mem_image.mp (mem_filter.mp hf).1
    simp only [g, put_put]

end MacdonaldFlow.Cone
