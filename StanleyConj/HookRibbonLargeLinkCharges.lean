import StanleyConj.HookRibbonLargeLinkArcSums
import StanleyConj.HookRibbonLargeLinkRim

/-!
# Endpoint sums for the two-disk argument

For GPT Astra 6.3, *Integral mixed differences for every hook by a
shelling of the circular complex*, `mixed_hook_tours.md` at `6a9e64d`,
§6, and *A Boolean interval partition of the residual circular complex*,
`residual_tour.md` at `559f43b`, §5 (unpublished). The original slot
permutation preserves the projected name until reaching a named input.
Thus on each inactive arc the endpoint weights are opposite. On the
three active arcs we get the six distinct exterior labels.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.Tours.LargeLink.SplitReturn

open Finset Boundary Hexagon Triple

variable {p a b : ℕ} {T : Finset (Site p)} {X : Finset (Finset (Site p))}
  {d : Bool → ℕ → Bool × ℕ} {s : Bool} (A : SplitReturn X T d) (H : Triple T s a b)

/-- The names on the chosen side read exactly the inputs of its
three comparisons, in the specified order. -/
def Aligned : Prop := ∀ k, readSlot (A.names.slot (s,k)) = (s,H.idx k)

/-- The summand at one input and its original output. -/
def endpoints (s : Bool) (w : Input → ℤ) (f : ℕ → ℤ) (i : ℕ) :=
  A.enter s w i * f (Xcoord p i) + A.leave s w (out T s i) * f (Y T s i)

/-- Endpoint weights on a named arc are read at its two named ends.
The first hit at the output belongs to the opposite side. -/
theorem active_eq (al : A.Aligned H) (w : Input → ℤ) (f : ℕ → ℤ) (k : Fin 3) :
    A.endpoints s w f (H.idx k) =
      w (s,k) * f (A.loc H (s,k)) + w (A.exterior (s,k)) * f (A.loc H (A.exterior (s,k))) := by
  have first : A.fromPair (s,H.idx k) = (s,k) := by
    rw [← al,A.from_read,A.hit.named]
  have last : A.fromPair (d s (out T s (H.idx k))) = A.exterior (s,k) := A.after_read (al k)
  have ne : (A.exterior (s,k)).1 ≠ s := A.between _
  rw [endpoints,enter,leave,first,last,A.loc_input,A.loc_output]
  simp [signed, ne]

/-- Endpoint weights on an inactive arc are opposite, since the first
hit is unchanged when passing this input. -/
theorem inactive_eq (al : A.Aligned H) (w : Input → ℤ) (f : ℕ → ℤ) {i : ℕ} (hi : i ∈ H.arcs) :
    A.endpoints s w f i = A.enter s w i * (f (Xcoord p i) - f (Y T s i)) := by
  obtain ⟨li,ni⟩ := H.mem_arcs.mp hi
  obtain ⟨z,hz⟩ := exists_read s li.1
  have miss : ∀ u, z ≠ A.names.slot u := by
    rintro ⟨t,k⟩ e
    have st : s = t := (Prod.mk.inj (hz.symm.trans
      ((congrArg readSlot e).trans (A.names.tail _)))).1
    subst t
    exact ni k (Prod.mk.inj (hz.symm.trans ((congrArg readSlot e).trans (al k)))).2
  have first : A.fromPair (s,i) = A.project z := by rw [← hz,A.from_read]
  rw [endpoints,leave,A.after_read hz,A.hit.skip _ miss,enter,first,neg_mul,mul_sub,sub_eq_add_neg]

/-- Reindexing the charged rim by all extended inputs gives exactly
the signed evaluation of the endpoints of the original word. -/
theorem total_eq (al : A.Aligned H) (w : Input → ℤ) (f : ℕ → ℤ) :
    (A.rim H).total w f = ∑ i ∈ inputs p a, A.endpoints s w f i := by
  rw [Rim.total,A.sum_names s,H.sum_arcs]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun k _ => (A.active_eq H al w f k).symm
  · exact sum_congr rfl fun _ hi => (A.inactive_eq H al w f hi).symm

/-- Reading the outside ends separates both extra positions and
lists the physical inputs and outputs by their physical index. -/
theorem outside_eq (al : A.Aligned H) (ha : a < p) (w : Input → ℤ) (f : ℕ → ℤ) :
    (A.rim H).total w f = A.enter s w a * f 0 + A.leave s w (p+a) * f 1 +
      ((∑ i ∈ range p, A.enter s w (p+i) * f (Xcoord p (p+i))) +
        ∑ j ∈ range p, A.leave s w j * f (Ycoord p j)) := by
  rw [A.total_eq H al]
  unfold endpoints Y
  rw [sum_add_distrib,sum_inputs ha,H.sum_outputs ha (fun j => A.leave s w j * f (Ycoord p j))]
  rw [show Xcoord p a = 0 by unfold Xcoord; omega,
    show Ycoord p (p+a) = 1 by unfold Ycoord; omega]
  exact add_add_add_comm _ _ _ _

end SymFun.HookRibbon.Circular.Tours.LargeLink.SplitReturn
