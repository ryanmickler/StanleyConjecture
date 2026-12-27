import StanleyConj.HookRibbonLiftLength

/-!
# Single-side lifting of a change of label over prescribed contacts

This proves the sufficiency direction of *Interval bounds and changes of
matching in the hook degeneration*, unpublished
`bdd_circular_intervals.md` at `52e4bc7`, Theorem 2, §5, for two
available labels. It also proves the corresponding common-ridge
assertion of GPT Astra 6.3, *A Boolean interval partition of the
residual circular complex*, unpublished `residual_tour.md` at `786eebf`,
§4, Lemma 5, starting with the two resolutions rather than the geometric
criterion for lying on one stratum.

The letters are in the local order on a single side. The cut is
before X₀. In particular the endpoints X₀ and Y₀ can be paired on a
residual label. When the two witnesses are available the other
arcs automatically satisfy the gap condition, by `SixEnds.unchanged`.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv Connected Relation

variable {p a b i j k : ℕ} {P S T : Finset (LSite p)} {E : Perm ℕ}

/-- **Single-side lifting for a change of label.** Suppose two largest
supports containing `P` give distinct resolutions of the diameters on
six alternating positions. Then the same labels have representatives
above `P` sharing a ridge. This holds for both rank sums, including
perfect physical labels, without a connectivity or length hypothesis. -/
theorem SixEnds.common_ridge (h : SixEnds p E i j k)
    (hi : onLine p a i) (hj : onLine p a j) (hk : onLine p a k)
    (hs : S ∈ supports p a b) (ht : T ∈ supports p a b)
    (subS : P ⊆ S) (subT : P ⊆ T) (diff : label S ≠ label T)
    (s : IsResolution E (exitPos S) i j k) (t : IsResolution E (exitPos T) i j k) :
    ∃ U ∈ supports p a b, ∃ V ∈ supports p a b, label U = label S ∧ label V = label T ∧
      P ⊆ U ∧ P ⊆ V ∧ U ≠ V ∧ (U ∩ V).card + 1 = V.card := by
  obtain ⟨R,_,ord,eq,_⟩ := h.realization hi hj hk hs ht subS subT diff s t
  exact h.ridge_of_length hi hj hk hs ht subS subT diff s t
    (fun _ _ => h.length_bound hi hj hk hs ht diff s t ord eq)

/-- The two original witnesses can first move within their respective
fixed-label families above `P`. Between the resulting representatives
only one site exchange is needed to change the label. -/
theorem SixEnds.lift_paths (h : SixEnds p E i j k)
    (hi : onLine p a i) (hj : onLine p a j) (hk : onLine p a k)
    (hs : S ∈ supports p a b) (ht : T ∈ supports p a b)
    (subS : P ⊆ S) (subT : P ⊆ T) (diff : label S ≠ label T)
    (s : IsResolution E (exitPos S) i j k) (t : IsResolution E (exitPos T) i j k) :
    ∃ U ∈ supports p a b, ∃ V ∈ supports p a b, label U = label S ∧ label V = label T ∧
      P ⊆ U ∧ P ⊆ V ∧ U ≠ V ∧ (U ∩ V).card + 1 = V.card ∧
      ReflTransGen (LabelAdj a b P (label S)) S U ∧
      ReflTransGen (LabelAdj a b P (label T)) V T := by
  obtain ⟨U,hu,V,hv,u,v,su,sv,ne,card⟩ := h.common_ridge hi hj hk hs ht subS subT diff s t
  exact ⟨U,hu,V,hv,u,v,su,sv,ne,card,fixed_label_connected hs hu subS su rfl u,
    fixed_label_connected hv ht sv subT v rfl⟩

end SymFun.HookRibbon.Circular.Tours
