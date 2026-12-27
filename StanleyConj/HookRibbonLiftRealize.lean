import StanleyConj.HookRibbonLiftBlanks

/-!
# Realization of the crossing diagram over prescribed sites

This proves the existence of the two reduced grid words with common
orders on shortest paths in *Interval bounds and changes of matching in
the hook degeneration*, unpublished `bdd_circular_intervals.md` at
`52e4bc7`, Theorem 2, §5, before the length calculation. The statement
includes the two rank sums of GPT Astra 6.3, *A Boolean interval
partition of the residual circular complex*, unpublished
`residual_tour.md` at `786eebf`, §4, Lemma 5.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a b i j k : ℕ} {P S T : Finset (LSite p)} {E : Perm ℕ}

/-- The two common orders give actual forward lists with the
prescribed partners, halves and physical threshold comparisons.
The resulting cut is shortest for these data. -/
theorem cutLists_of_orders {w : Bool → ℕ → ℕ} (ord : ∀ c, TargetOrder P a E c (w c))
    (fix : ∀ z, 2*p ≤ z → E z = z) (fixed : ∀ z < p, z ≠ a → E z = p+z) :
    ∃ σ τ, CutOrders p a E σ τ ∧ ShortCut p E σ ∧
      PrefixLE p σ (exits P false) ∧ PrefixLE p τ (exits P true) := by
  let σ := (Equiv.ofBijective (atFront p w) (atFront_bij ord)).symm
  have front (i : ℕ) : σ.symm i = atFront p w i := rfl
  have out (i : ℕ) (hi : 2*p ≤ i) : σ i = i := by
    apply σ.symm.injective
    rw [symm_apply_apply,front,atFront,ite_eq_right (by omega),ite_eq_right (by omega)]
  refine ⟨σ,cutList p E σ true,cutOrders_of_front ord fix fixed out front,?_,
    cutList_prefix ord fix out front false,cutList_prefix ord fix out front true⟩
  intro u v uv hv ev same
  exact cutList_shortest ord fix out front uv hv ev same

/-- **Shortest grid realization of the crossing diagram.** Two
different available resolutions suffice to realize the three
interleaving pairs over the prescribed sites. The contact count
is exact in terms of the two forward inversion counts. -/
theorem SixEnds.realization (h : SixEnds p E i j k)
    (hi : onLine p a i) (hj : onLine p a j) (hk : onLine p a k)
    (hs : S ∈ supports p a b) (ht : T ∈ supports p a b)
    (subS : P ⊆ S) (subT : P ⊆ T) (diff : label S ≠ label T)
    (s : IsResolution E (exitPos S) i j k) (t : IsResolution E (exitPos T) i j k) :
    ∃ R, P ⊆ R ∧ OrderedEnds p a (pos (R.disjSum R) false) ∧ exitPos R = E ∧
      ∃ σ τ, CutOrders p a E σ τ ∧ ShortCut p E σ ∧
        R.card + inversions σ (2*p) + inversions τ (2*p) = 2*(p*p) := by
  obtain ⟨fix,fixed⟩ := fixed_of_resolution hi hj hk hs s
  choose w hw using h.target_orders hi hj hk hs ht subS subT diff s t
  obtain ⟨σ,τ,cut,short,l,r⟩ := cutLists_of_orders hw fix fixed
  obtain ⟨R,sub,ord,eq,size⟩ :=
    cut.realize l r (cut.first_order short) (cut.second_order short)
  exact ⟨R,sub,ord,eq,σ,τ,cut,short,size⟩

/-- The transposition for a specified resolution exchanges two
different interleaving inputs from the extended line. -/
theorem SixEnds.switch_pair (h : SixEnds p E i j k)
    (hi : onLine p a i) (hj : onLine p a j) (hk : onLine p a k)
    (s : IsResolution E (exitPos S) i j k) :
    ∃ u v, onLine p a u ∧ onLine p a v ∧ u ≠ v ∧
      ¬ uncrossed (Xcoord p u) (Ycoord p (E u)) (Xcoord p v) (Ycoord p (E v)) ∧
      (swap u v).trans E = exitPos S := by
  obtain ⟨x,y,z⟩ := h.crossings
  unfold SixEnds at h
  dsimp only at h
  rcases s with e|e|e
  · exact ⟨i,j,hi,hj,fun e => by subst j; omega,x,e.symm⟩
  · exact ⟨i,k,hi,hk,fun e => by subst k; omega,y,e.symm⟩
  · exact ⟨j,k,hj,hk,fun e => by subst k; omega,z,e.symm⟩

/-- Reduction of the common ridge over prescribed sites to the
length bound of §5. The remaining bound involves only two abstract
permutations of the frontier and the matching. It has no dependence
on the positions of the prescribed sites. -/
theorem SixEnds.ridge_of_length (h : SixEnds p E i j k)
    (hi : onLine p a i) (hj : onLine p a j) (hk : onLine p a k)
    (hs : S ∈ supports p a b) (ht : T ∈ supports p a b)
    (subS : P ⊆ S) (subT : P ⊆ T) (diff : label S ≠ label T)
    (s : IsResolution E (exitPos S) i j k) (t : IsResolution E (exitPos T) i j k)
    (cost : ∀ σ τ, CutOrders p a E σ τ → ShortCut p E σ →
      S.card + inversions σ (2*p) + inversions τ (2*p) ≤ 2*(p*p)+1) :
    ∃ U ∈ supports p a b, ∃ V ∈ supports p a b, label U = label S ∧ label V = label T ∧
      P ⊆ U ∧ P ⊆ V ∧ U ≠ V ∧ (U ∩ V).card + 1 = V.card := by
  obtain ⟨R,sub,ord,eq,σ,τ,cut,short,size⟩ :=
    h.realization hi hj hk hs ht subS subT diff s t
  have bound := cost _ _ cut short
  obtain ⟨u,v,hu,hv,uv,c,e⟩ := h.switch_pair hi hj hk s
  obtain ⟨x,y,hx,hy,xy,d,f⟩ := h.switch_pair hi hj hk t
  subst E
  exact lift_common_ridge hs ht diff sub (by omega) ord hu hv hx hy uv xy c d e f

end SymFun.HookRibbon.Circular.Tours
