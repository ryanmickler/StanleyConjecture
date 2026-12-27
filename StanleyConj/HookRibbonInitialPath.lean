import StanleyConj.HookRibbonInitialChain

/-!
# The mixed obstruction on an interval of size one

Codex, `bdd_circular_chains.md` §2, Lemma 3, at 52e4bc7. For two
singleton chains the contraction is one entry of a square-zero equation.
Among the allowed middle indices, the first index leads by the endpoint
comparison. This proves the mixed containment for such pairs without any
hypothesis about the initial ideal.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial
open scoped MonomialOrder

variable {p a b : ℕ}

/-- Exponent of a two-step path from `u` via `i` to `v`, with outgoing
colour `t` at the middle index. -/
def pathExponent (pos t : Bool) (u i v : Fin p) : NCoord p →₀ ℕ :=
  Finsupp.single (lineEntry pos t i v) 1 + Finsupp.single (lineEntry pos (!t) u i) 1

/-- Both edges lie on the line precisely on the indicated interval of
possible middle indices. -/
theorem pathExponent_onLine (pos t : Bool) (u i v : Fin p) :
    OnLine pos (pathExponent pos t u i v) ↔
      i.val + t.toNat ≤ v.val ∧ u.val + (!t).toNat ≤ i.val := by
  simp [OnLine, pathExponent, Finsupp.support_add_eq_union, lineEntry_on_iff]

/-- A path's signed distance is independent of its middle index. -/
theorem pathExponent_signedLength (pos t : Bool) (u i j v : Fin p) :
    signedLength pos (pathExponent pos t u i v) =
      signedLength pos (pathExponent pos t u j v) := by
  simp only [pathExponent, signedLength, map_add, Finsupp.weight_single, one_smul,
    signedStep_entry]
  ring

/-- A valid path counts the middle index twice, in addition to the
two outer endpoints. -/
theorem pathExponent_count (pos t : Bool) (u i v k : Fin p)
    (h : OnLine pos (pathExponent pos t u i v)) :
    endpointCount k (pathExponent pos t u i v) =
      ((if u = k then 1 else 0) + (if v = k then 1 else 0)) +
        (if i = k then 2 else 0) := by
  obtain ⟨h₁,h₂⟩ := (pathExponent_onLine pos t u i v).mp h
  simp only [pathExponent, endpointCount, map_add, Finsupp.weight_single, one_smul,
    endpointMultiplicity, lineArrow_entry pos t _ _ h₁, lineArrow_entry pos (!t) _ _ h₂]
  change ((if i = k then 1 else 0) + (if v = k then 1 else 0)) +
    ((if u = k then 1 else 0) + (if i = k then 1 else 0)) = _
  split_ifs <;> decide

/-- An entry of the matrix product has a unique maximal term whenever
a path exists. It uses the least allowed middle index. -/
theorem pathExponent_lt (m : MonomialOrder.{0,0} (NCoord p)) (pos t : Bool)
    (u i j v : Fin p) (hu : u.val + (!t).toNat = i.val) (hv : i.val + t.toNat ≤ v.val)
    (hj : j ≠ i) :
    pathExponent pos t u j v ≺[chainOrderWith m] pathExponent pos t u i v := by
  have hd : (pathExponent pos t u j v).degree = (pathExponent pos t u i v).degree := by
    simp [pathExponent, Finsupp.degree_single]
  have hi := (pathExponent_onLine pos t u i v).mpr ⟨hv,hu.le⟩
  have hs := pathExponent_signedLength pos t u j i v
  by_cases hx : OnLine pos (pathExponent pos t u j v)
  · have hij : i < j := lt_of_le_of_ne
      (Fin.le_def.mpr (hu.symm.trans_le ((pathExponent_onLine pos t u j v).mp hx).2)) hj.symm
    rw [(signedLength_eq_iff pos _).mpr hi, (signedLength_eq_iff pos _).mpr hx] at hs
    apply (chainOrderWith_lt_iff m _ _).mpr
    refine .inr ⟨hd, .inr ⟨by exact_mod_cast hs, .inl ⟨j, ?_, ?_⟩⟩⟩
    · intro k hk
      rw [pathExponent_count _ _ _ _ _ _ hx, pathExponent_count _ _ _ _ _ _ hi,
        ite_eq_right hk.ne, ite_eq_right (hij.trans hk).ne]
    · rw [pathExponent_count _ _ _ _ _ _ hi, pathExponent_count _ _ _ _ _ _ hx,
        ite_eq_right hij.ne, ite_eq_left rfl]
      omega
  · exact precedes_of_offLine m hd hs hx hi

/-- One summand in a square-zero equation. -/
def pathTerm (pos t : Bool) (u i v : Fin p) : MvPolynomial (NCoord p) ℂ :=
  X (lineEntry pos t i v) * X (lineEntry pos (!t) u i)

/-- The square-zero equation on either oriented line lies in the
scheme fibre by the universal product equations. Negative indexing
permutes the summation by reversal. -/
theorem pathSum_mem_fibre (pos t : Bool) (u v : Fin (a+b+1)) :
    (∑ i, pathTerm pos t u i v) ∈ Pivot.fibreIdeal a b := by
  cases pos <;> cases t
  · have he : (∑ i, pathTerm false false u i v) =
        (Pivot.second (a+b+1) * Pivot.first (a+b+1)) v.rev u.rev := by
      rw [Matrix.mul_apply]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl
    rw [he]
    exact (Pivot.products_mem v.rev u.rev).2
  · have he : (∑ i, pathTerm false true u i v) =
        (Pivot.first (a+b+1) * Pivot.second (a+b+1)) v.rev u.rev := by
      rw [Matrix.mul_apply]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl
    rw [he]
    exact (Pivot.products_mem v.rev u.rev).1
  · exact (Pivot.products_mem v u).1
  · exact (Pivot.products_mem v u).2

/-- The full sum over middle indices belongs to the reduced ideal
on either line by inclusion of the scheme fibre ideal. -/
theorem pathSum_mem (pos t : Bool) (u v : Fin (a+b+1)) :
    (∑ i, pathTerm pos t u i v) ∈ Zideal a b :=
  pivotFibre_le_Zideal a b (pathSum_mem_fibre pos t u v)

/-- The product equation is monic and its leading exponent is the
first two-step path. This argument works for every final tie order. -/
theorem pathSum_initial (m : MonomialOrder.{0,0} (NCoord p)) (pos t : Bool)
    (u i v : Fin p) (hu : u.val + (!t).toNat = i.val) (hv : i.val + t.toNat ≤ v.val) :
    (chainOrderWith m).degree (∑ j, pathTerm pos t u j v) = pathExponent pos t u i v ∧
    (chainOrderWith m).Monic (∑ j, pathTerm pos t u j v) := by
  let M := chainOrderWith m
  have hm : M.Monic (pathTerm pos t u i v) := M.monic_X.mul M.monic_X
  have hd (j) : M.degree (pathTerm pos t u j v) = pathExponent pos t u j v := by
    rw [pathTerm, M.degree_mul (X_ne_zero _) (X_ne_zero _), M.degree_X, M.degree_X]
    rfl
  have hlt : M.degree (∑ j ∈ univ.erase i, pathTerm pos t u j v) ≺[M]
      M.degree (pathTerm pos t u i v) := by
    apply lt_of_le_of_lt M.degree_sum_le
    have hb : ⊥ < M.toSyn (M.degree (pathTerm pos t u i v)) := by
      rw [M.bot_eq_zero, M.toSyn_lt_iff_ne_zero, hd]
      intro he
      have := congrArg Finsupp.degree ((M.toSyn_eq_zero_iff _).mp he)
      simp [pathExponent, Finsupp.degree_single] at this
    apply (Finset.sup_lt_iff hb).mpr
    intro j hj
    rw [hd, hd]
    exact pathExponent_lt m pos t u i j v hu hv (mem_erase.mp hj).1
  rw [← add_sum_erase _ _ (mem_univ i), M.degree_add_of_lt hlt]
  exact ⟨hd i, (M.leadingCoeff_add_of_lt hlt).trans hm⟩

/-- The interval violation for two singleton chains forces the incoming
edge to be the nearest neighbour ending at the outgoing source. -/
theorem Violates.singletons {t : Bool} {x y : LSite p} (hy : y.col = !t)
    (h : Violates t {x} {y}) :
    y.tgt = x.src ∧ y.src.val + (!t).toNat = x.src.val := by
  have hu := h x.src.val (by simp) y.tgt.val (by simp)
  have hv := h (y.src.val + (if t then 0 else 1)) (by simp) x.src.val (by simp)
  have hw : y.src.val + y.col.toNat ≤ y.tgt.val := y.property
  rw [hy] at hw
  simp only [card_singleton] at hu hv
  have he : (!t).toNat = if t then 0 else 1 := by cases t <;> rfl
  rw [← he] at hv
  exact ⟨Fin.ext (by omega), by omega⟩

/-- Any monomial supported on a forbidden pair of singleton chains
and possibly other sites occurs as the leading monomial of an element
of `Pivot.fibreIdeal`. The entries can have arbitrary positive multiplicities. -/
theorem exists_degree_of_singleton_violation_fibre {pos t : Bool} {d : NCoord (a+b+1) →₀ ℕ}
    {x y : LSite (a+b+1)} (hx : x.col = t) (hy : y.col = !t)
    (hs : ({x,y} : Finset _) ⊆ lineSupport pos d) (h : Violates t {x} {y}) :
    ∃ f ∈ Pivot.fibreIdeal a b, f ≠ 0 ∧ (chainOrder (a+b+1)).degree f = d := by
  obtain ⟨he,hu⟩ := h.singletons hy
  have hv : x.src.val + t.toNat ≤ x.tgt.val := hx ▸ x.property
  have hd := pathSum_initial (KrullAux.someMonomialOrder _) pos t y.src x.src x.tgt hu hv
  have hne : x ≠ y := by
    intro e
    have := hx.symm.trans ((congrArg LSite.col e).trans hy)
    cases t <;> contradiction
  refine exists_degree_of_le (chainOrder _) (pathSum_mem_fibre pos t y.src x.tgt) hd.2.ne_zero ?_
  refine hd.1.le.trans (le_trans (le_of_eq ?_) (lineExponent_le hs))
  rw [lineExponent, sum_insert (by simp [hne]), sum_singleton, pathExponent]
  have ex : lineEntry pos t x.src x.tgt = lineCoord pos x := hx ▸ lineEntry_site pos x
  have ey : lineEntry pos (!t) y.src x.src = lineCoord pos y := by
    rw [← hy, ← he]
    exact lineEntry_site pos y
  rw [ex, ey]

/-- Any monomial supported on a forbidden pair of singleton chains
and possibly other sites occurs as the leading monomial of an element
of `Zideal`. The entries can have arbitrary positive multiplicities. -/
theorem exists_degree_of_singleton_violation {pos t : Bool} {d : NCoord (a+b+1) →₀ ℕ}
    {x y : LSite (a+b+1)} (hx : x.col = t) (hy : y.col = !t)
    (hs : ({x,y} : Finset _) ⊆ lineSupport pos d) (h : Violates t {x} {y}) :
    ∃ f ∈ Zideal a b, f ≠ 0 ∧ (chainOrder (a+b+1)).degree f = d := by
  obtain ⟨f,hf,hn,he⟩ := exists_degree_of_singleton_violation_fibre hx hy hs h
  exact ⟨f, pivotFibre_le_Zideal a b hf, hn, he⟩

end SymFun.HookRibbon.Circular
