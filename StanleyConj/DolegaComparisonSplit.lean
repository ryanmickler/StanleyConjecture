import StanleyConj.DolegaComparisonBase

/-!
# Splitting the equations when the shifts are different

This file proves the local form of the splitting in §3 of
`notes/macdonald_cumulants/schur_positivity.md`. Over a local ring, suppose that the shifts of all
inputs have invertible differences and that each point lies, modulo the maximal ideal, on the plane
scheme of the input assigned to it. Then the evaluated equations of a group of inputs are the sum of
the equations of its inputs.

The case of two groups is the library's form of Haiman, *Hilbert schemes, polygraphs, and the
Macdonald positivity conjecture*, arXiv:math/0010246v2, Lemma 3.3.1, pp. 9–10,
https://arxiv.org/pdf/math/0010246v2#page=9, as pulled back in `StanleyConj.DolegaRefinementBinary`.
The polynomial that selects the allocation evaluates to a unit in the local ring. An induction gives
any number of inputs. The equalities are of ideals, so the quotients may have nilpotent elements,
and the numbers of labels need not be prescribed.
-/

open MvPolynomial Algebra.TensorProduct UnionCorr UnionCorr.Isospectral Dolega.Refinement
open scoped Classical TensorProduct

namespace Dolega.Moving.Comparison
noncomputable section

set_option maxSynthPendingDepth 6

variable {ι K L R : Type} [CommRing R] [Algebra ℂ R]
variable {μ ν ρ : YoungDiagram}

section Binary

variable [Fintype L] [Fintype K] [IsLocalRing R]
variable (e : Cell ρ ≃ Cell μ ⊕ Cell ν)

set_option maxHeartbeats 600000 in
/-- If each point lies on the plane scheme of its factor modulo the maximal ideal, the polynomial
that selects the allocation evaluates to a unit. -/
theorem unit_selector (p : DisjointUnionChart e →ₐ[ℂ] R)
    (a : MvPolynomial (Fin 2) (DisjointUnionChart e))
    (ha : a ∈ (disjointUnionFactors e (AlgHom.id ℂ (DisjointUnionChart e))).1)
    (hb : 1 - a ∈ (disjointUnionFactors e (AlgHom.id ℂ (DisjointUnionChart e))).2)
    (v : L → Fin 2 → R) (w : K → Fin 2 → R)
    (hv : ∀ l, (disjointUnionFactors e p).1 ≤ (IsLocalRing.maximalIdeal R).comap (eval (v l)))
    (hw : ∀ k, (disjointUnionFactors e p).2 ≤ (IsLocalRing.maximalIdeal R).comap (eval (w k))) :
    IsUnit (eval (fun x => Sum.elim v w x.1 x.2)
      (mapAlgHom p (orderedBlockDenominator (ι := L) (κ := K) e a))) := by
  let z : (L ⊕ K) × Fin 2 → R := fun x => Sum.elim v w x.1 x.2
  let h := (eval z).comp (MvPolynomial.map p.toRingHom)
  let f := orderedDisjointCoefficients (ι := L) (κ := K) e
  let b := MvPolynomial.map p.toRingHom a
  have he := disjointUnionFactors_map e (AlgHom.id ℂ (DisjointUnionChart e)) p
  rw [AlgHom.comp_id] at he
  have hl : b ∈ (disjointUnionFactors e p).1 := by
    rw [he]
    exact Ideal.mem_map_of_mem _ ha
  have hr : 1 - b ∈ (disjointUnionFactors e p).2 := by
    rw [he, ← map_one (MvPolynomial.map p.toRingHom), ← map_sub]
    exact Ideal.mem_map_of_mem _ hb
  have heval (l : L ⊕ K) :
      h (eval (fun d => X (l,d)) (MvPolynomial.map f.toRingHom a)) = eval (Sum.elim v w l) b := by
    have hc : h.comp f.toRingHom = p.toRingHom := by
      ext x
      change eval z (MvPolynomial.map p.toRingHom (C x)) = _
      rw [MvPolynomial.map_C, eval_C]
    have hx : h ∘ (fun d : Fin 2 => X (l,d)) = Sum.elim v w l := by
      funext d
      change eval z (MvPolynomial.map p.toRingHom (X (l,d))) = _
      rw [MvPolynomial.map_X, eval_X]
    rw [MvPolynomial.map_eval, MvPolynomial.map_map, hc, hx]
  have hunit {x : R} (hx : x ∈ IsLocalRing.maximalIdeal R) : IsUnit (1 - x) := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    intro hmem
    exact (IsLocalRing.maximalIdeal.isMaximal R).isPrime.one_notMem
      (sub_add_cancel (1 : R) x ▸ (IsLocalRing.maximalIdeal R).add_mem hmem hx)
  change IsUnit (h (orderedBlockDenominator e a))
  dsimp only [orderedBlockDenominator]
  rw [map_mul, IsUnit.mul_iff, map_prod, map_prod, IsUnit.prod_univ_iff, IsUnit.prod_univ_iff]
  constructor
  · intro l
    rw [map_sub, map_one, heval]
    exact hunit (hv l hl)
  · intro k
    rw [heval]
    have hm : eval (w k) (1 - b) ∈ IsLocalRing.maximalIdeal R := hw k hr
    rw [map_sub, map_one] at hm
    have ht := hunit hm
    rw [sub_sub_cancel] at ht
    exact ht

include e in
set_option maxHeartbeats 700000 in
/-- The comparison for two groups of labels in a local ring. If the plane ideal is the intersection
of two comaximal ideals and each point lies on its factor modulo the maximal ideal, the evaluated
ideal is the sum of the evaluated ideals of the two factors. -/
theorem binary_eval (p : ChartRing ρ →ₐ[ℂ] R)
    (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
    (hc : IsCoprime (chartFamilyEquiv μ p₁).1 (chartFamilyEquiv ν p₂).1)
    (he : (chartFamilyEquiv ρ p).1 = (chartFamilyEquiv μ p₁).1 ⊓ (chartFamilyEquiv ν p₂).1)
    (v : L → Fin 2 → R) (w : K → Fin 2 → R)
    (hv : ∀ l, (chartFamilyEquiv μ p₁).1 ≤ (IsLocalRing.maximalIdeal R).comap (eval (v l)))
    (hw : ∀ k, (chartFamilyEquiv ν p₂).1 ≤ (IsLocalRing.maximalIdeal R).comap (eval (w k))) :
    (orderedSpectrumFibreIdeal ρ (L ⊕ K) p).map (eval (fun x => Sum.elim v w x.1 x.2)) =
      (orderedSpectrumFibreIdeal μ L p₁).map (eval (fun x => v x.1 x.2)) ⊔
      (orderedSpectrumFibreIdeal ν K p₂).map (eval (fun x => w x.1 x.2)) := by
  obtain ⟨f, hf, hfac⟩ := exists_disjointUnionChart_of_eq_inf e p₁ p₂ p hc he
  obtain ⟨a, ha, hb⟩ := exists_disjointUnionChart_selector e
  let q := f.comp (IsScalarTower.toAlgHom ℂ (PairChartRing μ ν) (DisjointUnionChart e))
  let q₁ : ChartRing μ →ₐ[ℂ] R := q.comp includeLeft
  let q₂ : ChartRing ν →ₐ[ℂ] R := q.comp includeRight
  have hu := unit_selector e f a ha hb v w (by rw [hfac]; exact hv) (by rw [hfac]; exact hw)
  change ((chartFamilyEquiv μ q₁).1, (chartFamilyEquiv ν q₂).1) = _ at hfac
  have h₁ : q₁ = p₁ := (chartFamilyEquiv μ).injective (Subtype.ext (congrArg Prod.fst hfac))
  have h₂ : q₂ = p₂ := (chartFamilyEquiv ν).injective (Subtype.ext (congrArg Prod.snd hfac))
  let s := (mapAlgHom f) (orderedBlockDenominator (ι := L) (κ := K) e a)
  let t := eval (fun x : (L ⊕ K) × Fin 2 => Sum.elim v w x.1 x.2)
  let r : Localization.Away s →+* R := IsLocalization.Away.lift s (g := t) hu
  have hr : r.comp (algebraMap _ (Localization.Away s)) = t := IsLocalization.Away.lift_comp s hu
  have h := congrArg (Ideal.map r) (binary_on_selector (ι := L) (κ := K) e f a ha hb)
  rw [Ideal.map_map, Ideal.map_map, hr, hf, show q.comp includeLeft = p₁ from h₁,
    show q.comp includeRight = p₂ from h₂, orderedSpectrumFibreProductIdeal, Ideal.map_sup] at h
  unfold t at h
  rw [map_rename_eval, map_rename_eval] at h
  exact h

end Binary

variable (lam : ι → YoungDiagram) {A B : Finset ι} {u : ι → R} [IsLocalRing R]

/-- For two disjoint sets of inputs whose shifts have invertible differences, the evaluated ideal of
the union is the sum of the evaluated ideals of the two sets. -/
theorem split [DecidableEq ι] [Finite L] [Finite K]
    (hd : Disjoint A B) (hu : ∀ i ∈ A, ∀ j ∈ B, IsUnit (u i - u j))
    (v : L → Fin 2 → R) (w : K → Fin 2 → R)
    (hv : ∀ l, Rows.movingIdeal lam A u ≤ (IsLocalRing.maximalIdeal R).comap (eval (v l)))
    (hw : ∀ k, Rows.movingIdeal lam B u ≤ (IsLocalRing.maximalIdeal R).comap (eval (w k))) :
    equations lam (A ∪ B) u (Sum.elim v w) = equations lam A u v ⊔ equations lam B u w := by
  let := Fintype.ofFinite L
  let := Fintype.ofFinite K
  let e : Cell (Rows.rowSum lam (A ∪ B)) ≃ Cell (Rows.rowSum lam A) ⊕ Cell (Rows.rowSum lam B) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
      change (Rows.rowSum lam (A ∪ B)).size = (Rows.rowSum lam A).size + (Rows.rowSum lam B).size
      simp only [Rows.size_rowSum, Finset.sum_union hd])
  rw [equations_def, equations_def, equations_def]
  apply binary_eval e
  all_goals simp only [Rows.chartFamilyEquiv_chartMap]
  · exact Rows.isCoprime_movingIdeal lam hu
  · exact Rows.movingIdeal_union lam hd hu
  · exact hv
  · exact hw

variable [DecidableEq ι]

omit [Algebra ℂ R] [IsLocalRing R] [DecidableEq ι] in
/-- If the shifts of all inputs have invertible differences, so do the shifts of two disjoint sets
of inputs. -/
theorem cross (hu : ∀ i j, i ≠ j → IsUnit (u i - u j)) (hd : Disjoint A B) :
    ∀ i ∈ A, ∀ j ∈ B, IsUnit (u i - u j) := by
  intro i hi j hj
  exact hu i j fun h => Finset.disjoint_left.mp hd hi (h.symm ▸ hj)

omit [Algebra ℂ R] [IsLocalRing R] in
/-- If the shifts have invertible differences, a prime of the plane that contains the ideal of a set
of inputs contains the ideal of one of them. -/
theorem choose_input (hu : ∀ i j, i ≠ j → IsUnit (u i - u j))
    {P : Ideal (MvPolynomial (Fin 2) R)} [hp : P.IsPrime]
    (h : Rows.movingIdeal lam B u ≤ P) :
    ∃ i ∈ B, Rows.movingIdeal lam {i} u ≤ P := by
  induction B using Finset.induction_on with
  | empty =>
    rw [empty_plane lam ∅ u (by simp [Rows.size_rowSum])] at h
    exact (hp.ne_top (top_unique h)).elim
  | @insert i B hi ih =>
    have hd : Disjoint ({i} : Finset ι) B := Finset.disjoint_singleton_left.mpr hi
    rw [← Finset.singleton_union, Rows.movingIdeal_union lam hd (cross hu hd), hp.inf_le] at h
    rcases h with h | h
    · exact ⟨i, Finset.mem_insert_self _ _, h⟩
    · obtain ⟨j,hj,hj'⟩ := ih h
      exact ⟨j, Finset.mem_insert_of_mem hj, hj'⟩

variable [Finite L] (v : L → Fin 2 → R) (b : L → ι)

/-- The evaluated ideal of input i at the labels that the assignment b gives to it. -/
def single (u : ι → R) (i : ι) :=
  equations lam {i} u (fun l : {l // b l = i} => v l.val)

/-- Over a local domain in which the shifts have invertible differences, the evaluated ideal of a
set of inputs is the sum of the evaluated ideals of its inputs. The hypothesis is that each point
lies on the plane scheme of its input modulo the maximal ideal. The numbers of labels are not
prescribed. -/
theorem split_group [IsDomain R]
    (hu : ∀ i j, i ≠ j → IsUnit (u i - u j))
    (hv : ∀ l, Rows.movingIdeal lam {b l} u ≤ (IsLocalRing.maximalIdeal R).comap (eval (v l)))
    (B : Finset ι) :
    equations lam B u (fun l : {l // b l ∈ B} => v l.val) =
      ⨆ i ∈ B, single lam v b u i := by
  induction B using Finset.induction_on with
  | empty =>
    have : IsEmpty {l // b l ∈ (∅ : Finset ι)} := ⟨fun l => Finset.notMem_empty _ l.property⟩
    rw [empty_equations lam ∅ u _ (by simp [Rows.size_rowSum])]
    simp
  | @insert i B hi ih =>
    let s : Set L := {l | b l = i}
    let t : Set L := {l | b l ∈ B}
    have hd : Disjoint s t := Set.disjoint_left.mpr fun l (hl : b l = i) (hl' : b l ∈ B) =>
      hi (hl ▸ hl')
    let e : (s ⊕ t) ≃ {l // b l ∈ insert i B} :=
      (Equiv.Set.union hd).symm.trans (Equiv.subtypeEquiv (Equiv.refl L) fun _ =>
        Finset.mem_insert.symm)
    let x := fun l : s => v l.val
    let y := fun l : t => v l.val
    have he : (fun l : {l // b l ∈ insert i B} => v l.val) ∘ e = Sum.elim x y := by
      funext l
      cases l <;> rfl
    have hx : ∀ l : s, Rows.movingIdeal lam {i} u ≤
        (IsLocalRing.maximalIdeal R).comap (eval (x l)) := by
      intro l
      rw [← show b l.val = i from l.property]
      exact hv l.val
    have hy : ∀ l : t, Rows.movingIdeal lam B u ≤
        (IsLocalRing.maximalIdeal R).comap (eval (y l)) := fun l =>
      (Rows.movingIdeal_le_of_subset lam B u (Finset.singleton_subset_iff.mpr l.property)).trans
        (hv l.val)
    have hdis : Disjoint ({i} : Finset ι) B := Finset.disjoint_singleton_left.mpr hi
    rw [← reindex lam _ u _ e, he, Finset.iSup_insert, ← ih, ← Finset.singleton_union]
    exact split lam hdis (cross hu hdis) x y hx hy

variable [Fintype ι] (π : Setoid ι) (a : L → Quotient π)

/-- The sum of the evaluated ideals of the blocks of π, for the allocation a. -/
def blocks (u : ι → R) := ⨆ B, equations lam (members π B) u
  (fun l : {l // a l = B} => v l.val)

omit [DecidableEq ι] in
/-- If the assignment b of labels to inputs refines the allocation a and each point lies on its
input modulo the maximal ideal, the ideal of the blocks is the sum of the ideals of the inputs. -/
theorem split_blocks [IsDomain R]
    (hu : ∀ i j, i ≠ j → IsUnit (u i - u j))
    (hv : ∀ l, Rows.movingIdeal lam {b l} u ≤ (IsLocalRing.maximalIdeal R).comap (eval (v l)))
    (hb : ∀ l, Quotient.mk π (b l) = a l) :
    blocks lam v π a u = ⨆ i, single lam v b u i := by
  have h (B : Quotient π) : equations lam (members π B) u
      (fun l : {l // a l = B} => v l.val) = ⨆ i ∈ members π B, single lam v b u i := by
    let e : {l // b l ∈ members π B} ≃ {l // a l = B} :=
      Equiv.subtypeEquiv (Equiv.refl L) fun l => by simp [members, hb]
    rw [← reindex lam _ u _ e]
    exact split_group lam v b hu hv _
  unfold blocks
  simp_rw [h]
  refine le_antisymm (iSup_le fun B => iSup_le fun i => iSup_le fun _ => le_iSup _ i)
    (iSup_le fun i => ?_)
  exact le_iSup_of_le (Quotient.mk π i) (le_iSup_of_le i
    (le_iSup_of_le (by simp [members]) le_rfl))

omit [DecidableEq ι] in
/-- If the maximal ideal contains the ideal of the blocks, there is an assignment of the labels to
inputs that refines the allocation, such that each point lies on its input modulo the maximal ideal.
-/
theorem assignment (hu : ∀ i j, i ≠ j → IsUnit (u i - u j))
    (h : blocks lam v π a u ≤ IsLocalRing.maximalIdeal R) :
    ∃ b : L → ι, (∀ l, Quotient.mk π (b l) = a l) ∧
      ∀ l, Rows.movingIdeal lam {b l} u ≤ (IsLocalRing.maximalIdeal R).comap (eval (v l)) := by
  have ht (l : L) := supported_at lam (members π (a l)) u
    ((iSup_le_iff.mp h) (a l)) ⟨l,rfl⟩
  choose b hb hv using fun l => choose_input lam hu (ht l)
  exact ⟨b, fun l => (Finset.mem_filter.mp (hb l)).2, hv⟩

end
end Dolega.Moving.Comparison
