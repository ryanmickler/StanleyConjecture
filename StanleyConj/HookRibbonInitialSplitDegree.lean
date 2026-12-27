import StanleyConj.HookRibbonInitialSquareOrder

/-!
# Leading term of the product of maximal diagonal minors

Codex, `bdd_circular_facets.md` §2, Lemma 3 at 52e4bc7 (unpublished). We
work over an arbitrary field, including prime fields. The diagonal term
of each minor is the unique maximal term, and the maximal diagonals
partition the variables.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial
open scoped MonomialOrder

variable {p k : ℕ} {K : Type} [Field K]

/-- The two generic matrices over a coefficient ring. -/
def sqVariables (R : Type) [CommRing R] (p : ℕ) (t : Bool) :=
  Matrix.of fun i j : Fin p => (X (sqCell t i j) : MvPolynomial (NCoord p) R)

/-- Full-square product score of a determinant term. -/
theorem sqScore_entry (t : Bool) (s r : Fin k → Fin p) :
    sqScore (entryExponent true t s r) = ∑ i, ((s i).val+1)*((r i).val+1) := by
  simp only [sqScore,entryExponent,map_sum,Finsupp.weight_single,one_smul]
  exact sum_congr rfl fun i _ => sqProduct_cell t _ _

/-- All increasing minors lead on their diagonal, including those
with entries on both lines. -/
theorem sqVariables_minor (K : Type) [Field K] (S : Finset (NCoord p)) (t : Bool)
    {s r : Fin k → Fin p} (hs : StrictMono s) (hr : StrictMono r) :
    let f := ((sqVariables K p t).submatrix r s).det
    f ≠ 0 ∧ (sqOrder S).degree f = entryExponent true t s r := by
  classical
  intro f
  let m := sqOrder S
  let P (σ : Equiv.Perm (Fin k)) := ∏ i, (X (sqCell t (r (σ i)) (s i)) : MvPolynomial (NCoord p) K)
  let T (σ : Equiv.Perm (Fin k)) := C ((Equiv.Perm.sign σ : ℤ) : K) * P σ
  have hd (σ) : m.degree (P σ) = entryExponent true t s (r ∘ σ) := by
    unfold P
    rw [m.degree_prod (fun _ _ => X_ne_zero _)]
    simp only [MonomialOrder.degree_X,entryExponent,sqCell,Function.comp_apply]
  have he : f = ∑ σ, T σ := by
    unfold f
    rw [Matrix.det_apply']
    refine sum_congr rfl fun σ _ => ?_
    simp only [T,P,sqVariables,Matrix.submatrix_apply,Matrix.of_apply,map_intCast]
  have h₁ : m.degree (T 1) = entryExponent true t s r := by
    simpa [T] using hd 1
  have hn : T 1 ≠ 0 := by
    have hP : P 1 ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _
    simpa [T] using hP
  have hl (σ) (hσ : σ ≠ 1) : m.degree (T σ) ≺[m] m.degree (T 1) := by
    apply lt_of_le_of_lt m.degree_mul_le
    rw [m.degree_C,zero_add,hd,h₁]
    apply sqOrder_lt
    · rw [entryExponent_degree,entryExponent_degree]
    left
    rw [sqScore_entry,sqScore_entry]
    exact strict_rearrangement_fin (u := fun i => (s i).val+1) (v := fun i => (r i).val+1)
      (fun _ _ h => Nat.succ_lt_succ (hs h)) (fun _ _ h => Nat.succ_lt_succ (hr h)) σ hσ
  have hh : m.degree (T 1) ∈ f.support := by
    rw [mem_support_iff,he,coeff_sum,sum_eq_single 1]
    · exact m.coeff_degree_ne_zero_iff.mpr hn
    · exact fun σ _ h => m.coeff_eq_zero_of_lt (hl σ h)
    · simp
  refine ⟨fun hz => by simp [hz] at hh,Eq.trans (b := m.degree (T 1)) ?_ h₁⟩
  apply m.toSyn.injective
  apply le_antisymm _ (m.le_degree hh)
  rw [he]
  apply m.degree_sum_le.trans
  exact Finset.sup_le fun σ _ => (eq_or_ne σ 1).elim (fun h => by rw [h]) (fun h => (hl σ h).le)

/-- The maximal diagonals contribute every entry of one block once. -/
theorem diagProduct_degree (K : Type) [Field K] (S : Finset (NCoord p)) (t : Bool) :
    let f := diagProduct (sqVariables K p t)
    f ≠ 0 ∧ (sqOrder S).degree f =
      ∑ e : Fin p × Fin p, Finsupp.single (sqCell t e.1 e.2) 1 := by
  have h (d : ℤ) := sqVariables_minor K S t (diagList p d).hc (diagList p d).hr
  have hn := fun d (_ : d ∈ diagIndices p) => (h d).1
  refine ⟨prod_ne_zero_iff.mpr hn,?_⟩
  rw [diagProduct,(sqOrder S).degree_prod hn]
  let g (e : Fin p × Fin p) := Finsupp.single (sqCell t e.1 e.2) 1
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (s := univ) (t := diagIndices p)
    (g := diagIndex) (fun _ => mem_image_of_mem _) g)
  exact sum_congr rfl fun d _ => (h d).2.trans ((diagList p d).sum_eq g)

/-- The splitting polynomial is nonzero and its leading exponent
is one at every variable. -/
theorem splitProduct_degree (K : Type) [Field K] (S : Finset (NCoord p)) :
    let f := splitProduct (sqVariables K p)
    f ≠ 0 ∧ ∀ c, (sqOrder S).degree f c = 1 := by
  intro f
  have hn := fun t (_ : t ∈ univ) => (diagProduct_degree K S t).1
  refine ⟨prod_ne_zero_iff.mpr hn,fun c => ?_⟩
  rw [show f = ∏ t, diagProduct (sqVariables K p t) from rfl,(sqOrder S).degree_prod hn]
  have he (t : Bool) (i j : Fin p) :
      (∑ b, (sqOrder S).degree (diagProduct (sqVariables K p b))) (sqCell t i j) = 1 := by
    simp only [Finsupp.finsetSum_apply,(diagProduct_degree K S _).2,
      Finsupp.single_apply,sqCell_eq]
    rw [sum_eq_single t]
    · rw [sum_eq_single (i,j)]
      · simp
      · intro a _ hn
        exact ite_eq_right fun h => hn (Prod.ext h.2.1 h.2.2)
      · simp
    · intro b _ hb
      simp [hb]
    · simp
  cases c with
  | A i j => exact he false i j
  | B i j => exact he true i j

end SymFun.HookRibbon.Circular
