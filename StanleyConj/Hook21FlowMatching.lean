import StanleyConj.Hook21FlowCancellation
import StanleyConj.Hook21FlowStaircase

/-!
# Simultaneous unit cancellations for the one-vertex hook complex

See `notes/inprogress/macdonald_flow_polytope/hook_chain_cancellation.md`,
§§1–3. The two members of a repeated-edge pair correspond to a column
and a row in the differential. For a regular triangulation every other
edge deletion between matched columns and matched rows strictly increases
the cost of the combined table. Consequently any finite matrix with
this support and unit diagonal is invertible over any commutative ring.

The matrix theorem assumes the differential support and diagonal entries.
Their verification for the reduced conormal complex, and the passage to
the union tangent cone, are written arguments in the note.
-/

noncomputable section
open Finset EnumerativeCombinatorics

namespace MacdonaldFlow.Hook

variable {n : ℕ}

/-- Regularity in the maximizing convention, restricted to the integral
tables used in the matching. Only uniqueness among nonnegative tables
with the same margins is required. -/
def Triangulation.Maximizes (D : Triangulation n) (w : (Box n → ℤ) →+ ℝ) : Prop :=
  ∀ {T U : Box n → ℤ}, D.OnFace T → (∀ e, 0 ≤ U e) →
    boundary U = boundary T → U ≠ T → w U < w T

/-- The total of all initial rectangle sums. The coefficient of entry
(i,j) in zero-based indices is (n−i)(n−j). -/
def staircaseCost (n : ℕ) : (Box n → ℤ) →+ ℝ where
  toFun T := ∑ e : Box n, ∑ i ∈ Iic e.1, ∑ j ∈ Iic e.2, intVec T (i,j)
  map_zero' := by simp [intVec]
  map_add' := by intros; simp [intVec,sum_add_distrib]

/-- The staircase table simultaneously maximizes every initial rectangle.
Equality throughout determines all entries by consecutive differences. -/
theorem staircase_maximizes (n : ℕ) : (staircase n).Maximizes (staircaseCost n) := by
  classical
  intro T U hT hU he hne
  obtain ⟨ht,hs⟩ := (staircase n).cast_onFace hT
  have hst : StaircaseFace (support (intVec T)) := (mem_filter.mp hs).2
  have hu (e) : 0 ≤ intVec U e := by simpa [intVec] using hU e
  have hb : boundary (intVec T) = boundary (intVec U) := by rw [boundary_cast,boundary_cast,he]
  let R (V : Box n → ℤ) (e : Box n) := ∑ i ∈ Iic e.1, ∑ j ∈ Iic e.2, intVec V (i,j)
  have hle (e) : R U e ≤ R T e := by
    unfold R
    rw [sum_rectangle ht hst,hb]
    apply le_min
    · exact sum_le_sum fun i _ =>
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hu (i,j))
    · rw [sum_comm]
      exact sum_le_sum fun j _ =>
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hu (i,j))
  change ∑ e, R U e < ∑ e, R T e
  apply sum_lt_sum (fun e _ => hle e)
  by_contra! h
  have hr (i j) : R U (i,j) = R T (i,j) := le_antisymm (hle _) (h _ (mem_univ _))
  apply hne
  funext ⟨i,j⟩
  have hi (b) : ∑ d ∈ Iic b, intVec U (i,d) = ∑ d ∈ Iic b, intVec T (i,d) :=
    entries_of_prefix (f := fun a => ∑ d ∈ Iic b, intVec U (a,d))
      (g := fun a => ∑ d ∈ Iic b, intVec T (a,d)) (fun a => hr a b) i
  simpa [intVec] using entries_of_prefix
    (f := fun d => intVec U (i,d)) (g := fun d => intVec T (i,d)) hi j

/-- The member of a repeated pair containing the chosen direct edge.
It lies one homological degree above its partner for positive through flow. -/
def Upper (a : Marking n) : Prop := ∃ h : Repeated a.1, h.choose ∈ a.2

/-- The support of one graph differential after reduction to the origin.
The target loses a direct letter, and the total margins stay fixed. -/
def Deletes (a b : Marking n) : Prop :=
  boundary a.1 = boundary b.1 ∧ ∃ e ∈ a.2, b.2 = a.2.erase e

/-- In a matched pair the differential deletes the chosen edge. -/
theorem Upper.deletes {a : Marking n} (ha : Upper a) : Deletes a (partner a) := by
  obtain ⟨h,he⟩ := ha
  exact ⟨rfl,h.choose,he,by simp [partner,h,flip,he]⟩

/-- Deleting another edge cannot reach the lower member of a different
pair at the same combined table. The distinguished edge must disappear. -/
theorem Upper.eq_of_same_table {a b : Marking n} (ha : Upper a) (hb : Upper b)
    (hd : Deletes a (partner b)) (ht : a.1 = b.1) : a = b := by
  obtain ⟨T,P⟩ := a
  obtain ⟨U,Q⟩ := b
  change T = U at ht
  subst U
  obtain ⟨h,hp⟩ := ha
  obtain ⟨_,hq⟩ := hb
  obtain ⟨e,he,heq⟩ := hd.2
  change h.choose ∈ P at hp
  change h.choose ∈ Q at hq
  change e ∈ P at he
  have eq : Q.erase h.choose = P.erase e := by simpa [partner,h,flip,hq] using heq
  have hh : e = h.choose := by
    by_contra hne
    exact notMem_erase _ _ (eq.symm ▸ (mem_erase.mpr ⟨Ne.symm hne,hp⟩ : h.choose ∈ P.erase e))
  subst e
  have hPQ := congrArg (insert h.choose) eq
  rw [insert_erase hp,insert_erase hq] at hPQ
  rw [hPQ]

/-- Any off-diagonal deletion between matched blocks strictly increases
the cost of the combined table. The argument applies before imposing
the bounded return condition. -/
theorem Triangulation.Maximizes.strict {D : Triangulation n}
    {w : (Box n → ℤ) →+ ℝ} (hw : D.Maximizes w)
    {a b : Marking n} (ha : Upper a) (hb : Upper b)
    (hta : D.OnFace (through a)) (htb : D.OnFace (through b))
    (hd : Deletes a (partner b)) (hne : a ≠ b) : w a.1 < w b.1 := by
  have hneq : a.1 ≠ b.1 := fun h => hne (ha.eq_of_same_table hb hd h)
  let Q := bits (partner b).2
  have hs : (partner b).2 ⊆ a.2 := by
    obtain ⟨e,_,he⟩ := hd.2
    rw [he]
    exact erase_subset _ _
  have hu (e) : 0 ≤ (a.1 - Q) e := by
    have hle : Q e ≤ bits a.2 e := by
      by_cases h : e ∈ (partner b).2
      · simp [Q,bits,h,hs h]
      · simp only [Q,bits,ite_eq_right h]; split <;> decide
    have h := hta.1 e
    simp only [through,Pi.sub_apply] at h ⊢
    omega
  have he : boundary (a.1 - Q) = boundary (b.1 - Q) := by
    apply add_right_cancel (b := boundary Q)
    rw [← boundary_add,← boundary_add,sub_add_cancel,sub_add_cancel]
    exact hd.1
  obtain ⟨hl,hg⟩ := through_partner b htb.1
  have hv : D.OnFace (b.1 - Q) := ⟨hl,hg.symm ▸ htb.2⟩
  have h := hw hv hu he (fun h => hneq (sub_left_inj.mp h))
  rwa [map_sub,map_sub,sub_lt_sub_iff_right] at h

/-- Index the columns by upper generators and each row by the upper
generator paired with it. An off-diagonal entry either strictly lowers
ordinary degree, or it is an edge deletion between distinct markings.
Multiple form labels at one marking are allowed. -/
def MatchedSupport {ι R : Type*} [Zero R] (a : ι → Marking n) (deg : ι → ℕ)
    (M : Matrix ι ι R) : Prop :=
  ∀ i j, i ≠ j → M i j ≠ 0 →
    deg i < deg j ∨ (deg i = deg j ∧ a i ≠ a j ∧ Deletes (a j) (partner (a i)))

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {D : Triangulation n} {w : (Box n → ℤ) →+ ℝ} {a : ι → Marking n} {deg : ι → ℕ}
    {M : Matrix ι ι R}

/-- In the determinant only the chosen matching contributes. In a
permutation of nonzero entries the sum of ordinary degrees cannot drop,
and the sum of the triangulation costs cannot strictly increase. -/
theorem Triangulation.Maximizes.matched_det (hw : D.Maximizes w)
    (ha : ∀ i, Upper (a i)) (ht : ∀ i, D.OnFace (through (a i))) (hm : MatchedSupport a deg M) :
    M.det = ∏ i, M i i := by
  classical
  rw [Matrix.det_apply,sum_eq_single (1 : Equiv.Perm ι)]
  · simp
  · intro σ _ hσ
    suffices h : ∃ j, M (σ j) j = 0 by
      obtain ⟨j,hj⟩ := h
      rw [prod_eq_zero (f := fun i => M (σ i) i) (mem_univ j) hj,smul_zero]
    by_contra! h
    have hd (j) : deg (σ j) ≤ deg j := by
      by_cases he : σ j = j
      · rw [he]
      · exact (hm _ _ he (h j)).elim le_of_lt fun h' => h'.1.le
    have he (j) : deg (σ j) = deg j := by
      by_contra hne
      have hlt := sum_lt_sum (s := univ) (fun i _ => hd i)
        ⟨j,mem_univ _,lt_of_le_of_ne (hd _) hne⟩
      exact hlt.ne (Equiv.sum_comp σ deg)
    let cost (j : ι) := w (a j).1
    have hc (j) (hne : σ j ≠ j) : cost j < cost (σ j) := by
      obtain ⟨_,hne',hdel⟩ := (hm _ _ hne (h j)).resolve_left (he j).not_lt
      exact hw.strict (ha j) (ha _) (ht j) (ht _) hdel hne'.symm
    have hx : ∃ j, σ j ≠ j := by
      by_contra! h'
      exact hσ (Equiv.ext h')
    obtain ⟨j,hj⟩ := hx
    have hle (i : ι) (_ : i ∈ univ) : cost i ≤ cost (σ i) := by
      by_cases hi : σ i = i
      · rw [hi]
      · exact (hc i hi).le
    exact (sum_lt_sum hle ⟨j,mem_univ _,hc j hj⟩).ne (Equiv.sum_comp σ cost).symm
  · simp

/-- Unit diagonal entries suffice for simultaneous cancellation of a
finite block with the specified support over any commutative ring.
In particular `staircase_maximizes` supplies the cost for every n. -/
theorem Triangulation.Maximizes.matched_isUnit (hw : D.Maximizes w)
    (ha : ∀ i, Upper (a i)) (ht : ∀ i, D.OnFace (through (a i)))
    (hm : MatchedSupport a deg M) (hu : ∀ i, IsUnit (M i i)) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det,hw.matched_det ha ht hm]
  suffices h : ∀ s : Finset ι, IsUnit (∏ i ∈ s, M i i) from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi]; exact (hu i).mul ih

end MacdonaldFlow.Hook
