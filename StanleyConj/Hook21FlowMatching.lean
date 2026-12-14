import StanleyConj.Hook21FlowCancellation
import StanleyConj.Hook21FlowStaircase

/-!
# Simultaneous unit cancellations for the one-vertex hook complex

Notation is as in `Hook21FlowCancellation` and `Hook21FlowStaircase`: D is a triangulation of
∇ₙ in Lean's sense, a marking (T,P) has combined table T and direct mask P, its through table
T − 1_P is on a face of D, and the partner of a marking toggles P at a repeated box of T chosen
as a function of T.

* A marking is an upper member when T has a repeated box and the chosen box lies in P
  (`Upper`). Its partner, the lower member, omits that box.
* A marking a deletes to a marking b when both have the same total margins and the mask of b is
  the mask of a with one box removed (`Deletes`).
* A cost w, an additive map from integral tables to ℝ, is maximizing for D when every integral
  table on a face of D has strictly larger cost than every other nonnegative integral table with
  the same margins (`Triangulation.Maximizes`).

In the conormal resolution of
`notes/inprogress/macdonald_flow_polytope/hook_chain_cancellation.md` (§§1–2), each upper member
indexes a column and its partner a row of the matched block of the differential, and the
constant entries of that block are supported on deletions. If w is maximizing for D, then every
deletion from an upper member to the partner of a different upper member strictly increases w
(`Triangulation.Maximizes.strict`). Consequently a finite square matrix with this support,
refined by ordinary degree, has determinant equal to the product of its diagonal entries
(`Triangulation.Maximizes.matched_det`), and it is invertible over every commutative ring when
those entries are units (`Triangulation.Maximizes.matched_isUnit`). The staircase
triangulation has the maximizing cost w(T) = Σ (n − i)(n − j) T(i,j) in zero-based indices
(`staircase_maximizes`).

The theorems assume the support and the diagonal units of the matrix. The construction of the
resolution, the verification of these hypotheses for the reduced conormal complex and the
passage to the union tangent cone are written arguments in the note, not Lean proofs.

**Source.** The open-face expansion behind the matching is the lemma `thm:triexpansion` of
Mickler, *Macdonald Littlewood–Richardson coefficients via congruences*, unpublished manuscript
`hidden_structure_2/wall_factorization.tex`, version of 5 September 2026 (Git blob
`01e14a87271fab179fea2e302f5acce9b64ee76a`, commit `340f07f6`). The matching argument and its
proofs are ours.
-/

noncomputable section
open Finset EnumerativeCombinatorics

namespace MacdonaldFlow.Hook

variable {n : ℕ}

/-- The cost w is maximizing for D: for every integral table T on a face of D and every
integral table U ≥ 0 with ∂U = ∂T and U ≠ T, w(U) < w(T). This is regularity of the
triangulation in the maximizing convention, restricted to integral tables. -/
def Triangulation.Maximizes (D : Triangulation n) (w : (Box n → ℤ) →+ ℝ) : Prop :=
  ∀ {T U : Box n → ℤ}, D.OnFace T → (∀ e, 0 ≤ U e) →
    boundary U = boundary T → U ≠ T → w U < w T

/-- The staircase cost w(T) := Σ_{(a,b) ∈ E} Σ_{i ≤ a} Σ_{j ≤ b} T(i,j), the sum of the totals
of T over all southwest rectangles. In zero-based indices the coefficient of T(i,j) is
(n − i)(n − j). -/
def staircaseCost (n : ℕ) : (Box n → ℤ) →+ ℝ where
  toFun T := ∑ e : Box n, ∑ i ∈ Iic e.1, ∑ j ∈ Iic e.2, intVec T (i,j)
  map_zero' := by simp [intVec]
  map_add' := by intros; simp [intVec,sum_add_distrib]

/-- For every n the staircase cost is maximizing for the staircase triangulation. For an
integral table T on a staircase face, the sum of T over each southwest rectangle is the smaller
of the two cumulative margins (`sum_rectangle`), which bounds the corresponding sum of every
U ≥ 0 with the same margins. If all these sums agree, then U = T by `entries_of_prefix`. -/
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

/-- A marking (T,P) is an upper member when T has a repeated box and the box chosen by the
partner map lies in P. Removing that box from P gives its partner, the lower member, which in
the resolution of the note lies one homological degree lower. -/
def Upper (a : Marking n) : Prop := ∃ h : Repeated a.1, h.choose ∈ a.2

/-- The marking a deletes to the marking b when a and b have the same total margins and the
mask of b is the mask of a with one of its boxes removed. Modulo the variables, the graph
differential of the note (§1) is supported on such pairs. -/
def Deletes (a b : Marking n) : Prop :=
  boundary a.1 = boundary b.1 ∧ ∃ e ∈ a.2, b.2 = a.2.erase e

/-- An upper member deletes to its partner: removing the chosen box keeps the combined table,
hence the total margins. -/
theorem Upper.deletes {a : Marking n} (ha : Upper a) : Deletes a (partner a) := by
  obtain ⟨h,he⟩ := ha
  exact ⟨rfl,h.choose,he,by simp [partner,h,flip,he]⟩

/-- Let a and b be upper members with the same combined table, and suppose that a deletes to
the partner of b. Then a = b. Both choose the same box, the deleted box must be that box, and
the masks agree. -/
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

/-- Let w be maximizing for D. Let a = (T,P) and b = (T′,P′) be distinct upper members whose
through tables are on faces of D, and suppose that a deletes to the partner (T′,Q) of b. Then
w(T) < w(T′). The table T − 1_Q is nonnegative and has the margins of the through table
T′ − 1_Q, which is on a face of D, so maximization gives the strict inequality unless
T = T′; `Upper.eq_of_same_table` excludes that case. The argument does not use the bounded
return condition. -/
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

/-- The support condition on a square matrix M over R indexed by a set I (the Lean type ι).
Each index i stands for an upper member a(i) of ordinary degree deg(i). Column j is the upper
generator a(j), and row i is the lower generator paired with a(i). Every nonzero off-diagonal
entry M(i,j) has deg(i) < deg(j), or has deg(i) = deg(j), a(i) ≠ a(j) and a(j) deleting to
the partner of a(i). Distinct indices may have the same marking, for several form labels at
one marking; between two such indices of equal degree the entry is zero. -/
def MatchedSupport {ι R : Type*} [Zero R] (a : ι → Marking n) (deg : ι → ℕ)
    (M : Matrix ι ι R) : Prop :=
  ∀ i j, i ≠ j → M i j ≠ 0 →
    deg i < deg j ∨ (deg i = deg j ∧ a i ≠ a j ∧ Deletes (a j) (partner (a i)))

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {D : Triangulation n} {w : (Box n → ℤ) →+ ℝ} {a : ι → Marking n} {deg : ι → ℕ}
    {M : Matrix ι ι R}

/-- Let w be maximizing for D, let every a(i) be an upper member whose through table is on a
face of D, and let M have the matched support. Then det M = ∏ᵢ M(i,i). In a permutation σ with
every M(σ(j), j) nonzero the degrees cannot drop in total, so each such entry joins indices of
equal degree. Along every index moved by σ the cost then increases strictly
(`Triangulation.Maximizes.strict`), which is impossible unless σ is the identity. -/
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

/-- Under the hypotheses of `Triangulation.Maximizes.matched_det`, if every diagonal entry
M(i,i) is a unit of the commutative ring R, then M is invertible. By `staircase_maximizes` the
staircase triangulation has a maximizing cost in every size. -/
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
