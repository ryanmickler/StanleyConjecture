import StanleyConj.Gr36Lift

/-!
# Graded free resolutions of bounded length from lists of pair leads

This module repeats the lifting of `Gr36Lift` to construct graded free resolutions of submodules
of a free module over K[x], with a bound on their length. It is the general part of the length
bound in `notes/inprogress/macdonald_flow_polytope/plucker_resolution.md`, §2 (the paragraph on
the slot table, from "From that step on, all pairs are used"). The notation is that of
`Gr36Schreyer` and `Gr36Lift`.

**Notation.**
* The submodule M of the free module with basis shifts b has a *graded free resolution by n
  finite free modules* (`Gr36.Schreyer.FreeSteps w n b M`) when M is the image of a homogeneous
  matrix from a finite free module G_1, the kernel of that matrix is the image of a homogeneous
  matrix from G_2, and so on, and the kernel of the n-th matrix is zero. Ranks may be zero, so n
  is an upper bound for the length.
* A *pair list* (`PairList`) for leading terms l is a family of pair leads of l that covers all
  pairs. Redundant pair leads may be left out.
* The leading terms l are *bounded by n* (`Bounded l n`) when at most n of the l_i lie in any one
  position.

**Main results.**
* `Gr36.Schreyer.IsGroebnerBasis.lift_list`: for every pair list m, there are homogeneous relations f_k
  with leading terms m_k such that the image of f is the kernel of g, and the m_k form a Gröbner
  basis of the image of f for the Schreyer order.
* `Gr36.Schreyer.Bounded.next`: if at most n + 1 leading terms lie in each position, then the
  pair leads of all pairs have at most n in each position.
* `Gr36.Schreyer.IsGroebnerBasis.freeSteps`: homogeneous columns whose leading terms form a Gröbner basis,
  with at most n in each position, give a graded free resolution of the image by n finite free
  modules. Nothing is claimed about minimality.

**Sources.** `plucker_resolution.md`, §2. The proofs use no external input.
-/

noncomputable section
open MvPolynomial Finset

namespace Gr36.Schreyer

variable {σ I J L Γ K W : Type} [Field K] [AddCommMonoid W]

/-- The submodule M of the free module with shifts b has a graded free resolution by n finite
free modules. For n = 0 this means M = 0. For n + 1 it means that there are a finite index type
I, columns g_i and shifts a_i such that each g_i is homogeneous of weight a_i, the image of g is
M, and the kernel of g satisfies the condition for n with the shifts a. Zero ranks are
allowed. -/
def FreeSteps (w : σ → W) : ℕ → {J : Type} → (J → W) →
    Submodule (MvPolynomial σ K) (J → MvPolynomial σ K) → Prop
  | 0, _, _, M => M = ⊥
  | n+1, J, b, M => ∃ (I : Type) (_ : Fintype I) (g : I → J → MvPolynomial σ K) (a : I → W),
    (∀ i, Pure w b (a i) (g i)) ∧ LinearMap.range (matrix g) = M ∧
    FreeSteps w n a (LinearMap.ker (matrix g))

variable [LinearOrder Γ] [WellFoundedLT Γ] [Fintype I] [LinearOrder I] [Fintype J]
  {o : TermOrder σ J Γ} {g : I → J → MvPolynomial σ K}
  {w : σ → W} {b : J → W} {l : I → Term σ J}

/-- The terms m_k form a pair list for l: they cover the pairs for l (`Covers`), and each m_k is
the pair lead of some i < j with l_i and l_j in the same position. -/
def PairList (l : I → Term σ J) (m : L → Term σ I) : Prop :=
  Covers l m ∧ ∀ k, ∃ i j, i < j ∧ (l i).1 = (l j).1 ∧ m k = pairLead l i j

/-- Lifting a pair list. Let the columns g_i be homogeneous with leading terms l_i forming a
Gröbner basis, and let m be a pair list for l. Then there are columns f_k such that the image of
f is the kernel of g, each f_k has leading term m_k in the Schreyer order and is homogeneous of
the weight of m_k, and the m_k form a Gröbner basis of the image of f. -/
theorem IsGroebnerBasis.lift_list [Fintype L] (hb : IsGroebnerBasis o g l) (hg : ∀ i, Leads o (g i) (l i))
    (hw : ∀ i, Pure w b (shifts w b l i) (g i))
    {m : L → Term σ I} (hm : PairList l m) :
    ∃ f : L → I → MvPolynomial σ K,
      LinearMap.range (matrix f) = LinearMap.ker (matrix g) ∧
      (∀ k, Leads (induced o l) (f k) (m k)) ∧
      (∀ k, Pure w (shifts w b l) (shifts w (shifts w b l) m k) (f k)) ∧
      IsGroebnerBasis (induced o l) f m := by
  have h (k : L) : ∃ v, matrix g v = 0 ∧ Leads (induced o l) v (m k) ∧
      Pure w (shifts w b l) (shifts w (shifts w b l) m k) v := by
    obtain ⟨i,j,hij,he,hk⟩ := hm.2 k
    unfold shifts
    rw [hk]
    exact hb.lift_pair hg hw i j hij he
  choose f hf using h
  have hlead := fun k => (hf k).2.1
  have he := exact_of_covers hg hlead (fun k => (hf k).1) hm.1
  refine ⟨f, he, hlead, fun k => (hf k).2.2, ?_⟩
  intro x hx t ht
  rw [he] at hx
  obtain ⟨i, hi, hpos, hd⟩ := earlier_of_relation hg (LinearMap.mem_ker.mp hx) ht
  obtain ⟨k, hk, hk'⟩ := hm.1 i t.1 hi hpos
  exact ⟨k, hk, hk'.trans hd⟩

/-- The pairs (i, j) with i < j whose leading terms l_i and l_j lie in the same position. -/
abbrev Pairs (l : I → Term σ J) :=
  {p : I × I // p.1 < p.2 ∧ (l p.1).1 = (l p.2).1}

/-- The family of pair leads (j, lcm(l_i, l_j)/l_j), indexed by the pairs (i, j) of
`Pairs l`. -/
def allLeads (l : I → Term σ J) (p : Pairs l) := pairLead l p.val.1 p.val.2

omit [Fintype I] [Fintype J] in
/-- The pair leads of all pairs form a pair list. -/
theorem allLeads_pairList (l : I → Term σ J) : PairList l (allLeads l) :=
  ⟨fun i j hij he => ⟨⟨(i,j),hij,he⟩,rfl,le_rfl⟩,
    fun p => ⟨p.val.1,p.val.2,p.property.1,p.property.2,rfl⟩⟩

/-- At most n of the leading terms l_i lie in any one position j. -/
def Bounded [DecidableEq J] (l : I → Term σ J) (n : ℕ) : Prop :=
  ∀ j : J, (univ.filter fun i => (l i).1 = j).card ≤ n

variable [DecidableEq J]

omit [Fintype J] in
/-- If at most n + 1 leading terms of l lie in each position, then at most n pair leads of all
pairs lie over each index j. The pairs (i, j) over j have distinct earlier indices i, which lie
among the at most n + 1 indices whose leading terms share the position of l_j and differ
from j. -/
theorem Bounded.next {n : ℕ} (hb : Bounded l (n+1)) :
    Bounded (allLeads l) n := by
  intro j
  let S := univ.filter fun i => (l i).1 = (l j).1
  have hj : j ∈ S := mem_filter.mpr ⟨mem_univ _,rfl⟩
  apply le_trans (b := (S.erase j).card)
  · apply card_le_card_of_injOn (fun p : Pairs l => p.val.1)
    · intro p hp
      have he : p.val.2 = j := (mem_filter.mp hp).2
      rw [← he]
      exact mem_erase.mpr ⟨p.property.1.ne, mem_filter.mpr ⟨mem_univ _,
        p.property.2.trans (congrArg (fun k => (l k).1) he)⟩⟩
    · intro p hp q hq h
      have h1 : p.val.2 = j := (mem_filter.mp hp).2
      have h2 : q.val.2 = j := (mem_filter.mp hq).2
      exact Subtype.ext (Prod.ext h (h1.trans h2.symm))
  · rw [card_erase_of_mem hj]
    exact Nat.sub_le_iff_le_add.mpr (hb _)

/-- Let the columns g_i be homogeneous with leading terms forming a Gröbner basis, at most n in
each position. Then the image of g has a graded free resolution by n finite free modules, the
first of which is the source of g. Each step lifts all pairs by
`IsGroebnerBasis.lift_list`, and `Bounded.next` lowers the bound by one. No minimality is claimed. -/
theorem IsGroebnerBasis.freeSteps {n : ℕ} (hb : IsGroebnerBasis o g l) (hg : ∀ i, Leads o (g i) (l i))
    (hw : ∀ i, Pure w b (shifts w b l i) (g i)) (hn : Bounded l n) :
    FreeSteps w n b (LinearMap.range (matrix g)) := by
  induction n generalizing I J Γ with
  | zero =>
    have : IsEmpty I := ⟨fun i => by
      have h := hn (l i).1
      exact (not_lt_of_ge h) (card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)⟩
    rw [FreeSteps]
    exact LinearMap.range_eq_bot.mpr (LinearMap.ext fun x => by
      rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply])
  | succ n ih =>
    rw [FreeSteps]
    refine ⟨I, inferInstance, g, shifts w b l, hw, rfl, ?_⟩
    obtain ⟨f, he, hf, hfw, hfb⟩ := hb.lift_list hg hw (allLeads_pairList l)
    rw [← he]
    let e := Fintype.equivFin (Pairs l)
    let _ := LinearOrder.lift' e e.injective
    exact ih hfb hf hfw hn.next

end Gr36.Schreyer
