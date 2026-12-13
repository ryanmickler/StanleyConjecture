import StanleyConj.Gr36Lift

/-!
# Finite multigraded free resolutions from pairs

At each step one can prescribe any covering list of pair leads. The lifts
are constructed by homogeneous division. Taking all pairs gives a finite
resolution without a certificate. The number of columns over any one
leading position strictly decreases, which supplies the termination bound.
-/

noncomputable section
open MvPolynomial Finset

namespace Gr36.Schreyer

variable {σ I J L Γ K W : Type} [Field K] [AddCommMonoid W]

/-- A resolution of a submodule by n finite free polynomial modules with
specified target shifts. The image of each homogeneous matrix must be
exactly the preceding kernel. At the last stage the kernel must be zero.
Zero ranks are allowed. -/
def FreeSteps (w : σ → W) : ℕ → {J : Type} → (J → W) →
    Submodule (MvPolynomial σ K) (J → MvPolynomial σ K) → Prop
  | 0, _, _, M => M = ⊥
  | n+1, J, b, M => ∃ (I : Type) (_ : Fintype I) (g : I → J → MvPolynomial σ K) (a : I → W),
    (∀ i, Pure w b (a i) (g i)) ∧ LinearMap.range (matrix g) = M ∧
    FreeSteps w n a (LinearMap.ker (matrix g))

variable [LinearOrder Γ] [WellFoundedLT Γ] [Fintype I] [LinearOrder I] [Fintype J]
  {o : TermOrder σ J Γ} {g : I → J → MvPolynomial σ K}
  {w : σ → W} {b : J → W} {l : I → Term σ J}

/-- A list of next leads is allowed to omit redundant multiples. Each
listed term comes from a pair and every pair has a divisor on the list. -/
def PairList (l : I → Term σ J) (m : L → Term σ I) : Prop :=
  Covers l m ∧ ∀ k, ∃ i j, i < j ∧ (l i).1 = (l j).1 ∧ m k = pairLead l i j

/-- Any prescribed covering list of pairs lifts to a homogeneous Gröbner
basis of the actual polynomial kernel. -/
theorem IsBasis.lift_list [Fintype L] (hb : IsBasis o g l) (hg : ∀ i, Leads o (g i) (l i))
    (hw : ∀ i, Pure w b (shifts w b l i) (g i))
    {m : L → Term σ I} (hm : PairList l m) :
    ∃ f : L → I → MvPolynomial σ K,
      LinearMap.range (matrix f) = LinearMap.ker (matrix g) ∧
      (∀ k, Leads (induced o l) (f k) (m k)) ∧
      (∀ k, Pure w (shifts w b l) (shifts w (shifts w b l) m k) (f k)) ∧
      IsBasis (induced o l) f m := by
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

/-- All pairs ordered by index with coincident leading positions. -/
abbrev Pairs (l : I → Term σ J) :=
  {p : I × I // p.1 < p.2 ∧ (l p.1).1 = (l p.2).1}

/-- The corresponding list of lcm quotients. -/
def allLeads (l : I → Term σ J) (p : Pairs l) := pairLead l p.val.1 p.val.2

omit [Fintype I] [Fintype J] in
/-- Taking all pairs satisfies both conditions on the list. -/
theorem allLeads_pairList (l : I → Term σ J) : PairList l (allLeads l) :=
  ⟨fun i j hij he => ⟨⟨(i,j),hij,he⟩,rfl,le_rfl⟩,
    fun p => ⟨p.val.1,p.val.2,p.property.1,p.property.2,rfl⟩⟩

/-- The maximum allowed number of leads in each position. -/
def Bounded [DecidableEq J] (l : I → Term σ J) (n : ℕ) : Prop :=
  ∀ j : J, (univ.filter fun i => (l i).1 = j).card ≤ n

variable [DecidableEq J]

omit [Fintype J] in
/-- Over the later column j, each next lead specifies a distinct earlier
column. This leaves out j in its own group of leads. -/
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

/-- Construct a finite free resolution. The bound is a bound on the
number of steps, without any minimality claim. -/
theorem IsBasis.freeSteps {n : ℕ} (hb : IsBasis o g l) (hg : ∀ i, Leads o (g i) (l i))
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
