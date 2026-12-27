import StanleyConj.HookRibbonToursInteriorValid

/-!
# A crossing chord has a second crossing neighbour

The parity argument of GPT Astra 6.3, *A Boolean interval partition
of the residual circular complex*, unpublished `residual_tour.md`,
§3 at `8709e14`, Lemma 3. We only need a third path crossing the
other two. Count X and Y endpoints in the open interval of one chord.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv Classical

variable {p a i j k : ℕ} {R : Finset (Site p)} {s : Bool}

/-- The set of inputs on the extended line. -/
noncomputable def extendedInputs (p a : ℕ) := (range (2*p)).filter (onLine p a)

/-- Membership of the finite set of extended inputs. -/
@[simp] theorem mem_extendedInputs : i ∈ extendedInputs p a ↔ onLine p a i := by
  simp [extendedInputs,onLine]

/-- The indices of the two colours, dropping the leading index zero
if there is no extra blank. -/
def endpointRange (p a : ℕ) := (range (p+1)).filter (fun n => n = 0 → a < p)

/-- The X indices, before doubling to obtain positions, run once
over the common colour range. -/
theorem x_index (p a : ℕ) :
    Set.BijOn (fun i => i+1-p) (↑(extendedInputs p a) : Set ℕ) (↑(endpointRange p a)) := by
  simp only [Set.BijOn,Set.MapsTo,Set.InjOn,Set.SurjOn,Set.subset_def,Set.mem_image,
    mem_coe,mem_extendedInputs,endpointRange,mem_filter,mem_range,onLine]
  refine ⟨?_,?_,?_⟩
  · intro i h; omega
  · intro i hi j hj e; omega
  · intro n hn
    by_cases e : n = 0
    · exact ⟨a,by omega,by omega⟩
    · exact ⟨n+p-1,by omega,by omega⟩

/-- The Y indices of the joined outputs also run once over this
range, since every other blank has a prescribed preimage. -/
theorem y_index (h : OrderedEnds p a (pos R s)) :
    Set.BijOn (fun i => p-pos R s (length p) i) (↑(extendedInputs p a) : Set ℕ)
      (↑(endpointRange p a)) := by
  have bound (i : ℕ) (hi : onLine p a i) (e : p ≤ pos R s (length p) i) :
      pos R s (length p) i = p+a := h.extra (runs_pos R s) hi e
  simp only [Set.BijOn,Set.MapsTo,Set.InjOn,Set.SurjOn,Set.subset_def,Set.mem_image,
    mem_coe,mem_extendedInputs,endpointRange,mem_filter,mem_range]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have := pos_lt R s le_rfl hi.1
    have := bound i hi
    omega
  · intro i hi j hj e
    have := bound i hi
    have := bound j hj
    apply (pos R s (length p)).injective
    omega
  · intro n hn
    let z := if n = 0 then p+a else p-n
    let i := (pos R s (length p)).symm z
    have e : pos R s (length p) i = z := apply_symm_apply _ _
    refine ⟨i,⟨entry_lt R s le_rfl (by unfold z; split <;> omega),?_⟩,?_⟩
    · intro low
      by_contra ne
      have := (h.fixed i low ne).1
      unfold z at e
      split at e <;> omega
    · rw [e]; unfold z; split <;> omega

/-- Counting a predicate pulled back along a bijection of finite sets. -/
theorem card_filter_bij {f : ℕ → ℕ} {A B : Finset ℕ}
    (h : Set.BijOn f (↑A : Set ℕ) (↑B : Set ℕ))
    (P : ℕ → Prop) [DecidablePred P] :
    (A.filter fun i => P (f i)).card = (B.filter P).card := by
  apply card_bij (fun i _ => f i)
  · intro i hi
    obtain ⟨mem,test⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h.1 mem,test⟩
  · intro i hi j hj e
    exact h.2.1 (mem_filter.mp hi).1 (mem_filter.mp hj).1 e
  · intro y hy
    obtain ⟨mem,test⟩ := mem_filter.mp hy
    obtain ⟨i,hi,rfl⟩ := h.2.2 mem
    exact ⟨i,mem_filter.mpr ⟨hi,test⟩,rfl⟩

/-- Every interval cut out by an X and a Y on the alternating line
contains equally many X and Y positions strictly between its ends. -/
theorem interval_balance {m n : ℕ} (hm : m ∈ endpointRange p a) (hn : n ∈ endpointRange p a) :
    ((endpointRange p a).filter (fun k => insideArc (2*m) (2*n+1) (2*k))).card =
      ((endpointRange p a).filter (fun k => insideArc (2*m) (2*n+1) (2*k+1))).card := by
  by_cases le : m ≤ n
  · have l : (endpointRange p a).filter (fun k => insideArc (2*m) (2*n+1) (2*k)) =
        Ico (m+1) (n+1) := by
      ext k; simp [endpointRange,insideArc] at *; omega
    have r : (endpointRange p a).filter (fun k => insideArc (2*m) (2*n+1) (2*k+1)) =
        Ico m n := by
      ext k; simp [endpointRange,insideArc] at *; omega
    rw [l,r,Nat.card_Ico,Nat.card_Ico]; omega
  · congr 1
    ext k; simp [insideArc]; omega

/-- Chords of the ridge word are read from X inputs and Y outputs. -/
def Interleaves (R : Finset (Site p)) (s : Bool) (i j : ℕ) :=
  ¬ uncrossed (Xcoord p i) (Ycoord p (pos R s (length p) i))
      (Xcoord p j) (Ycoord p (pos R s (length p) j))

/-- An interleaving pair has a third path interleaving the first
chord. Otherwise deleting the second chord from the two counts would
leave equal sets but unequal cardinalities. -/
theorem second_neighbour (h : OrderedEnds p a (pos R s))
    (hi : onLine p a i) (hj : onLine p a j) (cross : Interleaves R s i j) :
    ∃ k, onLine p a k ∧ k ≠ i ∧ k ≠ j ∧ Interleaves R s i k := by
  let D := extendedInputs p a
  let inside := insideArc (Xcoord p i) (Ycoord p (pos R s (length p) i))
  let U := D.filter (fun z => inside (Xcoord p z))
  let V := D.filter (fun z => inside (Ycoord p (pos R s (length p) z)))
  have mem : i ∈ D := mem_extendedInputs.mpr hi
  have eq : U.card = V.card := by
    have hx := x_index p a
    have hy := y_index h
    exact (card_filter_bij hx (fun z => inside (2*z))).trans
      ((interval_balance (hx.1 mem) (hy.1 mem)).trans
        (card_filter_bij hy (fun z => inside (2*z+1))).symm)
  by_contra! no
  have other (k : ℕ) (nk : k ≠ j) : k ∈ U ↔ k ∈ V := by
    simp only [U,V,D,mem_filter,mem_extendedInputs]
    apply and_congr_right
    intro hk
    rcases eq_or_ne k i with rfl|ki
    · simp [inside,insideArc]
    · exact not_not.mp (no k hk ki nk)
  have sub : U = V := by
    by_cases jl : j ∈ U
    · exact (eq_of_subset_of_card_le (s := V) (t := U) (by
        intro k hk
        by_cases e : k = j
        · exact e ▸ jl
        · exact (other k e).mpr hk) eq.le).symm
    · exact eq_of_subset_of_card_le (fun k hk => (other k (by rintro rfl; contradiction)).mp hk) eq.ge
  have e : j ∈ U ↔ j ∈ V := by rw [sub]
  simp only [U,V,D,mem_filter,mem_extendedInputs,hj,true_and] at e
  exact cross e

end SymFun.HookRibbon.Circular.Tours
