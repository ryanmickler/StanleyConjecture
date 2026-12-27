import StanleyConj.HookRibbonCircular
import Mathlib.Order.PiLex

/-!
# The first different exit of two tours

We follow GPT Astra 6.3, *Integral mixed differences for every hook by a shelling of
the circular complex*, `mixed_hook_tours.md` at `6a9e64d`, §3, Theorem 2 (unpublished).
Each comparison has two inputs and two exits, numbered `false` (earlier) and `true`
(later). A contact preserves the number and a crossing reverses it. We retain a
constant bit at forced moves. Until the records differ the two traversals visit
the same states, so this padding does not affect a comparison.

The proofs here work for any fixed connections between comparisons. In particular
`key_injOn` and `first_difference` do not assume any classification of ridges.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset

/-- A tour starts at a specified state. At a site the next state depends only
on the exit. Elsewhere the motion is forced. -/
structure Machine (E Z : Type*) where
  start : Z
  input : Z → Option (E × Bool)
  exit : E → Bool → Z
  forced : Z → Z

namespace Machine

variable {E Z : Type*} [DecidableEq E] (M : Machine E Z)
variable {F G H : Finset E} {x y : E} {b : Bool} {t : ℕ}

/-- The outgoing position relative to the compared pair. -/
def bit (F : Finset E) (x : E) (b : Bool) : Bool := if x ∈ F then b else !b

/-- The step from the current position, including the prescribed connections. -/
def step (F : Finset E) (z : Z) : Z :=
  match M.input z with
  | none => M.forced z
  | some (x, b) => M.exit x (bit F x b)

/-- The position immediately before step `t`. -/
def run (F : Finset E) (t : ℕ) : Z := (M.step F)^[t] M.start

/-- The input at the current position, if it belongs to a site. -/
def visit (F : Finset E) (t : ℕ) := M.input (M.run F t)

/-- One bit per step suffices to compare the outgoing positions. -/
def record (F : Finset E) (t : ℕ) : Bool :=
  match M.visit F t with
  | none => false
  | some (x, b) => bit F x b

/-- The order in §3 compares the outgoing positions at the first difference.
We use the periodic continuation of a complete tour. -/
def key (F : Finset E) : Lex (ℕ → Bool) := toLex (M.record F)

/-- A closed traversal visiting each input of every site exactly once. -/
def Complete (F : Finset E) : Prop :=
  ∃ N : ℕ, M.run F N = M.start ∧ ∀ x b, ∃! i : ℕ, i < N ∧ M.visit F i = some (x,b)

/-- A contact is negative if its later input is visited first. Membership
of `x` in `F` is imposed separately. -/
def Negative (F : Finset E) (x : E) : Prop :=
  ∃ t, M.visit F t = some (x,true) ∧ ∀ i < t, M.visit F i ≠ some (x,false)

/-- The state at the beginning of a tour is independent of the contacts. -/
@[simp] theorem run_zero (F : Finset E) : M.run F 0 = M.start := rfl

/-- One more iteration takes the step from the current position. -/
theorem run_succ (F : Finset E) (i : ℕ) :
    M.run F (i+1) = M.step F (M.run F i) := Function.iterate_succ_apply' _ _ _

/-- The bit recorded at an input of a site. -/
theorem record_of_visit (h : M.visit F t = some (x,b)) :
    M.record F t = bit F x b := by simp [record, h]

/-- At a given input, equal exits are equivalent to equal decisions about membership. -/
theorem bit_eq_iff : bit F x b = bit G x b ↔ (x ∈ F ↔ x ∈ G) := by
  by_cases hf : x ∈ F <;> by_cases hg : x ∈ G <;> cases b <;> simp [bit, hf, hg]

/-- The initial segment of the record determines the next state. -/
theorem run_eq_of_record (h : ∀ i < t, M.record F i = M.record G i) :
    M.run F t = M.run G t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e := ih fun i hi => h i (by omega)
    have he := h t (by omega)
    rw [run_succ, run_succ, e]
    unfold record visit at he
    rw [e] at he
    unfold step
    cases hp : M.input (M.run G t) with
    | none => rfl
    | some p =>
      obtain ⟨x,b⟩ := p
      rw [hp] at he
      exact congrArg (M.exit x) he

/-- Two complete tours with the same key have the same contacts. -/
theorem key_injOn {X : Finset (Finset E)} (hc : ∀ F ∈ X, M.Complete F) :
    Set.InjOn M.key (X : Set (Finset E)) := by
  intro F hF G _ he
  have eq : M.record F = M.record G := congrArg ofLex he
  obtain ⟨N, -, hall⟩ := hc F hF
  ext x
  obtain ⟨i, ⟨-, hi⟩, -⟩ := hall x false
  have hg : M.visit G i = some (x,false) := by
    unfold visit
    rw [← M.run_eq_of_record (F := F) (fun j _ => congrFun eq j)]
    exact hi
  exact bit_eq_iff.mp (by rw [← M.record_of_visit hi, ← M.record_of_visit hg, eq])

/-- Contacts whose decisions agree along a prefix give the same record there. -/
theorem record_eq_of_agree (h : ∀ i < t, ∀ x b, M.visit F i = some (x,b) →
    (x ∈ F ↔ x ∈ H)) : ∀ i < t, M.record F i = M.record H i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have e : M.visit H i = M.visit F i :=
      congrArg M.input (M.run_eq_of_record fun j hj => ih j hj (by omega)).symm
    unfold record
    rw [e]
    cases hp : M.visit F i with
    | none => rfl
    | some p =>
      obtain ⟨x,b⟩ := p
      exact bit_eq_iff.mpr (h i hi x b hp)

/-- At a site's first visit its input bit determines the sign. -/
theorem negative_iff_of_first (v : M.visit F t = some (x,b))
    (h : ∀ i < t, ∀ c, M.visit F i ≠ some (x,c)) : M.Negative F x ↔ b = true := by
  constructor
  · rintro ⟨j, hj, hprev⟩
    rcases lt_trichotomy j t with lt | rfl | gt
    · exact (h j lt true hj).elim
    · simpa using v.symm.trans hj
    · cases b
      · exact (hprev t gt v).elim
      · rfl
  · rintro rfl
    exact ⟨t, v, fun i hi => h i hi false⟩

/-- **First difference**, §3, proof of Theorem 2. If `F` precedes `G`, then at
the first differing site either `F` has a positive contact or `G` has a negative
one. Every intermediate choice agreeing there with `F` also precedes `G`.
The last assertion will handle square links without a ridge classification. -/
theorem first_difference (hlt : M.key F < M.key G) :
    ∃ x, ((x ∈ F ∧ x ∉ G ∧ ¬ M.Negative F x) ∨
          (x ∈ G ∧ x ∉ F ∧ M.Negative G x)) ∧
      ∀ H : Finset E, F ∩ G ⊆ H → H ⊆ F ∪ G → (x ∈ F ↔ x ∈ H) → M.key H < M.key G := by
  change ∃ t, (∀ i < t, M.record F i = M.record G i) ∧ M.record F t < M.record G t at hlt
  obtain ⟨t, hprev, hlt⟩ := hlt
  have same : ∀ i ≤ t, M.visit F i = M.visit G i := fun i hi =>
    congrArg M.input (M.run_eq_of_record fun j hj => hprev j (by omega))
  have agree : ∀ i < t, ∀ x b, M.visit F i = some (x,b) → (x ∈ F ↔ x ∈ G) := by
    intro i hi x b v
    have w := (same i hi.le).symm.trans v
    exact bit_eq_iff.mp (by rw [← M.record_of_visit v, ← M.record_of_visit w, hprev i hi])
  cases v : M.visit F t with
  | none =>
    have w := (same t le_rfl).symm.trans v
    simp [record, v, w] at hlt
  | some p =>
    obtain ⟨x,b⟩ := p
    have w := (same t le_rfl).symm.trans v
    have hb : bit F x b < bit G x b := by
      rwa [M.record_of_visit v, M.record_of_visit w] at hlt
    have hn : ¬ (x ∈ F ↔ x ∈ G) := fun e => hb.ne (bit_eq_iff.mpr e)
    have first : ∀ i < t, ∀ c, M.visit F i ≠ some (x,c) :=
      fun i hi c vi => hn (agree i hi x c vi)
    have first' : ∀ i < t, ∀ c, M.visit G i ≠ some (x,c) :=
      fun i hi c vi => first i hi c ((same i hi.le).trans vi)
    refine ⟨x, ?_, ?_⟩
    · rw [M.negative_iff_of_first v first, M.negative_iff_of_first w first']
      by_cases hf : x ∈ F <;> by_cases hg : x ∈ G <;> cases b <;>
        simp [bit, hf, hg] at hb ⊢ <;> exact absurd hb (by decide)
    · intro H hlo hup hx
      have sameH : ∀ i < t, M.record F i = M.record H i := by
        apply M.record_eq_of_agree
        intro i hi u c hv
        have ha := agree i hi u c hv
        exact ⟨fun hu => hlo (mem_inter.mpr ⟨hu, ha.mp hu⟩),
          fun hu => (mem_union.mp (hup hu)).elim id ha.mpr⟩
      have wh : M.visit H t = some (x,b) :=
        (congrArg M.input (M.run_eq_of_record sameH)).symm.trans v
      refine ⟨t, fun i hi => (sameH i hi).symm.trans (hprev i hi), ?_⟩
      change M.record H t < M.record G t
      rw [M.record_of_visit wh, M.record_of_visit w, ← bit_eq_iff.mpr hx]
      exact hb
/-- Sorting the keys enumerates the facets injectively when the tours are complete.
No linear order on the sites is needed. -/
theorem exists_order {X : Finset (Finset E)} (hc : ∀ F ∈ X, M.Complete F) :
    ∃ (n : ℕ) (f : Fin n → Finset E), univ.image f = X ∧ StrictMono (M.key ∘ f) := by
  classical
  let K := X.image M.key
  let e := K.orderIsoOfFin rfl
  have pre : ∀ i : Fin K.card, ∃ F ∈ X, M.key F = (e i).val :=
    fun i => mem_image.mp (e i).property
  choose f hf he using pre
  refine ⟨K.card, f, ?_, ?_⟩
  · ext F
    constructor
    · rintro h
      obtain ⟨i, -, rfl⟩ := mem_image.mp h
      exact hf i
    · intro h
      obtain ⟨i, hi⟩ := e.surjective ⟨M.key F, mem_image_of_mem M.key h⟩
      exact mem_image.mpr ⟨i, mem_univ _, M.key_injOn hc (hf i) h
        ((he i).trans (congrArg Subtype.val hi))⟩
  · intro i j hij
    simp only [Function.comp_apply, he]
    exact e.strictMono hij

end Machine
end SymFun.HookRibbon.Circular.Tours
