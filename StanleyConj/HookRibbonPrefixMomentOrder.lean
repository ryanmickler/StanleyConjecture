import StanleyConj.HookRibbonPrefixMomentGaps
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Module.BigOperators

/-!
# Ordering the entries of a pinned integer array

For `prefix_count.md` §6 at `6ea539c`, a label increasing on every
defining edge breaks ties in the weak count. Its negative breaks ties
in the strict count. Both counts therefore use the same extensions.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.PrefixMoment

open Finset

variable {ι : Type} {d : ℕ} {E : ι → ι → Prop} {p : ι}
  {l x : ι → ℤ} {s : Bool}

/-- An increasing enumeration of the vertices for the edge relation E. -/
abbrev Extension (E : ι → ι → Prop) (d : ℕ) :=
  {e : Fin (d+1) ≃ ι // ∀ i j, E i j → e.symm i < e.symm j}

/-- A pinned array satisfying the weak or strict edge conditions. -/
def Fits (E : ι → ι → Prop) (p : ι) (s : Bool) (x : ι → ℤ) : Prop :=
  x p = 0 ∧ ∀ i j, E i j → if s then x i < x j else x i ≤ x j

/-- Tie order for the two kinds of array. -/
def tie (s : Bool) (l : ι → ℤ) (i : ι) := if s then -l i else l i

/-- Sort first by the entry, then by the prescribed tie order. -/
def key (s : Bool) (l x : ι → ℤ) (i : ι) : Lex (ℤ × ℤ) :=
  toLex (x i,tie s l i)

/-- Distinct labels give distinct complete sort keys. -/
theorem key_inj (hl : Function.Injective l) (s : Bool) (x : ι → ℤ) :
    Function.Injective (key s l x) := by
  intro i j e
  have h := congrArg (fun z : Lex (ℤ × ℤ) => (ofLex z).2) e
  apply hl
  cases s <;> simpa [key,tie] using h

/-- With increasing labels, sorting a valid array gives a linear extension. -/
theorem exists_extension [Fintype ι] (hd : Fintype.card ι = d+1)
    (hl : Function.Injective l) (he : ∀ i j, E i j → l i < l j)
    (h : Fits E p s x) :
    ∃ e : Extension E d, StrictMono (key s l x ∘ e.val) := by
  let u := (Fintype.equivFinOfCardEq hd).symm
  let e := (Tuple.sort (key s l x ∘ u)).trans u
  have sm : StrictMono (key s l x ∘ e) :=
    (Tuple.monotone_sort (key s l x ∘ u)).strictMono_of_injective ((key_inj hl s x).comp e.injective)
  refine ⟨⟨e,?_⟩,sm⟩
  intro i j hij
  apply sm.lt_iff_lt.mp
  simp only [Function.comp_apply,Equiv.apply_symm_apply,key,Prod.Lex.toLex_lt_toLex]
  have hh := h.2 i j hij
  have hh' := he i j hij
  cases s <;> simp [tie] at * <;> omega

/-- An enumeration strictly increasing in the keys is unique. -/
theorem extension_unique (hl : Function.Injective l) {e f : Extension E d}
    (h : StrictMono (key s l x ∘ e.val)) (k : StrictMono (key s l x ∘ f.val)) :
    e = f := by
  let g := key s l x ∘ e.val
  let σ := f.val.trans e.val.symm
  have e₁ : g ∘ Equiv.refl (Fin (d+1)) = key s l x ∘ e.val := rfl
  have e₂ : g ∘ σ = key s l x ∘ f.val := by
    funext i
    simp [g,σ]
  have eq := Tuple.unique_monotone (e₁.symm ▸ h.monotone : Monotone (g ∘ Equiv.refl _))
    (e₂.symm ▸ k.monotone : Monotone (g ∘ σ))
  rw [e₁,e₂] at eq
  exact Subtype.ext (Equiv.ext fun i => key_inj hl s x (congrFun eq i))

/-- Conversely, a sorted array on a linear extension satisfies all edge tests. -/
theorem fits_of_sorted (he : ∀ i j, E i j → l i < l j) {e : Extension E d}
    (h : StrictMono (key s l x ∘ e.val)) (hp : x p = 0) : Fits E p s x := by
  refine ⟨hp,fun i j hij => ?_⟩
  have h₁ := h (e.property i j hij)
  have h₂ := he i j hij
  simp only [Function.comp_apply,Equiv.apply_symm_apply,key,Prod.Lex.toLex_lt_toLex] at h₁
  cases s <;> simp [tie] at h₁ ⊢ <;> omega

/-- A gap must be positive exactly when the tie order decreases. -/
def required (s : Bool) (l : ι → ℤ) (e : Extension E d) (i : Fin d) : ℤ :=
  if tie s l (e.val i.castSucc) < tie s l (e.val i.succ) then 0 else 1

/-- Reversing the tie order complements each required step. -/
theorem required_add (hl : Function.Injective l) (e : Extension E d) (i : Fin d) :
    required true l e i + required false l e i = 1 := by
  have h := (hl.comp e.val.injective).ne (Fin.castSucc_lt_succ (i := i)).ne
  simp only [Function.comp_apply] at h
  simp only [required,tie,ite_true,Bool.false_eq_true,ite_false]
  split_ifs <;> omega

/-- Sorting by the keys is equivalent to the lower bounds on adjacent gaps. -/
theorem sorted_iff (e : Extension E d) :
    StrictMono (key s l x ∘ e.val) ↔ ∀ i : Fin d, required s l e i ≤
      x (e.val i.succ) - x (e.val i.castSucc) := by
  rw [Fin.strictMono_iff_lt_succ]
  apply forall_congr'
  intro i
  simp only [required,key,Function.comp_apply,Prod.Lex.toLex_lt_toLex]
  split_ifs <;> omega

/-- The pinned step vector with a single rise after position i. -/
def rise (p : ι) (e : Extension E d) (i : Fin d) (j : ι) : ℤ :=
  (if i.castSucc < e.val.symm j then 1 else 0) -
  (if i.castSucc < e.val.symm p then 1 else 0)

/-- The adjacent differences of a single rise form a unit vector. -/
theorem rise_diff (p : ι) (e : Extension E d) (i j : Fin d) :
    rise p e i (e.val j.succ) - rise p e i (e.val j.castSucc) =
    if i = j then 1 else 0 := by
  simp only [rise,Equiv.symm_apply_apply, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
  split_ifs <;> omega

/-- The single rise obeys the weak constraints and is nonzero. -/
theorem rise_valid (p : ι) (e : Extension E d) (i : Fin d) :
    Fits E p false (rise p e i) ∧ rise p e i ≠ 0 := by
  refine ⟨⟨by simp [rise],fun j k hjk => ?_⟩,?_⟩
  · have := e.property j k hjk
    simp only [rise,Bool.false_eq_true,ite_false]
    split_ifs <;> omega
  intro h
  have := rise_diff p e i i
  simp [h] at this

/-- Sum the pinned steps with their prescribed and free multiplicities. -/
def fill (s : Bool) (p : ι) (l : ι → ℤ) (e : Extension E d) (g : Fin d → ℕ) :
    ι → ℤ := ∑ i, (required s l e i + g i) • rise p e i

/-- The pin fixes the additive constant for any list of gaps. -/
theorem fill_pin (s : Bool) (p : ι) (l : ι → ℤ) (e : Extension E d) (g : Fin d → ℕ) :
    fill s p l e g p = 0 := by
  simp [fill,sum_apply,rise]

/-- The construction recovers the exact adjacent gaps. -/
theorem fill_diff (s : Bool) (p : ι) (l : ι → ℤ) (e : Extension E d)
    (g : Fin d → ℕ) (i : Fin d) :
    fill s p l e g (e.val i.succ) - fill s p l e g (e.val i.castSucc) =
      required s l e i + g i := by
  simp only [fill,sum_apply,Pi.smul_apply,← sum_sub_distrib,← smul_sub,rise_diff]
  simp

/-- The resulting array is sorted by its prescribed extension. -/
theorem fill_sorted (s : Bool) (p : ι) (l : ι → ℤ) (e : Extension E d)
    (g : Fin d → ℕ) : StrictMono (key s l (fill s p l e g) ∘ e.val) :=
  (sorted_iff e).mpr fun i => by rw [fill_diff]; omega

end SymFun.HookRibbon.Circular.PrefixMoment
