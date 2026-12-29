import StanleyConj.UnionHorizontalCycles
import StanleyConj.MacdonaldFlowFlags

/-!
# The localized horizontal sum counts coordinate flags

Section 4 of `notes/skew_flag_lr/flag_pushforward.md` (643222a) reads
horizontal chains upwards. The skew-module flags of `MacdonaldFlowFlags`
remove cells starting at the output. Reverse the indices, with terminal
vertical strip of size zero, to identify the two finite sets.
-/

noncomputable section
namespace UnionCorr.Horizontal
open EnumerativeCombinatorics hiding lrCoeff
open Finset YoungDiagram SymFun MacdonaldFlow.SkewFlag
open scoped Classical

variable {μ lam : YoungDiagram} {l : ℕ}

/-- Equivalent tests for a horizontal strip, by columns or adjacent rows. -/
theorem horizontal_iff {r : ℕ} :
    lam ∈ hStrips μ r ↔ lam.size = μ.size + r ∧ IsHorizontalStrip μ lam := by
  rw [hStrips, mem_filter, PairForm.mem_partitionsOf]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro h ⟨i,j⟩ hx ⟨a,b⟩ hy he
    change j = b at he
    subst b
    have hu (t : ℕ) (ht : (t,j) ∈ lam.cells \ μ.cells) : t = μ.colLen j := by
      obtain ⟨ha,hb⟩ := mem_sdiff.mp ht
      have hn : ¬ t < μ.colLen j := fun hh => hb (mem_iff_lt_colLen.mpr hh)
      cases t with
      | zero => omega
      | succ t =>
        have hp : (t,j) ∈ μ := mem_iff_lt_rowLen.mpr
          ((mem_iff_lt_rowLen.mp ha).trans_le (h t))
        have := mem_iff_lt_colLen.mp hp
        omega
    rw [hu i hx, hu a hy]
  · intro h i
    by_contra! ht
    have ha : (i+1,μ.rowLen i) ∈ lam := mem_iff_lt_rowLen.mpr ht
    have hb : (i,μ.rowLen i) ∈ lam := lam.up_left_mem (Nat.le_succ _) le_rfl ha
    have hn : (i,μ.rowLen i) ∉ μ := by simp [mem_iff_lt_rowLen]
    have he := h _ (mem_sdiff.mpr ⟨ha,fun hh => hn (μ.up_left_mem (Nat.le_succ _) le_rfl hh)⟩)
      _ (mem_sdiff.mpr ⟨hb,hn⟩) rfl
    simp at he

/-- A vertical terminal strip of length zero identifies the last diagram. -/
theorem terminal_zero : lam ∈ vStrips μ 0 ↔ lam = μ := by
  rw [vStrips, mem_filter, PairForm.mem_partitionsOf, Nat.add_zero]
  constructor
  · rintro ⟨he,hl,_⟩
    exact le_antisymm (cells_subset_iff.mp (eq_of_subset_of_card_le
      (cells_subset_iff.mpr hl) he.le).ge) hl
  · rintro rfl
    exact ⟨rfl,le_rfl,fun i => Nat.le_succ _⟩

/-- A chain of diagrams with both endpoints specified. -/
def Path (μ lam : YoungDiagram) (d : Fin l → ℕ) :=
  {f : Fin (l+1) → YoungDiagram // f 0 = μ ∧
    (∀ i : Fin l, f i.succ ∈ hStrips (f i.castSucc) (d i)) ∧ f (Fin.last l) = lam}

/-- Every stage lies between the endpoints. -/
theorem Path.bounds {d : Fin l → ℕ} (p : Path μ lam d) (i : Fin (l+1)) :
    μ ≤ p.val i ∧ p.val i ≤ lam := by
  have hm : Monotone p.val := Fin.monotone_iff_le_succ.mpr fun j =>
    (horizontal_iff.mp (p.prop.2.1 j)).2.1
  exact ⟨p.prop.1.ge.trans (hm (Fin.zero_le i)), (hm (Fin.le_last i)).trans p.prop.2.2.le⟩

/-- Reverse the chain to use the convention of the coordinate flag module. -/
def pathEquiv (d : Fin l → ℕ) : Path μ lam d ≃ PieriChain μ lam (fun i => d i.rev) 0 where
  toFun p := ⟨fun i => ⟨p.val i.rev,p.bounds _⟩, by
    simp only [Fin.rev_zero, Fin.rev_last, Fin.rev_castSucc, Fin.rev_succ, terminal_zero]
    exact ⟨p.prop.2.2,fun i => p.prop.2.1 i.rev,p.prop.1⟩⟩
  invFun p := ⟨fun i => (p.val i.rev).val, by
    simp only [Fin.rev_zero, Fin.rev_last, Fin.rev_castSucc, Fin.rev_succ]
    exact ⟨terminal_zero.mp p.prop.2.2,fun i => by simpa using p.prop.2.1 i.rev,p.prop.1⟩⟩
  left_inv p := by apply Subtype.ext; funext i; simp
  right_inv p := by apply Subtype.ext; funext i; apply Subtype.ext; simp


/-- Append a specified tail to the first horizontal step. -/
def prepend (d : Fin (l+1) → ℕ)
    (u : Σ ρ : ↥(nextShapes μ (d 0)), Path (youngDiagramOf ρ.val) lam (fun i : Fin l => d i.succ)) :
    Path μ lam d :=
  ⟨Fin.cons μ u.2.val, by
    refine ⟨by simp, ?_, ?_⟩
    · rw [Fin.forall_fin_succ]
      constructor
      · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, u.2.prop.1]
        exact horizontal_iff.mpr ⟨card_cells_youngDiagramOf _, (mem_filter.mp u.1.prop).2⟩
      · intro i
        simpa only [← Fin.succ_castSucc, Fin.cons_succ] using u.2.prop.2.1 i
    · rw [← Fin.succ_last, Fin.cons_succ]
      exact u.2.prop.2.2⟩

/-- Every nonempty chain splits uniquely at its first strip. -/
theorem prepend_bijective (d : Fin (l+1) → ℕ) :
    Function.Bijective (prepend (μ := μ) (lam := lam) d) := by
  constructor
  · rintro ⟨ρ,p⟩ ⟨σ,q⟩ h
    have he (i : Fin (l+1)) : p.val i = q.val i := by
      have hh := congrFun (congrArg Subtype.val h) i.succ
      simpa only [prepend,Fin.cons_succ] using hh
    have hr : ρ = σ := Subtype.ext (youngDiagramOf_injective _
      (p.prop.1.symm.trans ((he 0).trans q.prop.1)))
    subst σ
    rw [show p = q from Subtype.ext (funext he)]
  · intro p
    have hp := horizontal_iff.mp (p.prop.2.1 0)
    rw [Fin.castSucc_zero, p.prop.1] at hp
    obtain ⟨ρ,hρ⟩ := exists_youngDiagramOf_eq _ hp.1
    have hm : ρ ∈ nextShapes μ (d 0) :=
      mem_filter.mpr ⟨mem_univ _,hρ.symm ▸ hp.2⟩
    refine ⟨⟨⟨ρ,hm⟩,⟨fun i => p.val i.succ,hρ.symm,?_,p.prop.2.2⟩⟩,?_⟩
    · intro i
      exact p.prop.2.1 i.succ
    · apply Subtype.ext
      funext i
      cases i using Fin.cases with
      | zero => simpa only [prepend,Fin.cons_zero] using p.prop.1.symm
      | succ i => simp only [prepend,Fin.cons_succ]

/-- Finite chains, including the length-zero case. -/
instance pathFinite (d : Fin l → ℕ) : Finite (Path μ lam d) := by
  induction l generalizing μ with
  | zero =>
    have : Subsingleton (Path μ lam d) := ⟨fun p q => Subtype.ext (funext fun i => by
      have hi : i = 0 := by omega
      rw [hi,p.prop.1,q.prop.1])⟩
    infer_instance
  | succ l ih =>
    have (ρ : ↥(nextShapes μ (d 0))) :
        Finite (Path (youngDiagramOf ρ.val) lam (fun i : Fin l => d i.succ)) := ih _
    exact Finite.of_surjective _ (prepend_bijective d).2

/-- The recursive sum is the cardinality of the chain set. -/
theorem chains_card_path (d : Fin l → ℕ) :
    chains (List.ofFn fun i => (d i : ℤ)) μ lam = (Nat.card (Path μ lam d) : ℚ) := by
  induction l generalizing μ with
  | zero =>
    rw [List.ofFn_zero,chains]
    split_ifs with h
    · subst lam
      have : Unique (Path μ μ d) :=
        { default := ⟨fun _ => μ,rfl,fun i => Fin.elim0 i,rfl⟩
          uniq := fun p => Subtype.ext (funext fun i => by
            have hi : i = 0 := by omega
            rw [hi]; exact p.prop.1) }
      simp
    · have : IsEmpty (Path μ lam d) := ⟨fun p => h (p.prop.1.symm.trans p.prop.2.2)⟩
      simp
  | succ l ih =>
    rw [List.ofFn_succ,chains, Nat.card_congr (Equiv.ofBijective _ (prepend_bijective d)).symm,
      Nat.card_sigma, Nat.cast_sum]
    simp only [Int.natCast_nonneg, not_lt.mpr, ↓reduceIte, Int.toNat_natCast, ih]
    rw [← sum_attach]
    rfl

/-- The localized horizontal chain sum is the number of coordinate flags
in the skew module with the steps reversed and no terminal quotient. -/
theorem chains_card_fixedFlag (h : μ ≤ lam) (d : Fin l → ℕ) :
    chains (List.ofFn fun i => (d i : ℤ)) μ lam =
      (Nat.card (FixedFlag μ lam (fun i => d i.rev) 0) : ℚ) := by
  rw [chains_card_path, Nat.card_congr ((pathEquiv d).trans (pieriEquivFixedFlag h _ 0))]

/-- Coordinate flags for a signed word. A negative dimension increment
gives zero, including when truncation would have produced a valid flag. -/
def flagCount (μ lam : YoungDiagram) (d : Fin l → ℤ) : ℚ :=
  if ∀ i, 0 ≤ d i then
    (Nat.card (FixedFlag μ lam (fun i => (d i.rev).toNat) 0) : ℚ)
  else 0

/-- The flag interpretation extends to the signed words in the determinant. -/
theorem chains_flagCount (h : μ ≤ lam) (d : Fin l → ℤ) :
    chains (List.ofFn d) μ lam = flagCount μ lam d := by
  unfold flagCount
  split_ifs with hd
  · simpa only [Int.toNat_of_nonneg (hd _)] using
      chains_card_fixedFlag h (fun i => (d i).toNat)
  · obtain ⟨i,hi⟩ := not_forall.mp hd
    have hz : word (List.ofFn d) = 0 := by
      rw [word, List.map_ofFn, List.prod_ofFn]
      apply prod_eq_zero (mem_univ i)
      simp [Function.comp_apply, hInt, lt_of_not_ge hi]
    rw [chains_eq, hz, mul_zero, SchurFacts.hallForm_zero_left]

/-- The signed count of coordinate flags computes the Schur coefficient
directly, without the endpoint comparison or the tableau theorem. -/
theorem flag_sum_eq_lrCoeff (ν : YoungDiagram) (h : μ ≤ lam) (hl : ν.length ≤ l) :
    (∑ σ : Equiv.Perm (Fin l), ((Equiv.Perm.sign σ : ℤ) : ℚ) *
      flagCount μ lam (fun j => (ν.rowLen (σ j) : ℤ) - ((σ j : ℕ) : ℤ) + j)) = lrCoeff μ ν lam := by
  rw [← column_sum μ ν lam hl]
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (chains_flagCount h _).symm

/-- In the localized endpoint model the actual normalized union cone is
a signed sum of coordinate flags, for any padded determinant size. -/
theorem coefficient_eq_flag_sum_of_endpoint (H : Endpoint cone)
    (ν : YoungDiagram) (hs : lam.size = μ.size + ν.size) (h : μ ≤ lam) (hl : ν.length ≤ l) :
    coefficient μ ν lam = ∑ σ : Equiv.Perm (Fin l), ((Equiv.Perm.sign σ : ℤ) : ℚ) *
      flagCount μ lam (fun j => (ν.rowLen (σ j) : ℤ) - ((σ j : ℕ) : ℤ) + j) := by
  rw [coefficient_eq_lrCoeff_of_endpoint H μ ν lam hs, flag_sum_eq_lrCoeff ν h hl]

end UnionCorr.Horizontal
