import StanleyConj.HookRibbonInitialTriangular
import StanleyConj.HookRibbonInitialRankMark

/-!
# Local matrix form of the stack orbit

Codex, `bdd_circular_facets.md` §3, Lemma 4, at 52e4bc7 (unpublished).
Work in the two full squares, in local rather than physical indexing.
The closure contains arbitrary matching weights, even zero, and permits
specializations along affine lines.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Matrix MvPolynomial

variable {p : ℕ} {pos : Bool} {L : List (ℕ × ℕ)} {S : Finset (LSite p)}
  {M N : LineBlocks p}

/-- Local source and target positions of an entry in a full square. -/
def localArc (t : Bool) (i j : Fin p) := (2*i.val+t.toNat,2*j.val+(!t).toNat)

/-- Any entry of Lemma 4 must start at a marked position and end at
a later unmarked position. -/
def StackAllowed (S : Finset (LSite p)) (t : Bool) (i j : Fin p) : Prop :=
  2*i.val+t.toNat ∈ marked S ∧ 2*j.val+(!t).toNat ∉ marked S ∧ i.val+t.toNat ≤ j.val

/-- A pair of blocks supported on the entries in Lemma 4. -/
def StackSparse (S : Finset (LSite p)) (M : LineBlocks p) : Prop :=
  ∀ t i j, M t j i ≠ 0 → StackAllowed S t i j

/-- Matching closure in the local indexing of the two squares. -/
def InMatching (pos : Bool) (L : List (ℕ × ℕ)) (M : LineBlocks p) : Prop :=
  ∃ x ∈ matchingClosure p pos L, localBlocks pos x = M

/-- All full square entries in local indexing determine the point. -/
theorem localBlocks_injective (pos : Bool) : Function.Injective (localBlocks (p := p) pos) := by
  intro x y h
  have he (t i j) : x (lineEntry pos t i j) = y (lineEntry pos t i j) :=
    congrArg (fun M : LineBlocks p => M t j i) h
  funext c
  cases c with
  | A r s =>
    cases pos
    · simpa [lineEntry] using he true s.rev r.rev
    · exact he false s r
  | B r s =>
    cases pos
    · simpa [lineEntry] using he false s.rev r.rev
    · exact he true s r

/-- A nonzero scaling of a direction through a point can be sent to
zero in the matching closure. -/
theorem matchingClosure_affine {x y : NCoord p → ℂ}
    (h : ∀ z : ℂ, z ≠ 0 → (fun c => x c + z * y c) ∈ matchingClosure p pos L) :
    x ∈ matchingClosure p pos L := by
  apply mem_zeroLocus_iff.mpr
  intro f hf
  let W (c : NCoord p) := Polynomial.C (x c) + Polynomial.X * Polynomial.C (y c)
  have hzero : aeval W f = 0 := by
    apply punctured_zero
    intro z hz
    rw [← Polynomial.coe_aeval_eq_eval,comp_aeval_apply]
    simp only [W,Polynomial.coe_aeval_eq_eval,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X]
    exact mem_zeroLocus_iff.mp (h z hz) f hf
  have he := comp_aeval_apply W (Polynomial.aeval (0 : ℂ)) f
  rw [hzero] at he
  simpa [W] using he.symm

/-- The closure test in block form admits the same affine specializations. -/
theorem InMatching.affine (h : ∀ z : ℂ, z ≠ 0 → InMatching pos L (M + z • N)) :
    InMatching pos L M := by
  obtain ⟨a,_,ha⟩ := h 1 one_ne_zero
  obtain ⟨b,_,hb⟩ := h 2 two_ne_zero
  have he (z : ℂ) : localBlocks pos (fun c => (2*a c-b c) + z * (b c-a c)) = M + z • N := by
    ext t j i
    have h₁ := congrArg (fun V : LineBlocks p => V t j i) ha
    have h₂ := congrArg (fun V : LineBlocks p => V t j i) hb
    simp only [localBlocks,Matrix.of_apply,Pi.add_apply,Pi.smul_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul] at h₁ h₂ ⊢
    linear_combination (2-z)*h₁ + (z-1)*h₂
  refine ⟨fun c => 2*a c-b c,matchingClosure_affine (y := fun c => b c-a c) ?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,hx'⟩ := h z hz
    rwa [localBlocks_injective pos ((he z).trans hx'.symm)]
  · simpa using he 0

/-- Block operations on the source colour s, including the action on
the opposite block. -/
def blockShear (t : Bool) (i j : Fin p) (u : ℂ) (M : LineBlocks p) : LineBlocks p :=
  fun s => if s = t then M s * transvection i j (-u) else transvection i j u * M s

/-- Undo a clearing operation in the closure. -/
theorem InMatching.undo {t : Bool} {i j : Fin p} {u : ℂ} (hij : j < i)
    (h : InMatching pos L (blockShear t i j u M)) : InMatching pos L M := by
  obtain ⟨x,hx,he⟩ := h
  refine ⟨_,matchingClosure_localShear hx t hij (-u),?_⟩
  funext s
  rw [localBlocks_shear,he]
  have hi : transvection i j (-u) * transvection i j u = 1 := by
    rw [transvection_mul_transvection_same _ _ hij.ne',neg_add_cancel,transvection_zero]
  by_cases hs : s = t
  · simp [blockShear,hs,Matrix.mul_assoc,hi]
  · simp [blockShear,hs,← Matrix.mul_assoc,hi]

end SymFun.HookRibbon.Circular
