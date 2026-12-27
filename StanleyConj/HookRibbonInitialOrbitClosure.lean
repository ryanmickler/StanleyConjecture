import StanleyConj.HookRibbonInitialLineLimit

/-!
# Triangular operations in local line coordinates

Codex, `bdd_circular_facets.md` §3, Lemma 4, and §4, commit 52e4bc7
(unpublished). Conjugation acts on the closure of the matching orbit. We
change the colour and reverse the indices when converting an operation
on the second line to physical coordinates.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial Matrix

variable {p : ℕ} {pos : Bool} {L : List (ℕ × ℕ)}

/-- The Zariski closure of the matching orbit, including all choices
of nonzero arc weights. -/
def matchingClosure (p : ℕ) (pos : Bool) (L : List (ℕ × ℕ)) :=
  zeroLocus ℂ (vanishingIdeal ℂ (matchingOrbit p pos L))

/-- No operation in the generating family puts an entry on the
opposite line. -/
theorem matchingOrbit_zero {x : NCoord p → ℂ} (h : x ∈ matchingOrbit p pos L)
    (c : NCoord p) (hc : sitePos (coordSite c) ≠ pos) : x c = 0 := by
  obtain ⟨u,hu⟩ := h
  induction hu with
  | base => simp [lineSeed,hc]
  | @shear x _ t i j hij z ih =>
    by_cases he : (shearTerm t i j c).1 = 0
    · simp [lineShear,ih,he]
    have hn := mt (shearOrder_bound t hij c he).2.2 hc
    simp [lineShear,ih,hn]

/-- Coordinate zeros persist on the closure. -/
theorem matchingClosure_zero {x : NCoord p → ℂ} (h : x ∈ matchingClosure p pos L)
    (c : NCoord p) (hc : sitePos (coordSite c) ≠ pos) : x c = 0 := by
  have he : X c ∈ vanishingIdeal ℂ (matchingOrbit p pos L) := by
    apply mem_vanishingIdeal_iff.mpr
    intro v hv
    rw [aeval_X]
    exact matchingOrbit_zero hv c hc
  simpa using mem_zeroLocus_iff.mp h _ he

/-- On an orbit point, elementary conjugation is the prescribed line
operation, because coordinates on the other line vanish. -/
theorem matchingOrbit_shear {x : NCoord p → ℂ} (hx : x ∈ matchingOrbit p pos L)
    (t : Bool) {i j : Fin p} (h : Towards pos i j) (u : ℂ) :
    shearPoint t i j u x ∈ matchingOrbit p pos L := by
  have he : shearPoint t i j u x = lineShear pos t i j u x := by
    funext c
    simp only [shearPoint,lineShear]
    split
    next => rfl
    next hn => rw [matchingOrbit_zero hx _ hn,mul_zero]
  rw [he]
  obtain ⟨v,hv⟩ := hx
  exact ⟨v,hv.shear t h u⟩

/-- Polynomial substitution extends the elementary action to the closure. -/
theorem matchingClosure_shear {x : NCoord p → ℂ} (hx : x ∈ matchingClosure p pos L)
    (t : Bool) {i j : Fin p} (h : Towards pos i j) (u : ℂ) :
    shearPoint t i j u x ∈ matchingClosure p pos L := by
  let P (c : NCoord p) : MvPolynomial (NCoord p) ℂ :=
    X c + C (u * (shearTerm t i j c).1) * X (shearTerm t i j c).2
  have he (v : NCoord p → ℂ) (f : MvPolynomial (NCoord p) ℂ) :
      aeval v (aeval P f) = aeval (shearPoint t i j u v) f := by
    rw [comp_aeval_apply]
    simp [P]
    rfl
  apply mem_zeroLocus_iff.mpr
  intro f hf
  rw [← he]
  apply mem_zeroLocus_iff.mp hx
  apply mem_vanishingIdeal_iff.mpr
  intro v hv
  rw [he]
  exact mem_vanishingIdeal_iff.mp hf _ (matchingOrbit_shear hv t h u)

/-- The two square matrices in the indexing of the chosen line,
including all the zeros on the other line. -/
def localBlocks (pos : Bool) (x : NCoord p → ℂ) (t : Bool) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun r s => x (lineEntry pos t s r)

/-- A local elementary operation, converted to the original indexing. -/
def localShear (pos t : Bool) (i j : Fin p) (u : ℂ) (x : NCoord p → ℂ) :=
  if pos then shearPoint t i j u x else shearPoint (!t) i.rev j.rev u x

/-- Elementary operations towards larger local indices are available
in either orientation. -/
theorem matchingClosure_localShear {x : NCoord p → ℂ} (hx : x ∈ matchingClosure p pos L)
    (t : Bool) {i j : Fin p} (h : j < i) (u : ℂ) :
    localShear pos t i j u x ∈ matchingClosure p pos L := by
  cases pos
  · exact matchingClosure_shear hx (!t) (Fin.rev_lt_rev.mpr h) u
  · exact matchingClosure_shear hx t h u

/-- Entries of the local operation on the two blocks. The target
block gains a row and the source block loses a column. -/
theorem localBlocks_shear (pos t : Bool) (i j : Fin p) (u : ℂ) (x : NCoord p → ℂ)
    (s : Bool) :
    localBlocks pos (localShear pos t i j u x) s =
      if s = t then localBlocks pos x s * transvection i j (-u)
      else transvection i j u * localBlocks pos x s := by
  ext r k
  by_cases hr : r = i <;> by_cases hk : k = j <;>
    cases pos <;> cases t <;> cases s <;>
    simp [localBlocks,lineEntry,localShear,shearPoint,shearTerm,hr,hk]

end SymFun.HookRibbon.Circular
