import StanleyConj.HookRibbonInitialKernelBlock
import StanleyConj.HookRibbonInitialStackOrbit

/-!
# The endpoint limit contains the simultaneous family (5)

Codex, `bdd_circular_facets.md` §4 (4)–(6), at 52e4bc7 (unpublished).
The construction is simultaneous in both colours and uses arbitrary
stack coefficients. The test for the next degeneration only concerns
explicit products of triangular matrices.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Matrix MvPolynomial

variable {p a b : ℕ} {S : Finset (LSite p)} {pos : Bool} {M : LineBlocks p}

/-- Read local entries on the chosen line, extending by zero. -/
def readLine {R : Type} [Zero R] (pos : Bool) (M : Bool → Matrix (Fin p) (Fin p) R)
    (c : NCoord p) : R :=
  if sitePos (coordSite c) = pos then
    M (lineArrow c).col (lineArrow c).tgt (lineArrow c).src
  else 0

/-- The closure is supported on the line, so restriction and extension
recover a point of the same closure. -/
theorem InMatching.read {L : List (ℕ × ℕ)} (h : InMatching pos L M) :
    readLine pos M ∈ matchingClosure p pos L := by
  obtain ⟨x,hx,rfl⟩ := h
  have he : readLine pos (localBlocks pos x) = x := by
    funext c
    rw [readLine]
    split
    next hc =>
      rw [localBlocks,Matrix.of_apply,lineEntry_site,← hc,lineArrow]
      have he : siteCoord (coordSite c) = c := siteEquiv.right_inv c
      refine Eq.trans ?_ (congrArg x he)
      cases coordSite c <;> rfl
    next hc => exact (matchingClosure_zero hx c hc).symm
  rwa [he]

/-- The selected values of (5). The free scalar for each ray is
multiplied by the last coefficient of its kernel column. -/
def KernelTilt.lastColumns (V : KernelTilt p) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun r i => V.g r (V.last i) * V.K (V.last i) i

/-- Equation (5), extended from the completed source basis to the
standard basis. Each K has determinant one. -/
def endpointBlocks (H : Bool → KernelTilt p) (A : LineBlocks p) : LineBlocks p :=
  fun t => (H (!t)).lastColumns * A t * (H t).K.adjugate

/-- This family has no parameter or weight in its definition. We allow
any completed lower unitriangular bases and last positions, and any
coefficients supported on allowed entries. -/
def endpointFamily (pos : Bool) (S : Finset (LSite p)) : Set (NCoord p → ℂ) :=
  {x | ∃ (H : Bool → KernelTilt p) (A : LineBlocks p),
    StackSparse S A ∧ x = readLine pos (endpointBlocks H A)}

variable (H : Bool → KernelTilt p) (A : LineBlocks p) {w : Fin p → ℕ}

/-- Both polynomial blocks using the same basis data on each colour. -/
def endpointArc (w : Fin p → ℕ) (t : Bool) :=
  KernelTilt.block (H t) (H (!t)) w (A t)

/-- The values of the polynomial construction at zero recover the
parameter-free matrices in the endpoint family. -/
theorem endpointArc_zero (hw : StrictMono w) (t : Bool) (r x : Fin p) :
    (endpointArc H A w t r x).eval 0 = endpointBlocks H A t r x := by
  let U := H t
  let V := H (!t)
  let W := (endpointArc H A w t).map (Polynomial.eval 0)
  have he : W * U.K = V.lastColumns * A t := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    exact KernelTilt.block_zero U V w (A t) hw i j
  have hd : U.K.det = 1 := by
    rw [det_of_isLowerTriangular _ U.K_lower]
    simp [U.K_diag]
  have hx := congrArg (fun B => B * U.K.adjugate) he
  rw [Matrix.mul_assoc,Matrix.mul_adjugate,hd,one_smul,Matrix.mul_one] at hx
  exact congrArg (fun B : Matrix (Fin p) (Fin p) ℂ => B r x) hx

/-- On each nonzero fibre the stack sparsity of the free entries
puts the two scaled blocks in the original matching closure. -/
theorem endpointArc_scaled (hs : LineFace a b S) (ha : StackSparse S A)
    (hw : StrictMono w) {z : ℂ} (hz : z ≠ 0) :
    InMatching pos (label S)
      (fun t => KernelTilt.scaledBlock (H t) (H (!t)) w (A t) z) := by
  let C : LineBlocks p := fun t => (H (!t)).scaledCoeffs w (A t) z
  have hc : StackSparse S C := by
    intro t i j h
    exact ha t i j fun he => h (by simp [C,KernelTilt.scaledCoeffs,he])
  obtain ⟨x,hx,he⟩ := hc.inMatching pos hs
  apply matchingClosure_intertwine (B := fun t => (H t).normalized w z) hx
    (fun t => (H t).normalized_lower w z) (fun t => (H t).normalized_diag w hz)
  intro t
  rw [he]
  exact KernelTilt.scaledBlock_mul _ _ _ _ hw hz

/-- **Endpoint degeneration, (5)–(6).** For every line face and
every strictly increasing sequence of weights the full family (5)
lies in the endpoint limit of the orbit of the stack matching.
No rank attainment or genericity hypothesis is used here. -/
theorem endpointFamily_subset_weightLimit (hs : LineFace a b S) (hw : StrictMono w) :
    endpointFamily pos S ⊆ weightLimit (endpointWeight w) (matchingOrbit p pos (label S)) := by
  rintro _ ⟨H,A,ha,rfl⟩
  apply mem_weightLimit_of_arc (readLine pos (endpointArc H A w))
  · intro c
    simp only [readLine]
    split
    · exact endpointArc_zero H A hw _ _ _
    · exact Polynomial.eval_zero
  · intro z hz
    have he := (endpointArc_scaled (pos := pos) H A hs ha hw hz).read
    have heq : (fun c => z ^ endpointWeight w c *
        (readLine pos (endpointArc H A w) c).eval z) =
        readLine pos (fun t => KernelTilt.scaledBlock (H t) (H (!t)) w (A t) z) := by
      funext c
      simp only [readLine,KernelTilt.scaledBlock,Matrix.of_apply,endpointArc,endpointWeight]
      split
      · rfl
      · simp
    rw [heq]
    exact he

/-- Zariski closure of (5) remains in the endpoint limit, including
all degree-dependent weights of the chain order. -/
theorem endpointFamily_closure (hs : LineFace a b S) (D : ℕ) :
    zeroLocus ℂ (vanishingIdeal ℂ (endpointFamily pos S)) ⊆ matchingLimit p pos (label S) D :=
  closure_subset_weightLimit (endpointFamily_subset_weightLimit hs (endpointScale_strictMono D))

end SymFun.HookRibbon.Circular
