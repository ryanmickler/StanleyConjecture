import StanleyConj.HoneycombProduct

/-!
# Reading the Stanley diagram from boundary cuts alone

The binary rule in `notes/stanley_honeycomb_formula.md` (6d4d077, §The formula)
has input shapes at the leaves, componentwise sums and transpositions.
No child Schur coefficients occur in `Cuts`, `Cuts.space` or `Cuts.diagram`.
For correctness, a lower bound propagates from the leaves to the root.
Multiplicity one at the root then forces multiplicity one at every node.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram Horn
open scoped Classical

variable {n : ℕ} {T A B : Triple}

/-- A tree of boundary cuts. The only leaf data are a shape of size
at most one and its position as the input equal to the output. -/
inductive Cuts : Triple → Type
  | leaf {T : Triple} (small : T.lam.size ≤ 1)
      (shape : T = ⟨⊥,T.lam,T.lam⟩ ∨ T = ⟨T.lam,⊥,T.lam⟩) : Cuts T
  | split {T A B : Triple} (cut : Split T A B) (x : Cuts A) (y : Cuts B) : Cuts T
  | dual {T : Triple} (x : Cuts T.dual) : Cuts T

/-- Evaluate the rational spaces from widths, signed incidence and
intersections. A single padding bound n is used at every node. -/
def Cuts.space {T : Triple} (t : Cuts T) (n a l : ℕ) : Submodule ℚ (Rows ℚ n) :=
  match t with
  | .leaf .. => leafSpace ℚ n T a l
  | .split _ x y => convolution ℚ (fun b => x.space n b l) (fun b => y.space n b l) a
  | .dual x => polar ℚ T a l (x.space n l a)

/-- The effective lower count is the rational codimension on the kept rows. -/
def Cuts.lowerCount (t : Cuts T) (a l : ℕ) : ℕ :=
  finrank ℚ (eligible ℚ T.lam.size T a l) - finrank ℚ (t.space T.lam.size a l)

/-- The physical diagram of a tree of cuts. Label a box effectively
lower when its row increases the span modulo the computed space.
The output convention is implemented by `diagOf`. -/
def Cuts.diagram (t : Cuts T) : StanleyDiagram T.μ T.ν T.lam :=
  diagOf (Finset.univ.filter fun b : Cells T =>
    let p := boxAL b
    ¬increases ℚ (t.space T.lam.size p.1 p.2) (boxVector ℚ T.lam.size (T := T))
      (boxKey (T := T)) (boxes T p.1 p.2) b)

/-- A certified tree gives a tree of cuts after forgetting the Schur
hypotheses and padding bounds. -/
def Tree.cuts {T : Triple} (t : Tree n T) : Cuts T :=
  match t with
  | .leaf h _ hs => .leaf hs (tiny_inputs h hs)
  | .split _ _ cut x y => .split cut x.cuts y.cuts
  | .dual _ _ x => .dual x.cuts

/-- Every multiplicity-one triple admits a finite tree of cuts. -/
theorem cuts_exist (h : T.One) : Nonempty (Cuts T) := ⟨(boundaryTree T h).cuts⟩

/-- The Schur coefficient at a leaf is one by orthonormality. -/
theorem leaf_one (h : T = ⟨⊥,T.lam,T.lam⟩ ∨ T = ⟨T.lam,⊥,T.lam⟩) : T.One := by
  rcases h with h | h
  · rw [h]
    change lrCoeff ⊥ T.lam T.lam = 1
    rw [lrCoeff,SchurFacts.schur_bot,one_mul,
      SchurFacts.macdonald1995_i_eq_4_8_schur_orthonormal,if_pos rfl]
  · rw [h]
    change lrCoeff T.lam ⊥ T.lam = 1
    rw [lrCoeff,SchurFacts.schur_bot,mul_one,
      SchurFacts.macdonald1995_i_eq_4_8_schur_orthonormal,if_pos rfl]

/-- For two positive summands, the parent coefficient bounds each
child coefficient. Apply the row union bound to the transposes.
Gutschwager, *Generalised Stretched Littlewood-Richardson Coefficients*,
[arXiv:0904.4778v3](https://arxiv.org/pdf/0904.4778v3), §2, p. 3, states
conjugation symmetry without proof. Lemma 3.1, p. 4, gives the bound
for multiset unions of rows. Here we apply it in both orders. -/
theorem Split.bounds (cut : Split T A B)
    (ha : 1 ≤ lrCoeff A.μ A.ν A.lam) (hb : 1 ≤ lrCoeff B.μ B.ν B.lam) :
    lrCoeff A.μ A.ν A.lam ≤ lrCoeff T.μ T.ν T.lam ∧
    lrCoeff B.μ B.ν B.lam ≤ lrCoeff T.μ T.ν T.lam := by
  rw [← gutschwager2011_sec_2_conjugation A.μ A.ν A.lam] at ha ⊢
  rw [← gutschwager2011_sec_2_conjugation B.μ B.ν B.lam] at hb ⊢
  rw [← gutschwager2011_sec_2_conjugation T.μ T.ν T.lam]
  have hm (j : ℕ) : T.μ.transpose.colLen j =
      A.μ.transpose.colLen j + B.μ.transpose.colLen j := by
    simp only [colLen_transpose]
    exact cut.widths 0 j
  have hn (j : ℕ) : T.ν.transpose.colLen j =
      A.ν.transpose.colLen j + B.ν.transpose.colLen j := by
    simp only [colLen_transpose]
    exact cut.widths 1 j
  have hl (j : ℕ) : T.lam.transpose.colLen j =
      A.lam.transpose.colLen j + B.lam.transpose.colLen j := by
    simp only [colLen_transpose]
    exact cut.widths 2 j
  have h₁ := (zero_lt_one.trans_le ha).ne'
  have h₂ := (zero_lt_one.trans_le hb).ne'
  exact ⟨gutschwager2011_lem_3_1_row_union h₁ h₂ hm hn hl,
    gutschwager2011_lem_3_1_row_union h₂ h₁
      (fun j => (hm j).trans (Nat.add_comm _ _))
      (fun j => (hn j).trans (Nat.add_comm _ _))
      (fun j => (hl j).trans (Nat.add_comm _ _))⟩

/-- The cuts alone imply a lower bound of one on the Schur coefficient
at every node, even without a multiplicity assumption at the root. -/
theorem Cuts.positive (t : Cuts T) : 1 ≤ lrCoeff T.μ T.ν T.lam := by
  induction t with
  | leaf _ h => exact (show lrCoeff _ _ _ = 1 from leaf_one h).ge
  | split cut _ _ hx hy => exact hx.trans (cut.bounds hx hy).1
  | @dual T _ hx => exact hx.trans_eq (gutschwager2011_sec_2_conjugation T.μ T.ν T.lam)

/-- The root coefficient being one implies that both children have
coefficient one, since the leaf lower bound and the parent upper bound agree. -/
theorem Split.children (cut : Split T A B) (x : Cuts A) (y : Cuts B) (h : T.One) :
    A.One ∧ B.One := by
  obtain ⟨ha,hb⟩ := cut.bounds x.positive y.positive
  rw [show lrCoeff T.μ T.ν T.lam = 1 from h] at ha hb
  exact ⟨le_antisymm ha x.positive,le_antisymm hb y.positive⟩

/-- Multiplicity and padding proofs for the entire tree are consequences
of their root values. The supplied cuts and scan order are unchanged. -/
def Cuts.certify {T : Triple} (t : Cuts T) (h : T.One) (fit : T.Fits n) : Tree n T :=
  match t with
  | .leaf hs _ => .leaf h fit hs
  | .split cut x y => .split h fit cut
      (x.certify (cut.children x y h).1 (cut.fits fit).1)
      (y.certify (cut.children x y h).2 (cut.fits fit).2)
  | .dual x => .dual h fit (x.certify h.dual fit.dual)

/-- Adding proofs of the child multiplicities does not change any
of the rational row spaces. -/
theorem Cuts.space_eq (t : Cuts T) (h : T.One) (fit : T.Fits n) (a l : ℕ) :
    t.space n a l = relations ℚ (t.certify h fit) a l := by
  induction t generalizing a l with
  | leaf _ _ => rfl
  | split cut x y hx hy =>
    simp only [Cuts.space,Cuts.certify,relations,hx (cut.children x y h).1 (cut.fits fit).1,
      hy (cut.children x y h).2 (cut.fits fit).2]
  | dual x hx => rw [Cuts.space,Cuts.certify,relations,hx h.dual fit.dual]

/-- Computing a physical diagram from the cuts alone agrees with the
greedy calculation on their certified tree. -/
theorem Cuts.diagram_certify (t : Cuts T) (h : T.One) :
    t.diagram = Honeycomb.diagram ℚ (t.certify h h.fits) := by
  unfold Cuts.diagram Honeycomb.diagram
  congr 1
  apply Finset.filter_congr
  intro b _
  simp only [isLower,t.space_eq h h.fits]

/-- Every tree of cuts computes the same labelled diagram as the one
chosen from the triple alone. Only the root hypothesis is needed. -/
theorem Cuts.diagram_eq (t : Cuts T) (h : T.One) :
    t.diagram = stanleyDiagram T h := by
  rw [t.diagram_certify h,diagram_eq_stanleyDiagram _ h]

/-- On every multiplicity-one boundary, the physical diagram read
from any tree of cuts realizes both norm-cleared pairings. -/
theorem Cuts.common (t : Cuts T) (h : T.One) : Common T t.diagram := by
  rw [t.diagram_eq h]
  exact honeycomb_formula h

/-- The rational codimension and its complement give the effective
lower and upper counts in the canonical diagram for every hook class. -/
theorem Cuts.counts (t : Cuts T) (h : T.One) (a l : ℕ) :
    armLegCount (stanleyDiagram T h) (a,l) .L = t.lowerCount a l ∧
    armLegCount (stanleyDiagram T h) (a,l) .U =
      armLegTotal T.μ T.ν T.lam (a,l) - t.lowerCount a l := by
  rw [← t.diagram_eq h,t.diagram_certify h,Cuts.lowerCount,t.space_eq h h.fits]
  exact ⟨armLegCount_lower ℚ _ _,armLegCount_upper ℚ _ _⟩

/-- The rational count test from a bare tree of cuts is necessary and
sufficient for any weight-zero labelling to give the common product.
It applies independently in every arm and leg class. -/
theorem Cuts.common_iff (t : Cuts T) (h : T.One) (D : StanleyDiagram T.μ T.ν T.lam) :
    Common T D ↔ ∀ a l, armLegCount D (a,l) .L = t.lowerCount a l := by
  rw [honeycomb_common_iff (t.certify h h.fits) D]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro l
  rw [Cuts.lowerCount,t.space_eq h h.fits]
  rfl

end UnionCorr.StanleySmooth.Honeycomb
end
