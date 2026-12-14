import StanleyConj.HoneycombTangent

/-!
# The binary honeycomb recursion

We use the boundary form of the rule of `notes/stanley_8_5/canonical_diagram/canonical_diagram.md`
(commit 6d4d077). The input is a finite tree of horizontal splits and
transpositions. Its evaluator uses only row lengths and linear algebra.
All nodes use a common padding bound, including the transposed nodes.
The field is a parameter. In particular the rule is defined over ℚ, and
it can also be interpreted over ℂ for comparison with the tangent space.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram

/-- The two inputs and the output, kept distinct even for equal partitions. -/
structure Triple where
  /-- First input. -/
  μ : YoungDiagram
  /-- Second input. -/
  ν : YoungDiagram
  /-- Output partition. -/
  lam : YoungDiagram

/-- Sides zero and one are the inputs and side two is the output. -/
def Triple.part (T : Triple) (s : Fin 3) : YoungDiagram :=
  if s = 0 then T.μ else if s = 1 then T.ν else T.lam

/-- The width on side s in row i, with zeros after the last row. -/
def Triple.d (T : Triple) (s : Fin 3) (i : ℕ) : ℕ := (T.part s).rowLen i

/-- Simultaneous transposition of the three partitions. -/
def Triple.dual (T : Triple) : Triple :=
  ⟨T.μ.transpose, T.ν.transpose, T.lam.transpose⟩

/-- The side names do not change under transposition. -/
@[simp] theorem Triple.part_dual (T : Triple) (s : Fin 3) :
    T.dual.part s = (T.part s).transpose := by
  fin_cases s <;> rfl

/-- The multiplicity-one condition on a boundary. -/
def Triple.One (T : Triple) : Prop := lrCoeff T.μ T.ν T.lam = 1

/-- All three diagrams lie in the n by n square. This permits a common
ambient space for every subproblem, in either orientation. -/
def Triple.Fits (T : Triple) (n : ℕ) : Prop :=
  ∀ s i, n ≤ i → T.d s i = 0 ∧ T.dual.d s i = 0

/-- An integral horizontal split on the boundary. The inequalities on
output sizes exclude a zero summand. -/
structure Split (T A B : Triple) : Prop where
  /-- Widths add on each of the three sides. -/
  widths : ∀ s i, T.d s i = A.d s i + B.d s i
  /-- The first summand has smaller output. -/
  left : A.lam.size < T.lam.size
  /-- The second summand has smaller output. -/
  right : B.lam.size < T.lam.size

/-- A finite calculation using the binary version of the rule. An internal
node records the cut or the exchange of axes. The root and all its children
have Schur multiplicity one. The tree contains no hook counts. -/
inductive Tree (n : ℕ) : Triple → Type
  | leaf {T : Triple} (one : T.One) (fits : T.Fits n) (small : T.lam.size ≤ 1) : Tree n T
  | split {T A B : Triple} (one : T.One) (fits : T.Fits n) (cut : Split T A B)
      (l : Tree n A) (r : Tree n B) : Tree n T
  | dual {T : Triple} (one : T.One) (fits : T.Fits n) (t : Tree n T.dual) : Tree n T

variable {n : ℕ} {T A B : Triple}

/-- The tree records multiplicity one at its root. -/
theorem Tree.one (t : Tree n T) : T.One := by cases t <;> assumption

/-- The row and column padding is sufficient at the root. -/
theorem Tree.fits (t : Tree n T) : T.Fits n := by cases t <;> assumption

/-- One row in one of the three diagrams. -/
abbrev Row (n : ℕ) := Fin 3 × Fin n

/-- The ambient row space with common zero padding. -/
abbrev Rows (K : Type) (n : ℕ) := Row n → K

/-- The eligibility test on side s, row i, at arm a and leg l. -/
def Kept (T : Triple) (a l : ℕ) (r : Row n) : Prop :=
  T.d r.1 r.2 - T.d r.1 (r.2.val + l) ≤ a

variable (K : Type) [Field K]

/-- The space E of vectors supported on kept rows. -/
def eligible (n : ℕ) (T : Triple) (a l : ℕ) : Submodule K (Rows K n) where
  carrier := {v | ∀ r, ¬ Kept T a l r → v r = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy r h => by rw [Pi.add_apply, hx r h, hy r h, add_zero]
  smul_mem' := fun c _ hx r h => by rw [Pi.smul_apply, hx r h, smul_zero]

/-- Unit row with the zero vector at indices outside the padding. -/
def unitRow (n : ℕ) (s : Fin 3) (i : ℕ) : Rows K n :=
  if h : i < n then Pi.single (s, ⟨i,h⟩) 1 else 0

/-- A signed incidence entry for a box of arm at least a and leg at least l.
The two input blocks have positive sign, the output block has negative sign. -/
def entry (T : Triple) (a l : ℕ) (i j : Row n) : K :=
  if i.1 = j.1 ∧ j.2.val + a < T.d i.1 i.2 ∧ j.2.val < T.d i.1 (i.2.val + l)
  then if i.1 = 2 then -1 else 1 else 0

/-- A row of the incidence matrix evaluated on column coefficients v. -/
def rowForm (T : Triple) (a l : ℕ) (v : Rows K n) (i : Row n) : K :=
  ∑ j, entry K T a l i j * v j

/-- The signed incidence pairing on the two padded coordinate spaces. -/
def pairing (T : Triple) (a l : ℕ) (u v : Rows K n) : K :=
  ∑ i, u i * rowForm K T a l v i

/-- Left annihilator inside the kept rows, at the exchanged arm and leg. -/
def polar (T : Triple) (a l : ℕ) (H : Submodule K (Rows K n)) :
    Submodule K (Rows K n) :=
  eligible K n T a l ⊓
    { carrier := {u | ∀ v ∈ H, pairing K T a l u v = 0}
      zero_mem' := by simp [pairing]
      add_mem' := fun hu hw v hv => by
        simp only [pairing, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        exact (congrArg₂ (· + ·) (hu v hv) (hw v hv)).trans (add_zero _)
      smul_mem' := fun c u hu v hv => by
        simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        exact mul_eq_zero_of_right c (hu v hv) }

/-- At a horizontal cut distribute a units of arm between the two children
and take the span of all intersections. -/
def convolution (F G : ℕ → Submodule K (Rows K n)) (a : ℕ) :
    Submodule K (Rows K n) :=
  ⨆ b : Fin (a+1), F b.val ⊓ G (a-b.val)

/-- The leaf equation uses the concatenated row widths. At the origin this
is the sum of the nonempty input and output coordinates. Empty rows are free. -/
def leafSpace (n : ℕ) (T : Triple) (a l : ℕ) : Submodule K (Rows K n) :=
  if a = 0 ∧ l = 0 then
    LinearMap.ker (∑ i : Row n, (T.d i.1 i.2 : K) • LinearMap.proj i :
      (Rows K n) →ₗ[K] K)
  else eligible K n T a l

/-- H on a given tree. The only data used by the calculation are widths,
which sides are inputs, and the choices of cuts and transpositions. -/
def relations {T : Triple} (t : Tree n T) (a l : ℕ) : Submodule K (Rows K n) :=
  match t with
  | .leaf .. => leafSpace K n T a l
  | .split _ _ _ x y => convolution K (fun b => relations x b l) (fun b => relations y b l) a
  | .dual _ _ x => polar K T a l (relations x l a)

/-- A sum of vectors supported on kept child rows is supported on kept
parent rows when the two arm budgets add to a. -/
theorem convolution_le (cut : Split T A B) (a l : ℕ)
    (F G : ℕ → Submodule K (Rows K n))
    (hf : ∀ b, F b ≤ eligible K n A b l)
    (hg : ∀ b, G b ≤ eligible K n B b l) :
    convolution K F G a ≤ eligible K n T a l := by
  refine iSup_le fun b v hv i hi => ?_
  by_cases h : Kept A b.val l i
  · apply hg _ hv.2 i
    intro h'
    apply hi
    unfold Kept at *
    rw [cut.widths, cut.widths]
    omega
  · exact hf _ hv.1 i h

/-- Every computed relation belongs to the prescribed coordinate space E. -/
theorem relations_le (t : Tree n T) (a l : ℕ) :
    relations K t a l ≤ eligible K n T a l := by
  induction t generalizing a l with
  | leaf =>
    rw [relations, leafSpace]
    split
    · rintro u hu i hi
      rename_i h
      exact (hi (by simp [Kept, h.2])).elim
    · exact le_rfl
  | split _ _ cut x y ih jh =>
    rw [relations]
    exact convolution_le K cut a l _ _ (fun b => ih b l) (fun b => jh b l)
  | dual => rw [relations]; exact inf_le_left

/-- The proposed number of lower hooks in one arm and leg class. -/
def lower (t : Tree n T) (a l : ℕ) : ℕ :=
  finrank K (eligible K n T a l) - finrank K (relations K t a l)

end UnionCorr.StanleySmooth.Honeycomb
end
