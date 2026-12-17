import StanleyConj.HoneycombNormal

/-!
# The binary honeycomb formula for the Stanley diagram

We prove the two-center lift and hence the collision inclusion of
§3 of `notes/stanley_8_5/canonical_diagram/interval_rule.md` (6d4d077). The final theorem
`honeycomb_formula` uses only the multiplicity-one hypothesis.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram
open WGA KTT Horn MvPolynomial

variable {n : ℕ} {T : Triple}

/-- The horizontal split admits the simultaneous two-center lift.
Bézout's identity joins the child corrections, the two divisions give
the weights, and the degree bound makes every tested correction standard. -/
theorem twoCenterLift_holds : TwoCenterLift := by
  intro n T A B _ ha hb fit cut a l i j u hij hx hy
  obtain ⟨p,hp,v,hv,h⟩ := simultaneous_rows fit cut ha hb hx hy
  have hm (s : Fin 3) (r : ℕ) :
      (rowPoly (A.d s r) (B.d s r)).Monic ∧
        (rowPoly (A.d s r) (B.d s r)).natDegree = (T.part s).rowLen r :=
    ⟨(rowPoly_degree _ _).1,(rowPoly_degree _ _).2.trans (cut.widths s r).symm⟩
  have hs (s : Fin 3) : RowSystem (T.part s)
      (pointIdeal (T.part s) (infinitesimal (side T p s) (side T v s))) l :=
    fun r => ⟨_,_,_,(hm s r).1,(hm s r).2,h s r⟩
  have hw := weights_of_rows hp hv hs
  refine ⟨p,hp,fun k => (hw k).1,v,hv,fun k => (hw k).2,?_⟩
  rintro ⟨s,r⟩ hr _
  have he := h s r
  rw [padded,dif_pos r.isLt] at he
  apply he.corrected (hm s r).1 (hm s r).2
  intro hne
  have h₁ := realized_width (hx _ le_rfl) (s,r) hne
  have h₂ := realized_width (hy _ le_rfl) (s,r) hne
  have h₃ := cut.widths s r
  change i ≤ A.d s r at h₁
  change j ≤ B.d s r at h₂
  change T.d s r - T.d s (r.val+l) ≤ a at hr
  obtain ⟨hmon,hdeg⟩ := rowPoly_degree (A.d s r-i) (B.d s r-j)
  rw [Polynomial.degree_eq_natDegree hmon.ne_zero,hdeg]
  have hd : A.d s r-i + (B.d s r-j) < T.d s (r.val+l) := by omega
  exact_mod_cast hd

/-- The simultaneous row vector at weights through i and j on the
children is realized at weight i+j on their horizontal sum. -/
theorem rowCollision_holds : RowCollision :=
  rowCollision_of_twoCenterLift twoCenterLift_holds

/-- The rational codimension in the binary rule is the canonical number
of effective lower hooks. The boundary tree and the padding are arbitrary. -/
theorem honeycomb_lower (t : Tree n T) (a l : ℕ) :
    lower ℚ t a l = countFromTriple T.μ T.ν T.lam (a,l) .L :=
  lower_eq_canonical rowCollision_holds t a l

/-- Pair a padded row vector with the observed tangent coefficients.
The codomain only depends on the triple and hook class. -/
def evaluateRows (T : Triple) (n a l : ℕ) : Rows ℂ n →ₗ[ℂ] (Piece T a l → ℂ) where
  toFun u z := ∑ i, u i * observe T n a l z i
  map_add' u v := by ext z; simp [add_mul,Finset.sum_add_distrib]
  map_smul' c u := by ext z; simp [Finset.mul_sum,mul_assoc]

/-- The row of a labelled box gives the same tangent functional for every valid bound. -/
theorem evaluateRows_box {m : ℕ} (hn : T.Fits n) (hm : T.Fits m)
    (a l : ℕ) (b : Cells T) :
    evaluateRows T n a l (boxVector ℂ n (T := T) b) =
      evaluateRows T m a l (boxVector ℂ m (T := T) b) := by
  have he (s : Fin 3) (c : (T.part s).cells) :
      evaluateRows T n a l (unitRow ℂ n s c.val.1) =
        evaluateRows T m a l (unitRow ℂ m s c.val.1) := by
    have hi {k : ℕ} (hk : T.Fits k) : c.val.1 < k := by
      have h : c.val.2 < T.d s c.val.1 := mem_iff_lt_rowLen.mp c.property
      by_contra! hle
      rw [(hk s _ hle).1] at h
      omega
    funext z
    simp [evaluateRows,unitRow,hi hn,hi hm,Pi.single_apply]
    rfl
  rcases b with b | b | b
  · exact he 0 b
  · exact he 1 b
  · exact he 2 b

/-- Modulo the geometric relations, testing membership in the span
of earlier box rows is equivalent to the same test for their tangent
functionals. Only boxes in the current hook class are used. -/
theorem geometric_span_iff (T : Triple) (n a l : ℕ) (S : Finset (Cells T))
    (hs : S ⊆ boxes T a l) (b : Cells T) (hb : b ∈ boxes T a l) :
    boxVector ℂ n (T := T) b ∈ withRows ℂ (geometric n T a l) (boxVector ℂ n (T := T)) S ↔
      evaluateRows T n a l (boxVector ℂ n (T := T) b) ∈
        Submodule.span ℂ ((evaluateRows T n a l ∘ boxVector ℂ n (T := T)) '' (S : Set _)) := by
  let F := evaluateRows T n a l
  let V := boxVector ℂ n (T := T)
  have he : Submodule.span ℂ (V '' (S : Set _)) ≤ eligible ℂ n T a l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact boxVector_mem ℂ T n a l x (hs hx)
  rw [withRows,Submodule.mem_sup,Set.image_comp,← Submodule.map_span,Submodule.mem_map]
  constructor
  · rintro ⟨x,hx,y,hy,hxy⟩
    have hz : F x = 0 := funext ((mem_geometric.mp hx).2)
    refine ⟨y,hy,?_⟩
    change F y = F (boxVector ℂ n (T := T) b)
    rw [← hxy,map_add,hz,zero_add]
  · rintro ⟨y,hy,hfy⟩
    refine ⟨V b - y,?_,y,hy,sub_add_cancel _ _⟩
    apply mem_geometric.mpr
    refine ⟨Submodule.sub_mem _ (boxVector_mem ℂ T n a l b hb) (he hy),?_⟩
    have hz : F (V b - y) = 0 := by rw [map_sub,show F y = F (V b) from hfy,sub_self]
    exact fun z => congrFun hz z

/-- For a fixed scan order, the same boxes are labelled lower for
all valid choices of cuts, transpositions and common padding. -/
theorem honeycomb_diagram_eq {m : ℕ} (x : Tree n T) (y : Tree m T) :
    diagram ℚ x = diagram ℚ y := by
  classical
  rw [diagram_rat,diagram_rat]
  unfold diagram
  congr 1
  apply Finset.filter_congr
  intro b _
  let a := (boxAL b).1
  let l := (boxAL b).2
  let S := (boxes T a l).filter fun c => boxKey (T := T) c < boxKey (T := T) b
  have hs : S ⊆ boxes T a l := Finset.filter_subset _ _
  have hb : b ∈ boxes T a l := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hh : evaluateRows T n a l ∘ boxVector ℂ n (T := T) =
      evaluateRows T m a l ∘ boxVector ℂ m (T := T) :=
    funext (evaluateRows_box x.fits y.fits a l)
  simp only [isLower,increases,relations_eq_geometric rowCollision_holds]
  rw [geometric_span_iff T n a l S hs b hb,geometric_span_iff T m a l S hs b hb,
    evaluateRows_box x.fits y.fits a l b,hh]

/-- Every supplied tree computes the particular physical diagram
chosen from the boundary alone. -/
theorem diagram_eq_stanleyDiagram (t : Tree n T) (h : T.One) :
    diagram ℚ t = stanleyDiagram T h :=
  honeycomb_diagram_eq t (boundaryTree T h)

/-- The rational rule characterizes all weight-zero diagrams giving both
norm-cleared products. Permutations within a hook class act on the
effective labels, taking account of the output flip. -/
theorem honeycomb_common_iff (t : Tree n T) (D : StanleyDiagram T.μ T.ν T.lam) :
    Common T D ↔ ∀ a l, armLegCount D (a,l) .L = lower ℚ t a l :=
  common_iff_lower rowCollision_holds t D

/-- Every admissible binary tree computes a weight-zero physical
diagram giving both the Jack pairing and the Macdonald coefficient. -/
theorem honeycomb_product (t : Tree n T) : Common T (diagram ℚ t) :=
  common_of_rowCollision rowCollision_holds t

/-- **The Stanley diagram of a multiplicity-one triple.** The rational
binary rule of `notes/stanley_8_5/canonical_diagram/canonical_diagram.md` (6d4d077) gives a
weight-zero diagram realizing both norm-cleared products. The tree is
supplied by `boundaryTree`, so the sole hypothesis is Schur multiplicity one. -/
theorem honeycomb_formula (h : T.One) : Common T (stanleyDiagram T h) :=
  honeycomb_product (boundaryTree T h)

/-- The same canonical Stanley diagram realizes both norm-cleared products
when there is exactly one Littlewood–Richardson tableau of shape `λ/μ` and
content `ν`. The tableau certifies multiplicity one. The diagram itself
is evaluated from the boundary partitions. -/
theorem honeycomb_formula_of_unique_tableau
    (h : ∃ P : SchurFacts.LRTableaux T.μ T.ν T.lam, ∀ Q, Q = P) :
    Common T (stanleyDiagram T ((SchurFacts.lrCoeff_eq_one_iff_unique_tableau _ _ _).mpr h)) :=
  honeycomb_formula ((SchurFacts.lrCoeff_eq_one_iff_unique_tableau _ _ _).mpr h)

end UnionCorr.StanleySmooth.Honeycomb
end
