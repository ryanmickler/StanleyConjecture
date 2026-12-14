import StanleyConj.HoneycombDiagram

/-!
# Rationality of the greedy diagram

We compare the calculation in `notes/stanley_8_5/canonical_diagram/canonical_diagram.md`
(6d4d077) over ℚ with its interpretation over ℂ. Rational linear
functionals applied entrywise give descent for each of the two
recursions and for membership in the span of all earlier box rows.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram


open scoped Classical
variable {n : ℕ} {T : Triple}

/-- Embed a rational row into the complex coordinate space. -/
def extendRow (u : Rows ℚ n) : Rows ℂ n := fun i => (u i : ℂ)

/-- Complexification in row coordinates. The reverse condition tests
against every rational linear functional on the coefficient field. -/
def Correspond (U : Submodule ℚ (Rows ℚ n)) (V : Submodule ℂ (Rows ℂ n)) : Prop :=
  (∀ u ∈ U, extendRow u ∈ V) ∧ ∀ v ∈ V, ∀ f : Dual ℚ ℂ, f ∘ v ∈ U

/-- A rational scalar can be taken outside a coefficient functional. -/
theorem apply_rat (f : Dual ℚ ℂ) (q : ℚ) (z : ℂ) : f ((q : ℂ) * z) = q * f z := by
  simpa only [Rat.smul_def, Rat.cast_id] using map_smul f q z

/-- Intersections commute with the coefficient comparison. -/
theorem Correspond.inf {U U' : Submodule ℚ (Rows ℚ n)} {V V' : Submodule ℂ (Rows ℂ n)}
    (h : Correspond U V) (k : Correspond U' V') :
    Correspond (U ⊓ U') (V ⊓ V') :=
  ⟨fun _ hx => ⟨h.1 _ hx.1,k.1 _ hx.2⟩,
    fun _ hx f => ⟨h.2 _ hx.1 f,k.2 _ hx.2 f⟩⟩

/-- Sums commute with the comparison by additivity of the functionals. -/
theorem Correspond.sup {ι : Type} {U : ι → Submodule ℚ (Rows ℚ n)}
    {V : ι → Submodule ℂ (Rows ℂ n)} (h : ∀ i, Correspond (U i) (V i)) :
    Correspond (⨆ i, U i) (⨆ i, V i) := by
  constructor
  · intro u hu
    refine Submodule.iSup_induction (motive := fun x => extendRow x ∈ ⨆ i, V i) U hu
      (fun i _ hx => Submodule.mem_iSup_of_mem i ((h i).1 _ hx)) ?_ ?_
    · rw [show extendRow (0 : Rows ℚ n) = 0 by ext; simp [extendRow]]
      exact Submodule.zero_mem _
    · intro x y hx hy
      rw [show extendRow (x+y) = extendRow x + extendRow y by ext; simp [extendRow]]
      exact Submodule.add_mem _ hx hy
  · intro v hv f
    refine Submodule.iSup_induction (motive := fun x => f ∘ x ∈ ⨆ i, U i) V hv
      (fun i _ hx => Submodule.mem_iSup_of_mem i ((h i).2 _ hx f)) ?_ ?_
    · rw [show f ∘ (0 : Rows ℂ n) = 0 by ext; simp]
      exact Submodule.zero_mem _
    · intro x y hx hy
      rw [show f ∘ (x+y) = f ∘ x + f ∘ y by ext; simp]
      exact Submodule.add_mem _ hx hy

/-- Coordinate support constraints have the same meaning over both fields. -/
theorem eligible_correspond (T : Triple) (n a l : ℕ) :
    Correspond (eligible ℚ n T a l) (eligible ℂ n T a l) :=
  ⟨fun u hu i hi => by simp [extendRow, hu i hi], fun v hv f i hi => by simp [hv i hi]⟩

/-- Rational linear functionals commute with multiplication by the
signed row matrix. -/
theorem rowForm_apply (T : Triple) (a l : ℕ) (v : Rows ℂ n) (i : Row n) (f : Dual ℚ ℂ) :
    f (rowForm ℂ T a l v i) = rowForm ℚ T a l (f ∘ v) i := by
  rw [rowForm, rowForm, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold entry
  split_ifs <;> simp

/-- The two coefficient conditions exchange roles under the signed
annihilator. Rational functionals separate complex numbers. -/
theorem Correspond.polar {U : Submodule ℚ (Rows ℚ n)} {V : Submodule ℂ (Rows ℂ n)}
    (h : Correspond U V) (T : Triple) (a l : ℕ) :
    Correspond (polar ℚ T a l U) (polar ℂ T a l V) := by
  constructor
  · intro u hu
    refine ⟨(eligible_correspond T n a l).1 _ hu.1, fun v hv => ?_⟩
    apply (forall_dual_apply_eq_zero_iff ℚ _).mp
    intro f
    simpa only [pairing, extendRow, map_sum, apply_rat, rowForm_apply] using
      (show pairing ℚ T a l u (f ∘ v) = 0 from hu.2 _ (h.2 v hv f))
  · intro u hu f
    refine ⟨(eligible_correspond T n a l).2 _ hu.1 f, fun v hv => ?_⟩
    have he (i : Row n) : rowForm ℂ T a l (extendRow v) i = (rowForm ℚ T a l v i : ℂ) := by
      simp only [rowForm, extendRow, Rat.cast_sum, Rat.cast_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold entry
      split_ifs <;> simp
    have hz := congrArg f (hu.2 _ (h.1 v hv))
    simp only [pairing, he, map_sum, map_zero] at hz
    rw [← hz, pairing]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.comp_apply, mul_comm, mul_comm (u i), apply_rat]

/-- The leaf equation has integer coefficients. -/
theorem leaf_correspond (T : Triple) (n a l : ℕ) :
    Correspond (leafSpace ℚ n T a l) (leafSpace ℂ n T a l) := by
  unfold leafSpace
  split
  · constructor
    · intro u hu
      simp only [LinearMap.mem_ker, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul, extendRow] at hu ⊢
      exact_mod_cast hu
    · intro u hu f
      simp only [LinearMap.mem_ker, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul, Function.comp_apply] at hu ⊢
      simpa only [map_sum, ← nsmul_eq_mul, map_nsmul, map_zero]
        using congrArg f hu
  · exact eligible_correspond T n a l

/-- Every relation space in the recursion is defined over the rationals. -/
theorem relations_correspond (t : Tree n T) (a l : ℕ) :
    Correspond (relations ℚ t a l) (relations ℂ t a l) := by
  induction t generalizing a l with
  | leaf => exact leaf_correspond _ _ _ _
  | split _ _ _ x y hx hy =>
    simp only [relations, convolution]
    exact Correspond.sup fun i => (hx i.val l).inf (hy (a-i.val) l)
  | @dual T _ _ x hx => exact (hx l a).polar T a l

/-- The row of a box over ℂ is its rational row with coefficients
embedded in ℂ. -/
theorem extend_box (b : Cells T) :
    extendRow (boxVector ℚ n (T := T) b) = boxVector ℂ n (T := T) b := by
  ext i
  rcases b with b | b | b <;>
    simp only [extendRow, boxVector, unitRow] <;>
    split <;> simp [Pi.single_apply, apply_ite]

/-- The span of any selection of labelled rows is defined over ℚ. -/
theorem box_span (S : Finset (Cells T)) :
    Correspond (Submodule.span ℚ (boxVector ℚ n (T := T) '' (S : Set _)))
      (Submodule.span ℂ (boxVector ℂ n (T := T) '' (S : Set _))) := by
  constructor
  · intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b,hb,rfl⟩ := hx
      rw [extend_box]
      exact Submodule.subset_span ⟨b,hb,rfl⟩
    | zero =>
      rw [show extendRow (0 : Rows ℚ n) = 0 by ext; simp [extendRow]]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [show extendRow (x+y) = extendRow x + extendRow y by ext; simp [extendRow]]
      exact Submodule.add_mem _ hx hy
    | smul q x _ hx =>
      rw [show extendRow (q • x) = (q:ℂ) • extendRow x by ext; simp [extendRow]]
      exact Submodule.smul_mem _ _ hx
  · intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b,hb,rfl⟩ := hx
      intro f
      rw [← extend_box]
      have he (u : Rows ℚ n) : f ∘ extendRow u = f 1 • u := by
        ext i
        simpa [extendRow, mul_comm] using apply_rat f (u i) 1
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b,hb,rfl⟩)
    | zero =>
      intro f
      rw [show f ∘ (0 : Rows ℂ n) = 0 by ext; simp]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      intro f
      rw [show f ∘ (x+y) = f ∘ x + f ∘ y by ext; simp]
      exact Submodule.add_mem _ (hx f) (hy f)
    | smul c x _ hx =>
      intro f
      exact hx (f.comp (LinearMap.mul ℚ ℂ c))

/-- The rational and complex greedy tests agree, even for subspaces
obtained by adjoining an arbitrary subset of the box rows. -/
theorem withRows_iff (t : Tree n T) (a l : ℕ) (S : Finset (Cells T)) (b : Cells T) :
    boxVector ℚ n (T := T) b ∈ withRows ℚ (relations ℚ t a l) (boxVector ℚ n (T := T)) S ↔
    boxVector ℂ n (T := T) b ∈ withRows ℂ (relations ℂ t a l) (boxVector ℂ n (T := T)) S := by
  have hr := relations_correspond t a l
  have hs := box_span (n := n) (T := T) S
  rw [← extend_box, withRows, withRows, Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨x,hx,y,hy,he⟩
    refine ⟨_,hr.1 x hx,_,hs.1 y hy,?_⟩
    rw [← he]
    ext i
    simp [extendRow]
  · rintro ⟨x,hx,y,hy,he⟩
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1:ℂ) ≠ 0)
    refine ⟨_,hr.2 x hx f,_,hs.2 y hy f,?_⟩
    have h (q : ℚ) : f (q:ℂ) = q := by simpa [hf] using apply_rat f q 1
    ext i
    simpa [extendRow,h] using congrArg f (congrFun he i)

/-- The rational greedy rule gives the same physical diagram as the
complex one, including the ordering of labels in each hook class. -/
theorem diagram_rat (t : Tree n T) : diagram ℚ t = diagram ℂ t := by
  unfold diagram
  congr 1
  apply Finset.filter_congr
  intro b _
  simp only [isLower, increases, withRows_iff]

/-- The two fields give the same codimension at every arm and leg. -/
theorem lower_rat (t : Tree n T) (a l : ℕ) : lower ℚ t a l = lower ℂ t a l := by
  rw [← armLegCount_lower ℚ t (a,l), diagram_rat, armLegCount_lower]

end UnionCorr.StanleySmooth.Honeycomb
end
