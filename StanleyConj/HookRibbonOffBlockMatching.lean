import StanleyConj.HookRibbonOffBlockSum

/-!
# Strict shear coefficients for a matching pair

For *Exact prefix and circular counts*, §5 at `prefix_count.md` at
`6ea539c`, the matching entries are one on the first line and minus one
on the reflected line. We apply `Matching.strict_commutator` to both
variations and compensate for the reflected sign in the coefficients.
Only off-matching entries are asserted to agree.
-/

noncomputable section

namespace SymFun.HookRibbon.OffBlock

open Geo Circular Circular.Tours MvPolynomial Finset

variable {p : ℕ} {L : List (ℕ × ℕ)} {f : ℕ → Bool}

/-- At any vertex of the opposite colour there is a unique index of that
colour on the finite line. -/
theorem opposite_index (c : Bool) {s : Fin p} {d : ℕ}
    (hd : d < 2*p) (hpar : vertexPos c s % 2 ≠ d % 2) :
    ∃ j : Fin p, vertexPos (!c) j = d := by
  obtain ⟨b, j, rfl⟩ := exists_vertexPos hd
  rw [vertexPos_mod, vertexPos_mod] at hpar
  have : (!c) = b := by cases c <;> cases b <;> simp_all
  exact ⟨j, by rw [this]⟩

/-- Position determines the local index at a fixed colour. -/
theorem vertexPos_injective (c : Bool) : Function.Injective (vertexPos (p := p) c) := by
  intro i j h
  apply Fin.ext
  unfold vertexPos at h
  omega

/-- The finite row sum for a label matrix is its unique outgoing term. -/
theorem row_label (hm : Matching f (2*p) L)
    (D : ℕ → ℕ → ℂ) (c : Bool) (s t : Fin p) :
    (∑ j : Fin p, if (vertexPos c s, vertexPos (!c) j) ∈ L then
      D (vertexPos (!c) j) (vertexPos (!c) t) else 0) =
      Matching.rowTerm L D (vertexPos c s) (vertexPos (!c) t) := by
  unfold Matching.rowTerm
  split
  · next h =>
      obtain ⟨j, hj⟩ := opposite_index c (hm.arc _ h.choose_spec).2.1
        (hm.arc _ h.choose_spec).2.2.1
      rw [sum_eq_single j]
      · rw [hj, ite_eq_left h.choose_spec]
      · intro k _ hne
        exact ite_eq_right fun hk => hne (vertexPos_injective _
          ((hm.same_start hk h.choose_spec).trans hj.symm))
      · simp
  · next h =>
      exact sum_eq_zero fun j _ => ite_eq_right fun he => h ⟨_, he⟩

/-- The finite column sum for a label matrix is its unique incoming term. -/
theorem column_label (hm : Matching f (2*p) L)
    (D : ℕ → ℕ → ℂ) (c : Bool) (s t : Fin p) :
    (∑ i : Fin p, if (vertexPos c i, vertexPos (!c) t) ∈ L then
      D (vertexPos c s) (vertexPos c i) else 0) =
      Matching.columnTerm L D (vertexPos c s) (vertexPos (!c) t) := by
  unfold Matching.columnTerm
  split
  · next h =>
      have ha := hm.arc _ h.choose_spec
      obtain ⟨i, hi⟩ := opposite_index (!c) (lt_trans ha.1 ha.2.1) (Ne.symm ha.2.2.1)
      rw [Bool.not_not] at hi
      rw [sum_eq_single i]
      · rw [hi, ite_eq_left h.choose_spec]
      · intro k _ hne
        exact ite_eq_right fun hk => hne (vertexPos_injective _
          ((hm.same_end hk h.choose_spec).trans hi.symm))
      · simp
  · next h =>
      exact sum_eq_zero fun i _ => ite_eq_right fun he => h ⟨_, he⟩

variable {w : Option (NCoord p) → ℂ} {v : NCoord p → ℂ}

/-- On either line a strictly triangular coefficient array giving the
commutator, corrected by the matching sign, reproduces the variation at
every entry off the matching. -/
theorem shear_sum_of_label (hw : w none = 0)
    (E : Bool → ℕ → ℕ → ℂ) (hE : ∀ pos i j, j ≤ i → E pos i j = 0)
    (pos : Bool) (ε : ℂ) (hε : ε * ε = 1) (hm : Matching f (2*p) L)
    (hlabel : ∀ s t, lineVariation pos (fun i => w (some i)) s t =
      if (s,t) ∈ L then ε else 0)
    (hv : Matching.TangentEquations L (lineVariation pos v))
    (he : ∀ i j, E pos i j = ε * Matching.shear L (lineVariation pos v) i j)
    (c : Bool) (s t : Fin p) (hst : s.val + c.toNat ≤ t.val)
    (hz : w (some (lineEntry pos c s t)) = 0) :
    (∑ k : ShearIndex p, shearCoeff E k * aeval w (shearField k (some (lineEntry pos c s t)))) =
      v (lineEntry pos c s t) := by
  have hne : (vertexPos c s, vertexPos (!c) t) ∉ L := by
    intro hmem
    have h := hlabel (vertexPos c s) (vertexPos (!c) t)
    rw [lineVariation_apply, ite_eq_left hst, hz, ite_eq_left hmem] at h
    rw [← h, zero_mul] at hε
    exact zero_ne_one hε
  have hcomm := hm.strict_commutator hv ((vertexPos_lt_iff c s t).mpr hst) hne
  rw [lineVariation_apply, ite_eq_left hst] at hcomm
  rw [shear_sum_entry E hE hw pos c s t hst, ← hcomm,
    ← row_label hm _ c s t, ← column_label hm _ c s t]
  have hscale (x : ℂ) : ε * x * ε = x := by rw [mul_right_comm, hε, one_mul]
  simp only [hlabel, he, mul_ite, hscale, mul_zero]

/-- Every physical coordinate has a rightward presentation on one of
the two lines, including the entries on the matrix diagonals. -/
theorem exists_line_entry (i : NCoord p) :
    ∃ (pos c : Bool) (s t : Fin p), s.val + c.toNat ≤ t.val ∧ lineEntry pos c s t = i := by
  obtain ⟨a | a, rfl⟩ := siteEquiv.surjective i
  · exact ⟨true, a.col, a.src, a.tgt, a.property, lineEntry_site true a⟩
  · exact ⟨false, a.col, a.src, a.tgt, a.property, lineEntry_site false a⟩

variable {S T : Finset (LSite p)}

/-- A single set of strict physical shear coefficients works at all
zero entries of the labelled pair. On the reflected line both the
matching entries and the assigned coefficients have an extra minus sign. -/
theorem exists_shear_sum (hw : w none = 0)
    (hs : ∀ s t, lineVariation true (fun i => w (some i)) s t =
      if (s,t) ∈ label S then 1 else 0)
    (ht : ∀ s t, lineVariation false (fun i => w (some i)) s t =
      if (s,t) ∈ label T then -1 else 0)
    (hvs : Matching.TangentEquations (label S) (lineVariation true v))
    (hvt : Matching.TangentEquations (label T) (lineVariation false v)) :
    ∃ c : ShearIndex p → ℂ, ∀ i : NCoord p, w (some i) = 0 →
      v i = ∑ k, c k * aeval w (shearField k (some i)) := by
  let E : Bool → ℕ → ℕ → ℂ := fun pos i j =>
    if pos then Matching.shear (label S) (lineVariation true v) i j
    else -Matching.shear (label T) (lineVariation false v) i j
  have hE (pos : Bool) (i j : ℕ) (hij : j ≤ i) : E pos i j = 0 := by
    simp [E, Matching.shear_zero hij]
  refine ⟨shearCoeff E, fun i hi => ?_⟩
  obtain ⟨pos, c, s, t, hst, rfl⟩ := exists_line_entry i
  symm
  cases pos
  · exact shear_sum_of_label hw E hE false (-1) (by simp) (label_matching T)
      ht hvt (by simp [E]) c s t hst hi
  · exact shear_sum_of_label hw E hE true 1 (by simp) (label_matching S)
      hs hvs (by simp [E]) c s t hst hi

/-- The coordinate conclusion of `VectorSpanOn` for a single variation.
The selected positions exclude the parameter and vanish at the base point.
In particular, all crossing entries may be selected. -/
theorem exists_shear_sum_on (hw : w none = 0)
    (hs : ∀ s t, lineVariation true (fun i => w (some i)) s t =
      if (s,t) ∈ label S then 1 else 0)
    (ht : ∀ s t, lineVariation false (fun i => w (some i)) s t =
      if (s,t) ∈ label T then -1 else 0)
    (b : Option (NCoord p) → Bool) (hb : b none = false) (hwz : ∀ i, b i → w i = 0)
    (v : Option (NCoord p) → ℂ)
    (hvs : Matching.TangentEquations (label S) (lineVariation true (fun i => v (some i))))
    (hvt : Matching.TangentEquations (label T) (lineVariation false (fun i => v (some i)))) :
    ∃ c : ShearIndex p → ℂ, ∀ i, b i → v i = ∑ k, c k * aeval w (shearField k i) := by
  obtain ⟨c, hc⟩ := exists_shear_sum hw hs ht hvs hvt
  refine ⟨c, ?_⟩
  rintro (_ | i) hi
  · simp [hb] at hi
  · exact hc i (hwz _ hi)

/-- Reduce the vertical span on any selected zero entries to the two
combinatorial tangent equations for each vertical vector of the affine ideal. -/
theorem vectorSpanOn_of_tangentEquations (hw : w none = 0)
    (hs : ∀ s t, lineVariation true (fun i => w (some i)) s t =
      if (s,t) ∈ label S then 1 else 0)
    (ht : ∀ s t, lineVariation false (fun i => w (some i)) s t =
      if (s,t) ∈ label T then -1 else 0)
    (b : Option (NCoord p) → Bool) (hb : b none = false) (hwz : ∀ i, b i → w i = 0)
    (I : Ideal (MvPolynomial (Option (NCoord p)) ℂ))
    (hv : ∀ v : Option (NCoord p) → ℂ, v none = 0 →
      (∀ f ∈ I, aeval w (mkDerivation ℂ (fun i => C (v i)) f) = 0) →
        Matching.TangentEquations (label S) (lineVariation true (fun i => v (some i))) ∧
        Matching.TangentEquations (label T) (lineVariation false (fun i => v (some i)))) :
    VectorSpanOn I w none b shearField := by
  intro v ht0 hlin
  obtain ⟨hvs, hvt⟩ := hv v ht0 hlin
  exact exists_shear_sum_on hw hs ht b hb hwz v hvs hvt

end SymFun.HookRibbon.OffBlock
