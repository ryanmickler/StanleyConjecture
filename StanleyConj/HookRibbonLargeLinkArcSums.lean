import StanleyConj.HookRibbonLargeLinkArcs

/-!
# Reading the extended boundary of a line

For the annulus argument in GPT Astra 6.3, *Integral mixed differences
for every hook by a shelling of the circular complex*, `mixed_hook_tours.md`
at `6a9e64d`, §6, and *A Boolean interval partition of the residual
circular complex*, `residual_tour.md` at `559f43b`, §5 (unpublished).
The extended line omits the fixed blanks. Both the input sum and the
output sum have one extra term in addition to the physical positions.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink.Triple

open Finset

variable {p a b : ℕ} {s : Bool} {T : Finset (Site p)}

/-- Each physical input and the extra input occur exactly once. -/
theorem sum_inputs (ha : a < p) (f : ℕ → ℤ) :
    ∑ i ∈ inputs p a, f i = f a + ∑ i ∈ range p, f (p+i) := by
  have eq : inputs p a = insert a ((range p).image (p + ·)) := by
    ext i
    rw [mem_inputs,mem_insert,mem_image]
    simp only [onLine,mem_range]
    constructor
    · intro h
      by_cases l : i < p
      · exact .inl (h.2 l)
      · exact .inr ⟨i-p,by omega,by omega⟩
    · rintro (rfl|⟨j,hj,rfl⟩) <;> omega
  rw [eq,sum_insert (by simp only [mem_image,mem_range]; rintro ⟨i,hi,e⟩; omega),
    sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]

variable (H : Triple T s a b)

include H

/-- Every omitted blank still exits at the corresponding blank in the
unrepaired word. -/
theorem fixed {i : ℕ} (hi : i < p) (ne : i ≠ a) : out T s i = p+i := by
  have n (k : Fin 3) : i ≠ H.idx k := by
    intro e
    exact ne (e.trans ((H.on_line k).2 (e ▸ hi)))
  rw [← H.unchanged n 0]
  exact fixed_blank_exits_general (H.support 0) hi ne

/-- The initial line permutation restricts to the bijection from
extended inputs to physical outputs together with the extra output. -/
theorem sum_outputs (ha : a < p) (f : ℕ → ℤ) :
    ∑ i ∈ inputs p a, f (out T s i) = f (p+a) + ∑ j ∈ range p, f j := by
  rw [← sum_insert (show p+a ∉ range p by simp)]
  apply sum_bij (fun i _ => out T s i)
  · intro i hi
    obtain ⟨li,ei⟩ := mem_inputs.mp hi
    have bound : out T s i < 2*p := pos_lt T s le_rfl li
    rw [mem_insert,mem_range]
    by_contra! bad
    have eq := H.fixed (i := out T s i-p) (by omega) (by omega)
    have h : out T s (out T s i-p) = out T s i := by omega
    have := (pos T s (length p)).injective h
    omega
  · exact fun _ _ _ _ h => (pos T s (length p)).injective h
  · intro j hj
    rw [mem_insert,mem_range] at hj
    let i := (pos T s (length p)).symm j
    have eq : out T s i = j := Equiv.apply_symm_apply _ _
    refine ⟨i,mem_inputs.mpr ⟨entry_lt T s le_rfl (by omega),?_⟩,eq⟩
    intro low
    by_contra ne
    have := H.fixed low ne
    omega
  · exact fun _ _ => rfl

/-- Separate the three named inputs from the inactive arcs. -/
theorem sum_arcs (f : ℕ → ℤ) :
    ∑ i ∈ inputs p a, f i = (∑ k, f (H.idx k)) + ∑ i ∈ H.arcs, f i := by
  have sub : univ.image H.idx ⊆ inputs p a := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    exact mem_inputs.mpr (H.on_line k)
  rw [← sum_inter_add_sum_sdiff (inputs p a) (univ.image H.idx), inter_eq_right.mpr sub]
  exact congrArg (· + ∑ i ∈ H.arcs, f i) (sum_image (fun _ _ _ _ h => H.inj h))

end SymFun.HookRibbon.Circular.Tours.LargeLink.Triple
