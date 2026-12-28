import StanleyConj.GenKTTCollision

/-!
# Supported remainders in a row union

A triple is called supported here when its Littlewood–Richardson coefficient is positive. In
Section 5 of `notes/geometric_ktt/horn_separation.md` a terminal piece may be divided between the
two prescribed triples, each of which then contains copies of a common triple `C`. The restriction
maps of Section 4 require that the rows left after removing one copy of `C` again form a supported
triple. We prove this for a row union of supported triples one of which is a repetition of `C`. The
remaining list of triples may be empty.
-/

namespace UnionCorr.KTT

/-- A list of supported triples has a supported row union. For the empty
list all three diagrams are empty and the Schur coefficient is one. -/
theorem supported_list (x : List Triple) (hs : ∀ B ∈ x, 0 < Triple.multiplicity B) :
    ∃ X : Triple, RowUnion X x ∧ 0 < X.multiplicity := by
  induction x with
  | nil =>
    have hz (j : ℕ) : (⊥ : YoungDiagram).colLen j = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hj
      have : (0, j) ∈ (⊥ : YoungDiagram) := YoungDiagram.mem_iff_lt_colLen.mpr hj
      simp at this
    refine ⟨(⊥, ⊥, ⊥), by simp [RowUnion, hz], ?_⟩
    simp [Triple.multiplicity, SchurFacts.lrCoeff_bot_left]
  | cons A x ih =>
    rw [List.forall_mem_cons] at hs
    obtain ⟨B, ⟨hμ, hν, hl⟩, hb⟩ := ih hs.2
    obtain ⟨X, hx, hp⟩ := exists_supported_row_union hs.1 hb
    refine ⟨X, ?_, hp⟩
    simpa only [RowUnion, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, hμ, hν, hl] using hx

/-- If one summand of a supported row union is a positive repetition of
a supported triple `C`, then removing a single copy of `C` leaves a supported
remainder. Only the chosen occurrence of the summand is replaced. The
remainder can be empty when this was the only copy in the entire list. -/
theorem RowUnion.exists_supported_remainder {X A C : Triple} {x : List Triple} {p : ℕ}
    (hx : RowUnion X x) (hs : ∀ B ∈ x, 0 < Triple.multiplicity B) (ha : A ∈ x)
    (hrep : RowRepetition A C p) (hp : 0 < p) (hc : 0 < C.multiplicity) :
    ∃ X₀ : Triple, 0 < X₀.multiplicity ∧ RowUnion X [C, X₀] := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem ha
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [List.forall_mem_append, List.forall_mem_cons] at hs
  let y := List.replicate q C ++ (l ++ r)
  have hy : ∀ B ∈ y, 0 < Triple.multiplicity B := by
    refine List.forall_mem_append.mpr ⟨?_, List.forall_mem_append.mpr ⟨hs.1, hs.2.2⟩⟩
    intro B hB
    rw [List.eq_of_mem_replicate hB]
    exact hc
  obtain ⟨X₀, h₀, hp₀⟩ := supported_list y hy
  have count (f : Triple → ℕ) (hX : f X = ((l ++ A :: r).map f).sum)
      (hA : f A = (q + 1) * f C) (hY : f X₀ = (y.map f).sum) :
      f X = ([C, X₀].map f).sum := by
    simp only [hX, hY, y, List.map_append, List.map_cons, List.map_nil, List.map_replicate,
      List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul,
      hA, Nat.succ_mul, add_zero]
    omega
  exact ⟨X₀, hp₀, fun j => count (fun B => B.1.colLen j) (hx.1 j) (hrep.mu j) (h₀.1 j),
    fun j => count (fun B => B.2.1.colLen j) (hx.2.1 j) (hrep.nu j) (h₀.2.1 j),
    fun j => count (fun B => B.2.2.colLen j) (hx.2.2 j) (hrep.lam j) (h₀.2.2 j)⟩

end UnionCorr.KTT
