import StanleyConj.SmoothHornSections

/-!
# Counting the equations in the mixed block

The mixed block of §2 in `notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026)
has one equation for every input box and every missing output box.
It cannot be transverse if the output has more boxes than both inputs
together.
-/

noncomputable section
namespace UnionCorr.StanleySmooth.Horn.Flags

open YoungDiagram
variable {ι κ : Type} [Fintype ι] [Fintype κ] {r w : ℕ} {μ ν lam ρ : YoungDiagram}

/-- The individual box equations indexed in the chosen finite rectangle. -/
def inside (u : ι ≃ Fin r) (v : κ ≃ Fin w) (ρ : YoungDiagram) (p : ι × κ) : Prop :=
  ((u p.1).val, (v p.2).val) ∈ ρ

/-- When the diagram fits, numbering the rectangle indexes every box
of the diagram exactly once. -/
def cellsEquiv (u : ι ≃ Fin r) (v : κ ≃ Fin w) (h : Fits r w ρ) :
    {p : ι × κ // inside u v ρ p} ≃ ↥ρ.cells where
  toFun p := ⟨((u p.val.1).val, (v p.val.2).val), (mem_cells _).mpr p.property⟩
  invFun p :=
    have hp := (mem_cells _).mp p.property
    have hi := (mem_iff_lt_colLen.mp hp).trans_le
      ((ρ.colLen_anti 0 _ (Nat.zero_le _)).trans h.1)
    have hj := (mem_iff_lt_rowLen.mp hp).trans_le
      ((ρ.rowLen_anti 0 _ (Nat.zero_le _)).trans h.2)
    ⟨(u.symm ⟨p.val.1, hi⟩, v.symm ⟨p.val.2, hj⟩), by simp [inside]⟩
  left_inv p := by simp
  right_inv p := by simp

/-- The sides are enumerated with the output last. -/
theorem sum_sides (f : Side → ℕ) : ∑ s, f s = f .left + f .right + f .out := by
  have he : (Finset.univ : Finset Side) = {.left, .right, .out} := by
    ext s
    cases s <;> simp
  simp [he, Nat.add_assoc]

/-- The three lists of equations are disjoint. The output contributes
the size of the rectangle minus the number of output boxes. -/
theorem card_equations (u : ι ≃ Fin r) (v : κ ≃ Fin w)
    (hm : Fits r w μ) (hn : Fits r w ν) (hl : Fits r w lam) :
    Fintype.card (equations (boxes u v μ ν lam)) =
      μ.size + ν.size + (Fintype.card ι * Fintype.card κ - lam.size) := by
  classical
  have he (ρ : YoungDiagram) (h : Fits r w ρ) :
      Fintype.card {p // inside u v ρ p} = ρ.size := by
    rw [Fintype.card_congr (cellsEquiv u v h), Fintype.card_coe]
    rfl
  have hh (s : Side) :
      (∑ p : ι × κ, if boxes u v μ ν lam s p.1 p.2 then 1 else 0) =
        Fintype.card {p : ι × κ // boxes u v μ ν lam s p.1 p.2} := by
    rw [Finset.sum_boole, Nat.cast_id, Fintype.card_subtype]
  let e : equations (boxes u v μ ν lam) ≃
      {p : Side × ι × κ // boxes u v μ ν lam p.1 p.2.1 p.2.2} := Equiv.refl _
  rw [Fintype.card_congr e, Fintype.card_subtype, ← Nat.cast_id (Finset.card _), ← Finset.sum_boole,
    Fintype.sum_prod_type, sum_sides, hh, hh, hh]
  let e' : {p : ι × κ // boxes u v μ ν lam .out p.1 p.2} ≃
      {p // ¬inside u v lam p} := Equiv.refl _
  rw [Fintype.card_congr e']
  change Fintype.card {p // inside u v μ p} + Fintype.card {p // inside u v ν p} +
    Fintype.card {p // ¬inside u v lam p} = _
  rw [Fintype.card_subtype_compl, he μ hm, he ν hn, he lam hl, Fintype.card_prod]

/-- The output of any realizable pattern fitting the rectangle has at
most the total input size. No equality of sizes is assumed. -/
theorem size_le_of_realized [DecidableEq ι] [DecidableEq κ]
    (u : ι ≃ Fin r) (v : κ ≃ Fin w) (hm : Fits r w μ) (hn : Fits r w ν)
    (hl : Fits r w lam) (ht : Realized (boxes u v μ ν lam)) :
    lam.size ≤ μ.size + ν.size := by
  classical
  obtain ⟨A,B,-,-,h⟩ := ht
  have hc := h.card_le
  rw [card_equations u v hm hn hl] at hc
  have hb := Fintype.card_subtype_le (inside u v lam)
  rw [Fintype.card_congr (cellsEquiv u v hl), Fintype.card_coe, Fintype.card_prod] at hb
  change lam.size ≤ _ at hb
  omega

end UnionCorr.StanleySmooth.Horn.Flags
