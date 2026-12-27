import StanleyConj.HookRibbonInitialChartEvaluation

/-!
# The single-rectangle test without a tableau count

Codex, `bdd_circular_facets.md` §2, Lemma 3 at 52e4bc7 (unpublished).
Cover the prescribed entries by r antichains. Their separating costs
produce rank factors. The substitution detects a nonzero leading
monomial on the support, yet vanishes on the entire saturated chart
ideal.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset Matrix MvPolynomial
open scoped MonomialOrder

variable {p q : ℕ} {E : Type} {m : MonomialOrder E} {S : Finset E}

namespace RankWindow

variable (W : RankWindow p) (x : Fin p → Fin p → E)

/-- Prescribe values in a rectangle and leave every other variable
at a freely specified default. -/
theorem extend_values {T : Type} (A : Matrix (Fin p) (Fin p) T) (Y : E → T)
    (hx : ∀ i j i' j', x i j = x i' j' → i = i' ∧ j = j') :
    ∃ Z : E → T, (∀ i j : Fin p, i.val < W.rows → W.l ≤ j.val ∧ j.val < W.cols →
      Z (x i j) = A i j) ∧
      ∀ e, Z e = Y e ∨ ∃ i j : Fin p, i.val < W.rows ∧ W.l ≤ j.val ∧ j.val < W.cols ∧
        e = x i j ∧ Z e = A i j := by
  classical
  let P (e) (a : Fin p × Fin p) :=
    a.1.val < W.rows ∧ W.l ≤ a.2.val ∧ a.2.val < W.cols ∧ e = x a.1 a.2
  let Z (e) := if h : ∃ a, P e a then A h.choose.1 h.choose.2 else Y e
  refine ⟨Z,?_,?_⟩
  · rintro i j hi ⟨hj,hj'⟩
    have h : ∃ a, P (x i j) a := ⟨(i,j),hi,hj,hj',rfl⟩
    obtain ⟨h₁,h₂⟩ := hx _ _ _ _ h.choose_spec.2.2.2
    unfold Z
    rw [dite_eq_left h]
    exact congrArg₂ A h₁.symm h₂.symm
  · intro e
    unfold Z
    split
    next h =>
      obtain ⟨hi,hj,hj',he⟩ := h.choose_spec
      exact Or.inr ⟨_,_,hi,hj,hj',he,rfl⟩
    next => exact Or.inl rfl

variable [Fact q.Prime]

/-- A cover by r antichains makes all monomials on S standard
for the chart ideal. The characteristic need only exceed r. -/
theorem avoids [Nonempty E] (hq : W.r < q)
    (hx : ∀ i j i' j', x i j = x i' j' → i = i' ∧ j = j')
    (hdeg : ∀ d e, d ≼[m] e → d.degree ≤ e.degree)
    (hm : DiagMonge m (fun i j => Finsupp.single (x i j) 1))
    (A : Fin W.r → Fin p → Fin p → Prop) (ha : ∀ k, GridAntichain (A k))
    (hs : ∀ i j : Fin p, i.val < W.rows → W.l ≤ j.val → j.val < W.cols →
      x i j ∈ S → ∃ k, A k i j) :
    AvoidsPlane m S (W.relations (Matrix.of fun i j =>
      (X (x i j) : MvPolynomial E (ZMod q)))) := by
  classical
  obtain ⟨B,u,v,h⟩ := hm.layers ha
  let e := Classical.arbitrary E
  let C := factorShift B e
  let a (i : Fin p) (k : Fin W.r) : ZMod q := if i = W.prow k then 1 else 0
  let b (j : Fin p) (k : Fin W.r) : ZMod q := if j = W.pcol k then 1 else 0
  let U := Matrix.of fun i k => factorEntry e (u k i) (a i k)
  let V := Matrix.of fun k j => factorEntry e (v k j) (b j k)
  have hu : constantCoeff.mapMatrix (U.submatrix W.prow id) = 1 := by
    ext i j
    change constantCoeff (factorEntry _ _ _) = _
    rw [factorEntry_zero,Matrix.one_apply]
    simp [a,prow,Fin.val_inj]
  have hv : constantCoeff.mapMatrix (V.submatrix id W.pcol) = 1 := by
    ext i j
    change constantCoeff (factorEntry _ _ _) = _
    rw [factorEntry_zero,Matrix.one_apply]
    simp [b,pcol,eq_comm,Fin.val_inj]
  let Y (c : E) := monomial (C + Finsupp.single c 1) (1 : ZMod q)
  obtain ⟨Z,hz,hZ⟩ := W.extend_values x (U*V) Y hx
  have hd (c : E) : (m.degree (Z c) ≼[m] C + Finsupp.single c 1) ∧
      (c ∈ S → Z c ≠ 0 ∧ m.degree (Z c) = C + Finsupp.single c 1) := by
    rcases hZ c with he|⟨i,j,hi,hj,hj',rfl,he⟩
    · rw [he]
      simp [Y,m.degree_monomial]
    · rw [he,Matrix.mul_apply]
      have hh := rankFactor_degree e B (Finsupp.single (x i j) 1)
        (fun k => u k i) (fun k => v k j) (a i) (b j) hq (fun k => (h k i j).1)
      refine ⟨hh.1,fun hc => hh.2 ?_⟩
      obtain ⟨k,hk⟩ := hs i j hi hj hj' hc
      exact ⟨k,(h k i j).2 hk⟩
  intro f hf hn hS
  apply translated_substitution_ne hdeg (fun c => (hd c).1) hn
    (fun i hi => (hd i).2 (hS hi))
  exact W.relations_zero (φ := (aeval Z).toRingHom) U V
    (fun i j hi hj => by
      change aeval Z (X (x i j)) = _
      rw [aeval_X,hz i j hi hj]) hu hv hf

end RankWindow

end SymFun.HookRibbon.Circular
