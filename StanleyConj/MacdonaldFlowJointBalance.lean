import StanleyConj.MacdonaldFlowWindowTransport
import StanleyConj.MacdonaldFlowGeneratorBalance

/-!
# Reducing slice transport to one character identity

For §4 of `notes/geometric_symmetries/component_twists/equivariant_polytope_sum.md`
(19 December 2026), the window smooth character cancels from the inserted
side by `Cone.Generators.balance`. Thus the only required calculation
is a multiset equality on the original diagram with joint weights.
-/

noncomputable section

open Finset Geo UnionCorr UnionCorr.Window UnionCorr.StairTC
open MacdonaldFlow.Cone MacdonaldFlow.Cone.Generators

namespace MacdonaldFlow.Component

variable {μ ν lam ν' lam' : YoungDiagram} {ι : Type} [Fintype ι]

/-- Combine a component label and its physical character, including degree one. -/
def joint (p : Label ι) : (TBasis ⊕ ι) →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (addDeg p.1) p.2)

/-- The specialized joint character is the shifted plane weight. -/
theorem specialize_joint (g : ι → ℕ) (p : Label ι) :
    specialize plane ratios g (joint p) =
      addDeg (p.1 + Finsupp.single .e1 (shift g p.2)) := by
  have he : plane (joint p) = addDeg p.1 := by ext; rfl
  change plane (joint p) + Finsupp.single .e1 (shift g p.2) = _
  rw [he, addDeg, addDeg, add_right_comm]

/-- Joint character of all direct slots with the same source and target
conventions as the flow kernel. -/
def directJoint (ν lam : YoungDiagram) (s : ℕ) :
    Multiset ((TBasis ⊕ Gap ν lam) →₀ ℤ) :=
  univ.val.map fun p : Fin (growingColumns ν lam) × Fin (growingColumns ν lam) × Fin s =>
    joint (directWeight ν lam p, labels ν lam p.2.1 - labels ν lam p.1)

/-- Joint character of the vertical matrix entries in the framed cone. -/
def verticalJoint (μ ν lam : YoungDiagram) :
    Multiset ((TBasis ⊕ Gap ν lam) →₀ ℤ) :=
  univ.val.map fun p : Skew ν lam × Skew ν lam => frameWeight μ ν lam (.inl (.y,p))

/-- Reindex a finite character along an equivalence. -/
theorem map_slots {α β M : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (f : α → M) (k : β → M) (h : ∀ i, f i = k (e i)) :
    univ.val.map f = univ.val.map k := by
  conv_rhs => rw [← Finset.map_univ_equiv e]
  rw [Finset.map_val, Multiset.map_map]
  exact congrArg (fun r : α → M => univ.val.map r) (funext h)

variable {g : Gap ν lam → ℕ} (h : Inserted ν lam ν' lam' (labels ν lam) g)

include h in
/-- The joint direct slots specialize to all the direct slots after insertion. -/
theorem Inserted.direct_joint (s : ℕ) :
    (directJoint ν lam s).map (specialize plane ratios g) =
      (directWeights ν' lam' s).map addDeg := by
  unfold directJoint directWeights
  rw [Multiset.map_map, Multiset.map_map]
  let e := finCongr h.count
  apply map_slots (e.prodCongr (e.prodCongr (Equiv.refl (Fin s))))
  rintro ⟨j,i,p⟩
  simp only [Function.comp_apply, specialize_joint, directWeight,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, e, finCongr_apply, h.lower, h.upper, h.position,
    map_sub, wt2, Finsupp.single_sub, Finsupp.single_add]
  congr 1
  abel

include h in
/-- The vertical entries specialize by the translated skew basis. -/
theorem Inserted.vertical_joint (μ : YoungDiagram) :
    (verticalJoint μ ν lam).map (specialize plane ratios g) =
      (weights (yWeight ν' lam')).map addDeg := by
  unfold verticalJoint weights
  rw [Multiset.map_map, Multiset.map_map]
  apply map_slots (h.cells.prodCongr h.cells)
  intro p
  rw [Function.comp_apply, h.frame_weight]
  rfl

/-- Adding the frame to the inserted ambient leaves the Hilbert tangent
weights, the vertical matrix weights, the direct slots and the smooth weights. -/
theorem ambient_frame {κ : Type} [Fintype κ] (hl : ν ≤ lam)
    (B : Presentation μ ν lam) (M : κ → Weight) (hM : ∑ i, ex (M i) = smoothChar ν lam) :
    (ambientWeights μ ν lam).map addDeg + univ.val.map (frameFree ν lam) =
      (tangentWts μ).map addDeg + (weights (yWeight ν lam)).map addDeg +
        (directWeights ν lam (μ.colLen 1)).map addDeg + univ.val.map (refineW .deg M) := by
  have hb := balance μ ν lam hl (μ.colLen 1) M hM
  have ha := B.ambient
  unfold HasAmbientWeights at ha
  rw [← ha] at hb
  have he : univ.val.map B.weight + weights (glWt ν lam) =
      tangentWts μ + weights (yWeight ν lam) + directWeights ν lam (μ.colLen 1) + weights M := by
    apply add_right_cancel (b := mixedWeights ν lam + endWeights ν lam (wt2 1 0))
    convert hb using 1 <;> ac_rfl
  rw [← B.ambient.weights_eq]
  have hm := congrArg (Multiset.map addDeg) he
  simp only [weights, Multiset.map_add, Multiset.map_map] at hm ⊢
  exact hm

/-- The trivial lift of a plane character is unchanged by every gap. -/
theorem specialize_trivial (g : ι → ℕ) (v : Weight) :
    specialize plane ratios g (trivialWeight ι v) = v := by
  have he : ratios (trivialWeight ι v) = 0 := rfl
  change plane (trivialWeight ι v) +
    Finsupp.single .e1 (shift g (ratios (trivialWeight ι v))) = _
  rw [he, map_zero, Finsupp.single_zero, add_zero]
  ext; rfl

namespace WindowSplit

variable {A : TangentCoordinates μ ν lam} {D : ConeGrading A (TBasis ⊕ Gap ν lam)}
    (W : WindowSplit D)

/-- One finite equality in the original joint character lattice. The
inserted diagrams, smooth variables and gap vector have been eliminated. -/
def JointBalance : Prop :=
  let N := normals μ ν lam (labels ν lam)
  (N.missing + N.orbitDual).map joint + univ.val.map D.weight +
      univ.val.map (fun t : W.T => windowWeight μ ν lam W.L t.val) =
    (N.nested + N.high).map joint +
      (tangentWts μ).map (trivialWeight (Gap ν lam) ∘ addDeg) +
      verticalJoint μ ν lam + directJoint ν lam (μ.colLen 1) +
      univ.val.map (trivialWeight (Gap ν lam) ∘ refineW .deg W.L)

/-- Add the same smooth factor to both sides of a character equality. -/
private theorem add_smooth {M : Type} [AddCommMonoid M] {a b c d e f j l : M}
    (m : M) (h : a + b + c = d + e + f + j + l) :
    a + (b + (c + m)) = d + ((e + f + j + m) + l) := by
  rw [← add_assoc, ← add_assoc, h]
  ac_rfl

/-- One character calculation suffices for all gap vectors. Use the
inserted ambient identity to cancel the smooth variables there. -/
theorem balance_of_joint (hd : D.physical = plane)
    (hs : SchurSupported μ ν lam) (hb : W.JointBalance) : W.Balance := by
  intro g M ⟨B⟩ _ hM
  have hi := inserted_expand g hs.diagrams_le.2
  have he := ambient_frame (expand_le g hs.diagrams_le.2) B M hM
  have eq := congrArg (Multiset.map (specialize plane ratios g)) hb
  simp only [Multiset.map_add (specialize plane ratios g), hi.vertical_joint, hi.direct_joint] at eq
  have h1 : (specialize (ι := Gap ν lam) plane ratios g) ∘ trivialWeight (Gap ν lam) = id :=
    funext (specialize_trivial g)
  have h2 (N : Multiset (Label (Gap ν lam))) :
      (N.map joint).map (specialize plane ratios g) = shifted g N := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl (fun i _ => specialize_joint g i)
  rw [h2,h2] at eq
  simp only [Multiset.map_map, ← Function.comp_assoc, h1, Function.id_comp] at eq
  unfold regraded
  rw [hd, ← add_assoc _ (univ.val.map (frameFree _ _)), he]
  simp only [pivotWeight, Multiset.map_map, weights, Function.comp_def] at eq ⊢
  exact add_smooth _ eq

/-- Slice transport for the component grading follows from the single
joint ambient identity on the original triple. -/
theorem sliceTransport_of_joint (hd : D.physical = plane)
    (hs : SchurSupported μ ν lam)
    (hb : W.JointBalance) : SliceTransport D ratios :=
  W.sliceTransport hs (W.balance_of_joint hd hs hb)

end WindowSplit

end MacdonaldFlow.Component
