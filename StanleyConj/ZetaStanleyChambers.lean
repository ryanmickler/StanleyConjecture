import StanleyConj.GenStanleyChambers
import StanleyConj.ZetaGeometricWeyl

/-!
# The lattice frame of the hook cone

The boxes pair `A_ij` with `B_ji` and `a_p` with `b_p`. The row, column and
transpose group acts on the chambers of the tangent-cone ideal of `Y_n` in this frame.
For n ≥ 4, `frameSymm_lattice_eq` in `ZetaStripWeyl.lean` identifies the WSG with this group.
-/

open Geo

namespace UnionCorr.WeylInv

open FrameSums

noncomputable section

variable {n : ℕ}

/-- The partner in each box of the lattice frame. -/
def latticePartner : YCoord n → YCoord n
  | .ap => .c .Bp
  | .c .Bp => .ap
  | .c (.A i j) => .c (.B j i)
  | .c (.B j i) => .c (.A i j)

private theorem latticePartner_involutive : Function.Involutive (latticePartner (n := n)) := by
  rintro (_ | (_ | _ | _)) <;> rfl

/-- The lattice frame with `A_ij` and `a_p` chosen as the marked coordinates. This
choice for the reduced model does not assert a labelling by physical partition hooks. -/
def latticeFrame (n : ℕ) : Frame (YCoord n) where
  δ := latticePartner_involutive.toPerm latticePartner
  δ_δ := latticePartner_involutive
  δ_ne := by rintro (_ | (_ | _ | _)) <;> simp [latticePartner]
  upper := Finset.univ.filter (fun m => (match m with
    | .ap | .c (.A _ _) => true
    | .c (.B _ _) | .c .Bp => false) = true)
  mem_upper := by rintro (_ | (_ | _ | _)) <;> simp [latticePartner]

/-- The two weights in each pair of the lattice frame sum to the same weight `bet`. -/
theorem wY_add_latticePartner (m : YCoord n) : wY m + wY (latticePartner m) = bet := by
  rcases m with _ | (_ | _ | _) <;> simp only [wY, wP, latticePartner] <;> abel

/-- Row permutations, column permutations and transpose preserve the pairs of the
lattice frame and lift to monomial symmetries of the tangent cone of `Y_n`. Thus the
lattice group is a subgroup of the frame's WSG. -/
theorem latticeGroupY_le_frameSymm (n : ℕ) :
    latticeGroupY n ≤ frameSymm (latticeFrame n) (tangentConeIdeal (Yideal n)) := by
  refine le_inf (latticeGroupY_le_monSymm_tangentCone n) ?_
  have hcomm (e : Equiv.Perm (YCoord n))
      (h : ∀ m, latticePartner (e m) = e (latticePartner m)) :
      e ∈ Subgroup.centralizer ({(latticeFrame n).δ} : Set (Equiv.Perm (YCoord n))) := by
    rw [Subgroup.mem_centralizer_iff]
    intro d hd
    have hd' : d = (latticeFrame n).δ := Set.mem_singleton_iff.mp hd
    subst d
    ext m
    exact h m
  rw [latticeGroupY, Subgroup.closure_le]
  rintro _ ((⟨s, rfl⟩ | ⟨p, rfl⟩) | h)
  · apply hcomm
    rintro (_ | (_ | _ | _)) <;> rfl
  · apply hcomm
    rintro (_ | (_ | _ | _)) <;> rfl
  · obtain rfl := Set.mem_singleton_iff.mp h
    apply hcomm
    rintro (_ | (_ | _ | _)) <;> rfl

/-- The lattice action on hook-model chambers is defined for all n. -/
instance (n : ℕ) : MulAction (latticeGroupY n)
    (Chamber (latticeFrame n) (tangentConeIdeal (Yideal n))) :=
  MulAction.compHom _ (Subgroup.inclusion (latticeGroupY_le_frameSymm n))

/-- The WSG of the lattice frame equals the lattice group if every monomial symmetry
permutation of the tangent cone already belongs to the lattice group. For n ≥ 4,
`ZetaStripWeyl.lean` proves this hypothesis. -/
theorem frameSymm_lattice_eq_of_upperBound (n : ℕ)
    (h : MonSymm.monSymm (tangentConeIdeal (Yideal n)) ≤ latticeGroupY n) :
    frameSymm (latticeFrame n) (tangentConeIdeal (Yideal n)) = latticeGroupY n :=
  le_antisymm (inf_le_left.trans h) (latticeGroupY_le_frameSymm n)

end

end UnionCorr.WeylInv
