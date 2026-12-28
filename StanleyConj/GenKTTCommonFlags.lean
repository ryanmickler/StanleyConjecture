import StanleyConj.GenKTTPerturb
import StanleyConj.SmoothHornCount

/-!
# Simultaneous row flags for the column perturbations

In `notes/geometric_ktt/horn_separation.md`, §5, each terminal piece needs one triple of row flags
which works for the determinant test of the piece and for the tests of finitely many perturbations
of it. The perturbations satisfy the size equation (9) and are taken with both signs. The column
bases and the width of the rectangle can depend on the test.

The existence of a transverse pair for each supported triple is `Flags.realized_of_positive` in
`SmoothHornSections`. It is based on P. Belkale, *Geometric proof of a conjecture of Fulton*,
arXiv:math/0511664v1, §3.5, p. 6. Transposing the equations shows that, for fixed column bases,
the suitable row frames contain a nonempty principal open set. The product of the finitely many
defining polynomials is nonzero, so some row frame is suitable for all the tests, even though
their column spaces have different dimensions.
-/

noncomputable section
namespace UnionCorr.KTT

open StanleySmooth StanleySmooth.Horn StanleySmooth.Horn.Flags

variable {n w : ℕ} {U V : Triple} {F : Frames (Fin n)} {G : Frames (Fin w)}

/-- The flag test of a triple `V` for the row frames `F` and the column bases `G` in an `n × w`
rectangle. The three diagrams fit in the rectangle, the sizes match, and zero is the only linear
map satisfying the box equations. Rows are labelled as in the diagrams. The inputs test the boxes
of the diagram, and the output tests the boxes outside it, so the output flag reads the rows in
increasing order of length, as in `Flags.schubert_eq`. The frames `F` are not assumed to be
bases. -/
structure FlagTest (V : Triple) (F : Frames (Fin n)) (G : Frames (Fin w)) : Prop where
  /-- The rectangle has positive width. -/
  width_pos : 0 < w
  /-- The first input fits in the rectangle. -/
  left : Fits n w V.1
  /-- The second input fits in the rectangle. -/
  right : Fits n w V.2.1
  /-- The output fits in the rectangle. -/
  out : Fits n w V.2.2
  /-- The total size identity makes the system square. -/
  size : V.2.2.size = V.1.size + V.2.1.size
  /-- The column covectors on each side form a basis. -/
  columns : Bases G
  /-- The homogeneous system of box equations has trivial kernel. -/
  transverse : Transverse (boxes (Equiv.refl _) (Equiv.refl _) V.1 V.2.1 V.2.2) F G

/-- A numbering of the box equations by the entries of the unknown matrix. It exists because the
size equation makes the two numbers equal. -/
def FlagTest.ordering (h : FlagTest V F G) :
    Fin n × Fin w ≃ equations (boxes (Equiv.refl (Fin n)) (Equiv.refl (Fin w))
      V.1 V.2.1 V.2.2) := by
  classical
  apply Fintype.equivOfCardEq
  let u := Equiv.refl (Fin n)
  let v := Equiv.refl (Fin w)
  have hb := Fintype.card_subtype_le (inside u v V.2.2)
  rw [Fintype.card_congr (cellsEquiv u v h.out), Fintype.card_coe, Fintype.card_prod] at hb
  change V.2.2.size ≤ _ at hb
  rw [card_equations u v h.left h.right h.out, Fintype.card_prod, ← h.size,
    Nat.add_sub_of_le hb]

/-- For row and column frames which pass the flag test, the determinant of the box equations is
nonzero. -/
theorem FlagTest.det_ne_zero (h : FlagTest V F G) :
    ((coeffs (boxes (Equiv.refl _) (Equiv.refl _) V.1 V.2.1 V.2.2) F G).submatrix
      h.ordering id).det ≠ 0 := by
  intro hd
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  apply hv
  apply (transverse_iff _ _ _).mp h.transverse
  rw [map_zero]
  funext i
  obtain ⟨j, rfl⟩ := h.ordering.surjective i
  exact congrFun hz j

/-- The row frames `F` pass the flag test of `V` for some positive width and some column bases. -/
def HasFlagTest (V : Triple) (F : Frames (Fin n)) : Prop :=
  ∃ (w : ℕ) (G : Frames (Fin w)), FlagTest V F G

open Perturb

/-- A supported triple with the prescribed row bound has a nonempty principal
open of suitable row frames. Its width and column bases are chosen before
varying the row frames. -/
private theorem row_open (hn : 0 < n) (hl : ∀ t, (side V t).length ≤ n)
    (hs : V.2.2.size = V.1.size + V.2.1.size) (hp : 0 < lrCoeff V.1 V.2.1 V.2.2) :
    ∃ p : MvPolynomial (Side × Fin n × Fin n) ℂ, p ≠ 0 ∧
      ∀ x, MvPolynomial.eval x p ≠ 0 → Bases (framesOf x) ∧ HasFlagTest V (framesOf x) := by
  let w := max 1 (max (V.1.rowLen 0) (max (V.2.1.rowLen 0) (V.2.2.rowLen 0)))
  have hw : 0 < w := by unfold w; omega
  have hμ : Fits n w V.1 := ⟨hl 0, by unfold w; omega⟩
  have hν : Fits n w V.2.1 := ⟨hl 1, by unfold w; omega⟩
  have hout : Fits n w V.2.2 := ⟨hl 2, by unfold w; omega⟩
  obtain ⟨F, G, hF, hG, ht⟩ := realized_of_positive (Equiv.refl (Fin n))
    (Equiv.refl (Fin w)) hn hw hμ hν hout hs hp
  obtain ⟨p, hp', ho⟩ := principal_open hF (transverse_swap ht)
  refine ⟨p, hp', fun x hx => ?_⟩
  obtain ⟨hb, ht'⟩ := ho x hx
  exact ⟨hb, w, G, hw, hμ, hν, hout, hs, hG, transverse_swap ht'⟩

/-- One triple of row bases which passes the flag test of `U` and those of two supported
perturbations at each column, one for each sign. Only the row bases are common to the tests. -/
structure PotentialFlag (U : Triple) (F : Frames (Fin U.2.2.length)) : Prop where
  /-- Each of the three row lists is a basis. -/
  bases : Bases F
  /-- The unperturbed triple passes the flag test. -/
  original : HasFlagTest U F
  /-- For every side and column there are perturbations `P` and `M` of signs `1` and `-1`, at the
  stretch `scale U.2.2.length`, whose flag tests are passed by these row bases. -/
  tests : ∀ c : Columns U, ∃ P M : Triple,
    ColumnPerturbation U P c.1 c.2 (scale U.2.2.length) 1 ∧
    ColumnPerturbation U M c.1 c.2 (scale U.2.2.length) (-1) ∧
    HasFlagTest P F ∧ HasFlagTest M F

/-- Let `P` and `M` be families of perturbations of `U` of signs `1` and `-1`, indexed by the
columns, at the stretch `scale U.2.2.length`. Some triple of row bases passes the flag tests of
`U` and of all members of both families. -/
theorem Triple.proportionalSelections.common_flags (hu : U.proportionalSelections)
    (P M : Columns U → Triple)
    (h : ∀ c, ColumnPerturbation U (P c) c.1 c.2 (scale U.2.2.length) 1 ∧
      ColumnPerturbation U (M c) c.1 c.2 (scale U.2.2.length) (-1)) :
    ∃ F : Frames (Fin U.2.2.length), Bases F ∧ HasFlagTest U F ∧
      ∀ c, HasFlagTest (P c) F ∧ HasFlagTest (M c) F := by
  classical
  have hn := Horn.length_pos hu.1
  have hl (t : Fin 3) : (side U t).length ≤ U.2.2.length := by
    obtain ⟨hμ, hν⟩ := Isospectral.diagrams_le_of_onUnion hu.2.1 hu.2.2.1
    fin_cases t
    · exact length_le_of_le hμ
    · exact length_le_of_le hν
    · exact le_rfl
  obtain ⟨p, hp, hU⟩ := row_open hn hl hu.2.1 (positive_of_onUnion hu.2.1 hu.2.2.1)
  choose q hq hP using fun c => row_open hn
    (fun t => ((h c).1.lengths t).trans_le (hl t)) (h c).1.size (h c).1.positive
  choose r hr hM using fun c => row_open hn
    (fun t => ((h c).2.lengths t).trans_le (hl t)) (h c).2.size (h c).2.positive
  have hex : ∃ x, MvPolynomial.eval x (p * ∏ c, q c * r c) ≠ 0 := by
    by_contra! hz
    have hprod : (∏ c, q c * r c) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun c _ => mul_ne_zero (hq c) (hr c)
    exact mul_ne_zero hp hprod (MvPolynomial.funext fun x => by rw [hz, map_zero])
  obtain ⟨x, hx⟩ := hex
  rw [map_mul, mul_ne_zero_iff, map_prod, Finset.prod_ne_zero_iff] at hx
  refine ⟨framesOf x, (hU x hx.1).1, (hU x hx.1).2, fun c => ?_⟩
  have hc := hx.2 c (Finset.mem_univ _)
  rw [map_mul, mul_ne_zero_iff] at hc
  exact ⟨(hP c x hc.1).2, (hM c x hc.2).2⟩

/-- **Simultaneous choice of flags for one piece, §5.** Every triple with proportional selections
has one triple of row bases which passes the flag tests of the triple and of both signs of its
perturbation at every column. For each test, `FlagTest.det_ne_zero` then gives a nonzero
determinant. -/
theorem Triple.proportionalSelections.potentialFlag (hu : U.proportionalSelections) :
    ∃ F : Frames (Fin U.2.2.length), PotentialFlag U F := by
  obtain ⟨P, M, h⟩ := hu.perturb_family
  obtain ⟨F, hb, hU, ht⟩ := hu.common_flags P M h
  exact ⟨F, hb, hU, fun c => ⟨P c, M c, (h c).1, (h c).2, ht c⟩⟩

end UnionCorr.KTT
