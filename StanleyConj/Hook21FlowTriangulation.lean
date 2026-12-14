import StanleyConj.Hook21FlowPolytope

/-!
# Open faces of a triangulation of Mickler's cone

Mickler, *Macdonald Littlewood-Richardson coefficients via congruences*,
`hidden_structure_2/wall_factorization.tex`, blob `01e14a87271fab179fea2e302f5acce9b64ee76a`,
"Triangulations of the cone", `def:triangulation`, `lem:forestface` (ii)–(iii)
and `lem:tripartition`. We specify a real triangulation in coordinates
by its hereditary set of faces and unique nonnegative representations.
For integrality we give a different proof, using `Network.exists_integral`.
-/

noncomputable section

open Finset EnumerativeCombinatorics

namespace MacdonaldFlow.Hook

variable {n : ℕ} {A : Type}

/-- Positive coordinates of a table. On a nonnegative table these are
exactly the rays of its relatively open face. -/
def support [Zero A] [LinearOrder A] (t : Box n → A) : Finset (Box n) :=
  univ.filter fun e => 0 < t e

/-- Membership in the open support. -/
@[simp] theorem mem_support [Zero A] [LinearOrder A] (t : Box n → A) (e : Box n) :
    e ∈ support t ↔ 0 < t e := by simp [support]

/-- The support of the binary table is the given subset. -/
@[simp] theorem support_bits (G : Finset (Box n)) : support (bits G) = G := by
  ext e
  by_cases h : e ∈ G <;> simp [bits,h]

/-- A real triangulation by the rays pᵢⱼ. The coordinates of a point
on its unique relatively open face are positive there and zero elsewhere.
Uniqueness is across all faces, including the empty face for the origin.
The definition imposes no lattice condition. -/
structure Triangulation (n : ℕ) where
  /-- All faces, including the empty face. -/
  faces : Finset (Finset (Box n))
  /-- Deleting generators gives a face. -/
  subface : ∀ {F G}, F ⊆ G → G ∈ faces → F ∈ faces
  /-- For each point of the real cone a unique nonnegative table of
  coefficients is supported on a face. -/
  partition : ∀ m : Pair n ℝ, InCone m → ∃! t : Box n → ℝ,
    (∀ e, 0 ≤ t e) ∧ support t ∈ faces ∧ boundary t = m

/-- Casting integral tables commutes with the boundary. -/
theorem boundary_cast (t : Box n → ℤ) :
    boundary (intVec t) = realPair (boundary t) := by
  ext <;> simp [boundary, realPair, intVec]

/-- Every nonnegative real table with integral margins can be replaced
by a nonnegative integral table with the same margins on a subset of its
support. Freeze the boundary edges of the one-vertex network and bound
each return edge by the ceiling of its value in t. -/
theorem integral_subtable {m : Margins n} (hm : InCone m)
    (t : Box n → ℝ) (ht : ∀ e, 0 ≤ t e) (hb : boundary t = realPair m) :
    ∃ s : Box n → ℤ, (∀ e, 0 ≤ s e) ∧ support s ⊆ support t ∧ boundary s = m := by
  let f := assemble (0 : Box n → ℤ) m
  have hf : intVec f = assemble 0 (realPair m) := by
    unfold f
    rw [cast_assemble]
    rw [show intVec (0 : Box n → ℤ) = 0 by ext; simp [intVec]]
  have tot : (sinkMargin (intVec f), sourceMargin (intVec f)) = realPair m := by
    rw [hf, totals_assemble, boundary_zero, zero_add]
  have cf : Conserved (intVec f) := by
    rw [hf]
    exact ((forward_assemble _ _).mpr
      ⟨⟨le_rfl, fun _ => zero_le_one⟩,(realPair_inCone m).mpr hm⟩).2.2
  let lo : Edge n 1 1 → ℤ := Sum.elim f 0
  let hi : Edge n 1 1 → ℤ := Sum.elim f (fun e => ⌈t e⌉)
  have hex : ((graph n 1 1).box lo hi).Nonempty := by
    refine ⟨Sum.elim (intVec f) t, ⟨?_,?_⟩, (balanced_iff_margins _ _).mpr
      ⟨cf,congrArg Prod.fst (hb.trans tot.symm),congrArg Prod.snd (hb.trans tot.symm)⟩⟩
    · rintro (e | e)
      · exact le_rfl
      · simpa [lo,intVec] using ht e
    · rintro (e | e)
      · exact le_rfl
      · exact Int.le_ceil _
  obtain ⟨z,⟨hl,hu⟩,hz⟩ := Network.exists_integral hex
  let s : Box n → ℤ := fun e => z (.inr e)
  have he : intVec z = Sum.elim (intVec f) (intVec s) := by
    funext e
    rcases e with e|e
    · exact le_antisymm (hu (.inl e)) (hl (.inl e))
    · rfl
  rw [he, balanced_iff_margins] at hz
  have hbm : realPair (boundary s) = realPair m := by
    rw [← boundary_cast, ← tot]
    exact Prod.ext hz.2.1 hz.2.2
  refine ⟨s, fun e => ?_, ?_, ?_⟩
  · simpa [s,lo,intVec] using hl (.inr e)
  · intro e ha
    rw [mem_support] at ha ⊢
    by_contra! h
    have h0 := le_antisymm h (ht e)
    have h1 : s e ≤ 0 := by simpa [s,hi,intVec,h0] using hu (.inr e)
    exact ha.not_ge h1
  · ext i
    · simpa [realPair,intVec] using congrArg (fun p => p.1 i) hbm
    · simpa [realPair,intVec] using congrArg (fun p => p.2 i) hbm

namespace Triangulation

variable (D : Triangulation n)

/-- Integral coordinates in an open face of D. -/
def OnFace (t : Box n → ℤ) : Prop := (∀ e, 0 ≤ t e) ∧ support t ∈ D.faces

/-- An integral table on a face also gives real coordinates on that face. -/
theorem cast_onFace {t : Box n → ℤ} (ht : D.OnFace t) :
    (∀ e, 0 ≤ intVec t e) ∧ support (intVec t) ∈ D.faces := by
  simpa [intVec,support,OnFace] using ht

/-- Mickler, `lem:forestface` (ii) and `lem:tripartition`. Each lattice
point belongs to exactly one relatively open face and its positive ray
coefficients there are integers. The integral circulation may initially
use fewer edges. Real uniqueness forces it to equal the original table. -/
theorem mickler2026_open_face_lattice_partition {m : Margins n} (hm : InCone m) :
    ∃! t : Box n → ℤ, D.OnFace t ∧ boundary t = m := by
  obtain ⟨t,⟨ht,hG,hb⟩,uniq⟩ := D.partition _ ((realPair_inCone m).mpr hm)
  obtain ⟨s,hs,hsub,he⟩ := integral_subtable hm t ht hb
  have hs' : D.OnFace s := ⟨hs,D.subface hsub hG⟩
  have eq (a : Box n → ℤ) (ha : D.OnFace a) (h : boundary a = m) : intVec a = t :=
    uniq _ ⟨(D.cast_onFace ha).1,(D.cast_onFace ha).2,by rw [boundary_cast,h]⟩
  refine ⟨s,⟨hs',he⟩,?_⟩
  rintro a ⟨ha,h⟩
  funext i
  simpa [intVec] using congrFun ((eq a ha h).trans (eq s hs' he).symm) i

/-- A margin pair determines the table on a face of D. -/
theorem unique {a b : Box n → ℤ} (ha : D.OnFace a) (hb : D.OnFace b)
    (h : boundary a = boundary b) : a = b :=
  (D.mickler2026_open_face_lattice_partition (boundary_inCone hb.1)).unique
    ⟨ha,h⟩ ⟨hb,rfl⟩

/-- The empty set is a face, including when n = 0. -/
theorem empty_mem : ∅ ∈ D.faces := by
  obtain ⟨_,⟨_,hg,_⟩,_⟩ := D.partition 0 (by simp [InCone])
  exact D.subface (empty_subset _) hg

end Triangulation

/-- Number of positive coordinates in a through-flow vector, v(m) of
Mickler's `def:master`. -/
def occupied (m : Margins n) : ℕ :=
  (univ.filter fun i => 0 < m.1 i).card + (univ.filter fun j => 0 < m.2 j).card

/-- The incident vertices of a lattice diagram are counted in the
bipartite graph, so the two ends of a diagonal are distinct. -/
def vertices (G : Finset (Box n)) : ℕ := occupied (boundary (bits G))

/-- For nonnegative integral lists the set of positive indices determines
whether their sum is positive. -/
theorem sum_positive_iff {t : Fin n → ℤ} (ht : ∀ i, 0 ≤ t i) :
    0 < ∑ i, t i ↔ ∃ i, 0 < t i := by
  constructor
  · intro h
    by_contra! he
    exact h.not_ge (sum_nonpos fun i _ => he i)
  · rintro ⟨i,hi⟩
    exact hi.trans_le (single_le_sum (fun j _ => ht j) (mem_univ _))

/-- Mickler, `lem:forestface` (iii), support assertion. In a relatively
open face the positive coordinates of m are precisely the incident
vertices. This part holds for every nonnegative table. -/
theorem mickler2026_positive_coordinates {t : Box n → ℤ} (ht : ∀ e, 0 ≤ t e) :
    occupied (boundary t) = vertices (support t) := by
  have hb (e : Box n) : 0 ≤ bits (support t) e := by unfold bits; split <;> decide
  have he (e : Box n) : 0 < bits (support t) e ↔ 0 < t e := by
    by_cases h : 0 < t e <;> simp [bits, h]
  unfold vertices occupied
  congr 1
  · apply congrArg Finset.card
    apply filter_congr
    intro i _
    simp only [boundary]
    rw [sum_positive_iff (fun j => ht (i,j)), sum_positive_iff (fun j => hb (i,j))]
    simp_rw [he]
  · apply congrArg Finset.card
    apply filter_congr
    intro j _
    simp only [boundary]
    rw [sum_positive_iff (fun i => ht (i,j)), sum_positive_iff (fun i => hb (i,j))]
    simp_rw [he]

end MacdonaldFlow.Hook
