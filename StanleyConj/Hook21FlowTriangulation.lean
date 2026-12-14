import StanleyConj.Hook21FlowPolytope

/-!
# Open faces of a triangulation of ∇ₙ

Notation is as in `Hook21FlowPolytope`: E is the lattice square, ∂ the margin map, 1_G the
indicator table of a set G of boxes, pᵢⱼ the roots and ∇ₙ the cone they generate. For a table
t on E, supp t is the set of boxes at which t is positive (`support`).

* v(m) is the number of positive coordinates of a pair m = (r,c), counting rows and columns
  separately (`occupied`). For m ∈ ∇ₙ it is the v(m) of `def:master`.
* #V(G) := v(∂1_G) is the number of rows and columns met by a set G of boxes, counted as
  vertices of the complete bipartite graph K_{n,n} (`vertices`).

**Triangulations.** Lean's `Triangulation` is a family of sets of boxes, the faces, closed
under taking subsets, such that every m ∈ ∇ₙ is ∂t for exactly one real table t ≥ 0 with
supp t a face. The entries of t are the coordinates of m on the roots of its face. This
replaces the manuscript's `def:triangulation`, a finite family of simplicial cones
cone{pₑ : e ∈ G} with linearly independent roots, whose union is ∇ₙ and any two of which meet
in a common face of each. This is the cone form of a triangulation of Q_{K_{n,n}} in §3 of
Kálmán and Postnikov (see `Hook21FlowPolytope`): maximal simplices spanned by vertices that
pairwise meet in a common face and cover Q_G. By their Lemma 3.4, after Postnikov 2009,
Lemma 12.6, the simplices of two spanning trees meet in a common face exactly when no cycle of
G alternates between the two trees. Lean does not prove the translation between the two definitions.
From the manuscript's definition to Lean's it would use `lem:tripartition` and the
independence of the roots of each cone. In these modules "any triangulation" refers to Lean's
definition.

## Main results

* `integral_subtable`: a nonnegative real table with integral margins can be replaced by a
  nonnegative integral table with the same margins whose support is contained in the original
  support.
* `Triangulation.mickler2026_open_face_lattice_partition`: for integral m ∈ ∇ₙ the unique
  table on a face is integral, the lattice form of `lem:forestface` (ii) and
  `lem:tripartition`.
* `mickler2026_positive_coordinates`: v(∂t) = #V(supp t) for every nonnegative integral
  table t, the count in `lem:forestface` (iii).

**Source.** Mickler, *Macdonald Littlewood–Richardson coefficients via congruences*,
unpublished manuscript `hidden_structure_2/wall_factorization.tex`, version of 5 September 2026
(Git blob `01e14a87271fab179fea2e302f5acce9b64ee76a`, commit `340f07f6`), §"Triangulations of
the cone": `def:triangulation`, `lem:forestface` (ii)–(iii) and `lem:tripartition`. Integrality
is Lemma 3.3 of Kálmán and Postnikov, *Root polytopes, Tutte polynomials, and a duality
theorem for bipartite graphs*, Proc. Lond. Math. Soc. 114 (2017), in the numbering of
arXiv:1602.04449v1: for a simplex σ spanned by vertices v₁, …, v_m of Q_G, the lattice points
of s·σ are the sums Σ λᵢ vᵢ with λᵢ ∈ ℕ and Σ λᵢ = s. Their proof and the manuscript's remove
the leaves of the forest one at a time. The proof here is ours:
it applies the integrality theorem for circulation networks (`Network.exists_integral`).
-/

noncomputable section

open Finset EnumerativeCombinatorics

namespace MacdonaldFlow.Hook

variable {n : ℕ} {A : Type}

/-- The set supp t of boxes at which the table t is positive. -/
def support [Zero A] [LinearOrder A] (t : Box n → A) : Finset (Box n) :=
  univ.filter fun e => 0 < t e

/-- A box e lies in supp t if and only if t(e) > 0. -/
@[simp] theorem mem_support [Zero A] [LinearOrder A] (t : Box n → A) (e : Box n) :
    e ∈ support t ↔ 0 < t e := by simp [support]

/-- The support of the indicator table 1_G is G. -/
@[simp] theorem support_bits (G : Finset (Box n)) : support (bits G) = G := by
  ext e
  by_cases h : e ∈ G <;> simp [bits,h]

/-- A triangulation of ∇ₙ in Lean's sense: a family of sets of boxes, the faces, closed under
taking subsets, such that each m ∈ ∇ₙ is ∂t for exactly one real table t ≥ 0 with supp t a
face. Uniqueness is taken over all faces, and the empty face gives the origin. This replaces
the simplicial cones of the manuscript's `def:triangulation`; Lean does not prove the
translation between the two (see the module docstring). The definition imposes no lattice
condition. -/
structure Triangulation (n : ℕ) where
  /-- The faces, as sets of boxes. The empty set is a face by `empty_mem`. -/
  faces : Finset (Finset (Box n))
  /-- Every subset of a face is a face. -/
  subface : ∀ {F G}, F ⊆ G → G ∈ faces → F ∈ faces
  /-- Each m ∈ ∇ₙ is ∂t for exactly one real table t ≥ 0 whose support is a face. -/
  partition : ∀ m : Pair n ℝ, InCone m → ∃! t : Box n → ℝ,
    (∀ e, 0 ≤ t e) ∧ support t ∈ faces ∧ boundary t = m

/-- Casting an integral table to ℝ commutes with the margin map. -/
theorem boundary_cast (t : Box n → ℤ) :
    boundary (intVec t) = realPair (boundary t) := by
  ext <;> simp [boundary, realPair, intVec]

/-- Let m be an integral pair in ∇ₙ and t ≥ 0 a real table with ∂t = m. Then some integral
table s ≥ 0 has ∂s = m and supp s ⊆ supp t. In the one-vertex network, fix every forward edge
at its value in the flow with zero direct table and through margins m, and bound the return
edge at each box e between 0 and ⌈t(e)⌉. The table t gives a feasible real circulation, so
the integrality theorem (`Network.exists_integral`) gives an integral one; its return table
vanishes wherever t does. -/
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

/-- An integral table t is on a face of D when t ≥ 0 and supp t is a face of D. -/
def OnFace (t : Box n → ℤ) : Prop := (∀ e, 0 ≤ t e) ∧ support t ∈ D.faces

/-- If an integral table is on a face of D, so is its cast to ℝ. -/
theorem cast_onFace {t : Box n → ℤ} (ht : D.OnFace t) :
    (∀ e, 0 ≤ intVec t e) ∧ support (intVec t) ∈ D.faces := by
  simpa [intVec,support,OnFace] using ht

/-- For integral m ∈ ∇ₙ there is exactly one integral table t on a face of D with ∂t = m
(`lem:forestface` (ii) and `lem:tripartition`). The real partition is part of the definition
of a triangulation, so the content here is integrality. `integral_subtable` gives an
integral table with margins m whose support is contained in the support of the real table.
Subsets of faces are faces, and real uniqueness identifies the two tables. This proof is
ours. -/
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

/-- Two integral tables on faces of D with the same margins are equal. -/
theorem unique {a b : Box n → ℤ} (ha : D.OnFace a) (hb : D.OnFace b)
    (h : boundary a = boundary b) : a = b :=
  (D.mickler2026_open_face_lattice_partition (boundary_inCone hb.1)).unique
    ⟨ha,h⟩ ⟨hb,rfl⟩

/-- The empty set is a face of D, also when n = 0: it is a subset of the face of the table of
the origin. -/
theorem empty_mem : ∅ ∈ D.faces := by
  obtain ⟨_,⟨_,hg,_⟩,_⟩ := D.partition 0 (by simp [InCone])
  exact D.subface (empty_subset _) hg

end Triangulation

/-- The number v(m) of positive coordinates of an integral pair m = (r,c), counting rows and
columns separately. For m ∈ ∇ₙ it is the v(m) of `def:master`, the number of nonzero
coordinates. -/
def occupied (m : Margins n) : ℕ :=
  (univ.filter fun i => 0 < m.1 i).card + (univ.filter fun j => 0 < m.2 j).card

/-- The number #V(G) := v(∂1_G) of rows and columns met by a set G of boxes, counted as
vertices of K_{n,n}. A diagonal box (i,i) meets row i and column i, which count as two
vertices. -/
def vertices (G : Finset (Box n)) : ℕ := occupied (boundary (bits G))

/-- A sum of nonnegative integers is positive if and only if some term is positive. -/
theorem sum_positive_iff {t : Fin n → ℤ} (ht : ∀ i, 0 ≤ t i) :
    0 < ∑ i, t i ↔ ∃ i, 0 < t i := by
  constructor
  · intro h
    by_contra! he
    exact h.not_ge (sum_nonpos fun i _ => he i)
  · rintro ⟨i,hi⟩
    exact hi.trans_le (single_le_sum (fun j _ => ht j) (mem_univ _))

/-- For every nonnegative integral table t, the number of positive coordinates of ∂t equals
the number of rows and columns met by supp t: v(∂t) = #V(supp t). A row or column sum of t is
positive exactly when that row or column meets supp t. This is the count in
`lem:forestface` (iii). The manuscript states the set equality, for points of an open face;
Lean states the count, for every nonnegative integral table. -/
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
