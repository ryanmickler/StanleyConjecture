import StanleyConj.S6Gr36Order
import StanleyConj.Gr36Cancellation

/-!
# The minimal resolution of the Plücker cone of Gr(3,6): statement and a sufficient certificate

This module states the minimal graded free resolution of the cone over Gr(3,6) listed by Gruson,
Sam and Weyman, in terms of torus characters, and proves it from a certificate. A certificate
consists of a sequence of polynomial matrices that passes the tests of `Gr36Schreyer`, together
with pivot data for cancellation (`Gr36Cancellation`) whose retained basis has the listed
characters. The statement is the `def … : Prop` `Gr36.Resolution.grusonSamWeyman2013_sec_6_3_minimal_resolution`. It
is not proved in Lean, since no certificate has been constructed in Lean. It is the target in
`notes/inprogress/macdonald_flow_polytope/plucker_resolution.md`, §4.

**The source.** Gruson, Sam and Weyman, *Moduli of Abelian varieties, Vinberg θ-groups, and free
resolutions*, arXiv:1203.2575v2, §6.3 "Flag variety", pp. 30–31
(https://arxiv.org/pdf/1203.2575v2#page=30), consider the smallest nonzero orbit closure in
⋀³ℂ⁶, the affine cone over Gr(3,6), and take Sym(⋀³ℂ⁶) as the coordinate ring of the ambient
space. In characteristic zero they list the terms F_1, …, F_10 of its minimal free resolution by
partitions, from F_1 = (2,1⁴) to F_10 = (7⁶), and give its graded Betti table on p. 31,
immediately before Remark 6.11. That passage contains no proof. Their Definition 1.1 (p. 4) calls a
free resolution minimal when d_i(F_i) ⊆ 𝔪F_{i−1} for i > 0, where 𝔪 is the maximal ideal. These
passages were read in the arXiv v2 PDF on 14 December 2026. The arXiv record gives the published
version in *Commutative Algebra*, edited by Peeva, Springer, 2013, pp. 419–469. The numbering cited
here is that of arXiv v2 (21 January 2013).

**Translation.** R is the polynomial ring over ℂ in the twenty unsigned Plücker coordinates p_J
of `S6Gr36Standard`. The variable p_J has degree one and content e_J := Σ_{a∈J} e_a ∈ ℤ⁶
(`Gr36.Resolution.wt`). Here a partition λ of size 3j listed for F_n is read as generators of
internal degree j whose character under the diagonal torus of GL₆ is the Schur polynomial
s_λ(x_0, …, x_5). The coefficient of x^c in s_λ is counted as the number of semistandard fillings
of λ of content c (`Gr36.Resolution.multiplicity`). Let r_n be the total rank of F_n in the
Betti table (`Gr36.Resolution.rank`), and let I be the cone ideal. The Lean statement asks for a
graded free resolution

  0 ← R/I ← F_0 ← F_1 ← ⋯ ← F_10 ← 0,  F_n = R^{r_n},

by matrices homogeneous for degree and content, such that each grade occurs in the basis of F_n
as often as the semistandard fillings of that grade of the partitions listed for F_n, and such
that every differential vanishes at the origin. This is the torus-character form of the
source's statement. It does not assert that the maps are GL₆-equivariant.

**Main results.**
* `Gr36.Resolution.grusonSamWeyman2013_sec_6_3_minimal_resolution`: the statement above, not proved in Lean.
* `Gr36.Resolution.Characters.minimal`: a homogeneous map between consecutive terms with the
  listed characters vanishes at the origin, since consecutive terms have no internal degree in
  common (`Gr36.Resolution.shifts_disjoint`).
* `Gr36.Resolution.grusonSamWeyman2013_sec_6_3_of_certificate`: a certificate implies the
  statement.

The existence of a certificate, `Gr36.Resolution.HasCertificate`, is open in Lean.
`S6Gr36Selection` reduces it to finite data. The exact computation `checks/check_gr36_schreyer.py`
(`plucker_resolution.md`, §3) constructs such matrices and checks the characters in all 1,432
pairs of homological degree and torus weight; its output is not imported into Lean.

For the triple T = ((2,1),(2,1);(3,2,1)), the written argument in
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §6, identifies the tangent cone
TC_T of the union correspondence, up to a factor of affine space, with this cone. The agreement
of these characters with the flow polytope calculation for T is an exact computation
(`plucker_resolution.md`, §5). Neither is formalized here.

**Sources.** Gruson, Sam and Weyman as above; `plucker_resolution.md`, §§1 and 4;
`notes/inprogress/macdonald_flow_polytope/plucker_resolution_record.md`, §3 "Pivot cancellation
and the statement to be proved".
-/

noncomputable section

open MvPolynomial UnionCorr.S6

namespace Gr36
namespace Resolution

/-- Grades of basis vectors: the ordinary degree in ℤ together with the content in ℤ⁶. -/
abbrev Grade := ℤ × (Fin 6 →₀ ℤ)

/-- The grade of the Plücker variable p_J: degree one and content e_J = Σ_{a∈J} e_a. -/
def wt (j : Col) : Grade := (1, plWt j)

/-- Six row lengths, used for partitions with at most six parts padded by zeros. The type does
not require the lengths to decrease. -/
abbrev Shape := Fin 6 → ℕ

/-- The partitions of the term F_n of the minimal resolution listed by Gruson, Sam and Weyman,
arXiv:1203.2575v2, §6.3, pp. 30–31. F_0 = R is given by the empty partition. The source's
F_5 = (5,4²,3²,2)^{⊕2} is recorded by listing that partition twice. The list is empty above
n = 10. -/
def shapes : ℕ → List Shape
  | 0 => [![0,0,0,0,0,0]]
  | 1 => [![2,1,1,1,1,0]]
  | 2 => [![2,2,2,2,1,0], ![3,2,1,1,1,1]]
  | 3 => [![3,3,2,2,1,1], ![3,3,3,3,3,0], ![5,2,2,2,2,2]]
  | 4 => [![4,4,4,2,2,2], ![4,4,3,3,3,1], ![5,3,3,3,2,2]]
  | 5 => [![5,4,4,3,3,2], ![5,4,4,3,3,2]]
  | 6 => [![5,5,4,4,4,2], ![5,5,5,3,3,3], ![6,4,4,4,3,3]]
  | 7 => [![7,4,4,4,4,4], ![5,5,5,5,5,2], ![6,6,5,5,4,4]]
  | 8 => [![6,6,6,6,5,4], ![7,6,5,5,5,5]]
  | 9 => [![7,6,6,6,6,5]]
  | 10 => [![7,7,7,7,7,7]]
  | _ => []

/-- The total ranks 1, 35, 140, 301, 735, 1080, 735, 301, 140, 35, 1 of F_0, …, F_10 in the
characteristic-zero Betti table of Gruson, Sam and Weyman, arXiv:1203.2575v2, p. 31. The rank
is zero above F_10. -/
def rank : ℕ → ℕ
  | 0 | 10 => 1
  | 1 | 9 => 35
  | 2 | 8 => 140
  | 3 | 7 => 301
  | 4 | 6 => 735
  | 5 => 1080
  | _ => 0

/-- T is a semistandard filling of the diagram with row lengths μ by the labels 0, …, 5, in
French notation: row r, counted upwards from row 0, has μ_r boxes, the labels weakly increase
along each row to the right, and they strictly increase up each column. The column condition
is imposed between any two rows r < s. -/
def Semistandard (μ : Shape) (T : ∀ r : Fin 6, Fin (μ r) → Fin 6) : Prop :=
  (∀ r, Monotone (T r)) ∧ ∀ r s, r < s → ∀ j : Fin (μ r), ∀ k : Fin (μ s),
    j.val = k.val → T r j < T s k

/-- The grade of a filling: degree |μ|/3, since each Plücker variable has three labels, and
content the vector counting the boxes that hold each label. -/
def tableauGrade (μ : Shape) (T : ∀ r : Fin 6, Fin (μ r) → Fin 6) : Grade :=
  (↑((∑ r, μ r) / 3), ∑ r, ∑ j, Finsupp.single (T r j) 1)

/-- The number m_n(a) of basis vectors of grade a expected in F_n: the number of semistandard
fillings of grade a, summed over the partitions listed for F_n. For a = (j, c) it is the coefficient
of x^c in the sum of s_λ(x_0, …, x_5) over the listed partitions λ of size 3j. -/
def multiplicity (n : ℕ) (a : Grade) : ℕ :=
  ((shapes n).map fun μ =>
    Nat.card {T : ∀ r : Fin 6, Fin (μ r) → Fin 6 //
      Semistandard μ T ∧ tableauGrade μ T = a}).sum

/-- The index set of the basis of F_n, with r_n elements. -/
abbrev Gen (n : ℕ) := Fin (rank n)

/-- The basis vector of F_0 = R. -/
def baseGen : Gen 0 := ⟨0, by decide⟩

/-- Grades t of the bases of the F_n have the listed characters: the basis vector of F_0 has
grade 0, and for every n and every grade a, the number of basis vectors of F_n of grade a is
m_n(a). -/
def Characters (t : ∀ n, Gen n → Grade) : Prop :=
  t 0 baseGen = 0 ∧ ∀ n a, Nat.card {j : Gen n // t n j = a} = multiplicity n a

/-- The internal degrees |λ|/3 of the partitions λ listed for F_n, with repetition. -/
def shifts (n : ℕ) : List ℤ :=
  (shapes n).map fun μ => Int.ofNat ((∑ r, μ r) / 3)

/-- The lists of internal degrees of F_n and F_{n+1} have no element in common. -/
theorem shifts_disjoint (n : ℕ) (a : ℤ) (h : a ∈ shifts n) :
    a ∉ shifts (n+1) := by
  have tab : ∀ k : Fin 11, ∀ d ∈ shifts k.val, d ∉ shifts (k.val + 1) := by
    decide +kernel
  by_cases hk : n < 11
  · exact tab ⟨n,hk⟩ a h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hk)
  simp [shifts, shapes] at h

/-- If t has the listed characters, then the degree of each basis vector of F_n is one of the
internal degrees listed for F_n. A basis vector of any other degree would have no filling of
its grade. No fillings are enumerated. -/
theorem Characters.degree {t : ∀ n, Gen n → Grade} (ht : Characters t)
    (n : ℕ) (j : Gen n) : (t n j).1 ∈ shifts n := by
  classical
  by_contra h
  have h0 : multiplicity n (t n j) = 0 := by
    unfold multiplicity
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hx
    let T := {T : ∀ r : Fin 6, Fin (μ r) → Fin 6 //
      Semistandard μ T ∧ tableauGrade μ T = t n j}
    have : IsEmpty T := by
      refine ⟨fun y => h ?_⟩
      unfold shifts
      exact List.mem_map.mpr ⟨μ, hμ, congrArg Prod.fst y.property.2⟩
    exact Nat.card_eq_zero.mpr (Or.inl this)
  rw [← ht.2] at h0
  have : Nonempty {i : Gen n // t n i = t n j} := ⟨j,rfl⟩
  exact (Nat.card_pos.ne' h0)

/-- Minimality from the characters. If t has the listed characters and f : F_{n+1} → F_n is
homogeneous of degree zero for these grades, then f(x) vanishes at the origin for every x. A
nonzero constant entry would join basis vectors of equal grade, and in particular equal
degree, in consecutive terms, which `shifts_disjoint` excludes. -/
theorem Characters.minimal {t : ∀ n, Gen n → Grade} (ht : Characters t)
    {n : ℕ} {f : (Gen (n+1) → R) →ₗ[R] (Gen n → R)}
    (hf : Cancellation.Graded wt (t (n+1)) (t n) f) (x : Gen (n+1) → R) :
    Cancellation.origin (f x) = 0 := by
  classical
  have hx : x = ∑ i, x i • (Pi.single i 1 : Gen (n+1) → R) := by
    ext1 k
    simp [Finset.sum_apply, Pi.single_apply]
  funext j
  change constantCoeff (f x j) = 0
  rw [hx, map_sum, Finset.sum_apply, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  apply mul_eq_zero_of_right
  have hp : Cancellation.Piece wt (t (n+1)) (Pi.single i 1 : Gen (n+1) → R) (t (n+1) i) := by
    intro k
    by_cases h : k = i
    · subst k
      rw [Pi.single_eq_same, sub_self]
      exact isWeightedHomogeneous_one ..
    rw [Pi.single_eq_of_ne h]
    exact isWeightedHomogeneous_zero ..
  by_contra h
  rw [constantCoeff_eq] at h
  have he := hf _ _ hp j h
  rw [map_zero, eq_comm, sub_eq_zero] at he
  have hi := ht.degree (n+1) i
  rw [he] at hi
  exact shifts_disjoint n _ (ht.degree n j) hi

/-- The augmentation F_0 = R → R/I, the quotient map by the cone ideal I. -/
def aug : (Gen 0 → R) →ₗ[R] Cone := coneIdeal.mkQ.comp (LinearMap.proj baseGen)

/-- The minimal resolution of the cone over Gr(3,6) of Gruson, Sam and Weyman, arXiv:1203.2575v2,
§6.3, pp. 30–31, in torus-character form. There are grades t_n on the bases of F_n = R^{r_n}
and R-linear maps d_n : F_{n+1} → F_n such that the grades have the listed characters
(`Characters`); the augmentation R → R/I is surjective with kernel the image of d_0; the image
of d_{n+1} is the kernel of d_n for every n; each d_n is homogeneous of degree zero for degree
and content; and each d_n vanishes at the origin, which is minimality in the sense of
Definition 1.1 of the source (p. 4). GL₆-equivariance is not asserted. This statement is not
proved in Lean. `grusonSamWeyman2013_sec_6_3_of_certificate` proves it from a certificate. -/
def grusonSamWeyman2013_sec_6_3_minimal_resolution : Prop :=
  ∃ (t : ∀ n, Gen n → Grade) (d : ∀ n, (Gen (n+1) → R) →ₗ[R] (Gen n → R)),
    Characters t ∧
    Function.Surjective aug ∧
    LinearMap.range (d 0) = LinearMap.ker aug ∧
    (∀ n, LinearMap.range (d (n+1)) = LinearMap.ker (d n)) ∧
    (∀ n, Cancellation.Graded wt (t (n+1)) (t n) (d n)) ∧
    ∀ n x, Cancellation.origin (d n x) = 0

/-- Data from which the minimal resolution follows. A certificate consists of
* a tower A of polynomial matrices whose first matrix is the row of quadrics (`start`) and which
  passes the tests of `Gr36Schreyer` up to length ten (`checks`);
* pivot data for cancellation in A (`blocks`), with a number of pivot pairs for each d_n
  (`pivots n`) and retained bases of ranks r_n, whose maps d_n are those of A (`input`) and whose
  inclusion i_0 satisfies i_0(x)_z = x_0, where z is the basis index of the rank-one term of A
  and 0 the retained basis vector of F_0 (`base`);
* grades of the raw bases (`shifts`), of the retained bases (`retained`) and of the pivot
  coordinates (`pivotGrade`), for which all maps are homogeneous of degree zero (`graded`);
* the listed characters for the retained grades (`character`).

No rank condition at the origin is required, since minimality follows from the characters. -/
structure Certificate where
  A : Schreyer.Tower Col ℂ
  start : Starts A
  checks : A.Certificate 10
  pivots : ℕ → ℕ
  blocks : Cancellation.Blocks R (fun n => Fin (A.rank n)) Gen (fun n => Fin (pivots n))
  input : ∀ n, blocks.d n = A.d n
  base : ∀ x, blocks.i 0 x start.z = x baseGen
  shifts : ∀ n, Fin (A.rank n) → Grade
  retained : ∀ n, Gen n → Grade
  pivotGrade : ∀ n, Fin (pivots n) → Grade
  graded : blocks.Homogeneous wt shifts retained pivotGrade
  character : Characters retained

/-- A certificate exists. This is open: no certificate has been constructed in Lean. -/
def HasCertificate : Prop := Nonempty Certificate

/-- A certificate implies `grusonSamWeyman2013_sec_6_3_minimal_resolution`, the minimal resolution of the cone over
Gr(3,6) with the torus characters listed by Gruson, Sam and Weyman, arXiv:1203.2575v2, §6.3,
pp. 30–31. Exactness at R comes from straightening (`Gr36.Starts.exact_zero`) and at positive
terms from the tests (`Gr36.Schreyer.Tower.Certificate.exact`). Cancellation preserves both
(`Gr36.Cancellation.Blocks.exact`, `Gr36.Cancellation.Blocks.exact_zero` and
`Gr36.Cancellation.Blocks.onto`). Minimality is `Characters.minimal`. -/
theorem grusonSamWeyman2013_sec_6_3_of_certificate (h : HasCertificate) :
    grusonSamWeyman2013_sec_6_3_minimal_resolution := by
  obtain ⟨c⟩ := h
  have hp (n) : LinearMap.range (c.blocks.d (n+1)) = LinearMap.ker (c.blocks.d n) := by
    rw [c.input, c.input]
    exact c.checks.exact n
  have hz : LinearMap.range (c.blocks.d 0) = LinearMap.ker c.start.aug := by
    rw [c.input]
    exact c.start.exact_zero
  have he : c.start.aug.comp (c.blocks.i 0) = aug := by
    apply LinearMap.ext
    intro x
    change coneIdeal.mkQ (c.blocks.i 0 x c.start.z) = coneIdeal.mkQ (x baseGen)
    rw [c.base]
  refine ⟨c.retained, c.blocks.reduced, c.character, ?_, ?_, c.blocks.exact hp,
    c.blocks.graded wt c.graded, ?_⟩
  · rw [← he]
    exact c.blocks.onto c.start.aug hz c.start.onto
  · rw [← he]
    exact c.blocks.exact_zero c.start.aug hp hz
  · intro n
    exact c.character.minimal (c.blocks.graded wt c.graded n)

end Resolution

end Gr36
