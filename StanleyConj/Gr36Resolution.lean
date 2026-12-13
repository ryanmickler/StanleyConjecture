import StanleyConj.Gr36Order
import StanleyConj.Gr36Cancellation

/-!
# A sufficient polynomial certificate for the Gr(3,6) resolution

Gruson, Sam and Weyman, *Moduli of Abelian varieties, Vinberg θ-groups,
and free resolutions*, arXiv:1203.2575v2, §6.3, pp. 30–31, displays before
Remark 6.11 (https://arxiv.org/pdf/1203.2575v2#page=30), list the resolution
in characteristic zero without a proof in that passage. We specify the
torus characters of the free generators, using semistandard tableaux for
the Schur characters. Exactness concerns polynomial-linear maps at every
term before any evaluation at the origin.
-/

noncomputable section

open MvPolynomial UnionCorr.S6

namespace Gr36
namespace Resolution

/-- Polynomial degree together with the six Plücker label weights. -/
abbrev Grade := ℤ × (Fin 6 →₀ ℤ)

/-- Each coordinate has degree one and the content of its increasing triple. -/
def wt (j : Col) : Grade := (1, plWt j)

/-- A partition with six parts, padded on the right by zeros. -/
abbrev Shape := Fin 6 → ℕ

/-- Gruson, Sam and Weyman, arXiv:1203.2575v2, §6.3, pp. 30–31, the
partitions of each term just before Remark 6.11. The empty partition in
degree zero gives the free module of rank one. Multiplicity two in degree
five is recorded by repeating the partition. -/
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

/-- The ranks in the characteristic-zero Betti table on p. 31 of the same
version, in homological degree order. All terms after degree ten vanish. -/
def rank : ℕ → ℕ
  | 0 | 10 => 1
  | 1 | 9 => 35
  | 2 | 8 => 140
  | 3 | 7 => 301
  | 4 | 6 => 735
  | 5 => 1080
  | _ => 0

/-- A generator of Schur shape λ is indexed by a semistandard filling
using six letters. Row zero is the longest row. The columns increase
strictly upwards, and the rows weakly to the right. -/
def Semistandard (μ : Shape) (T : ∀ r : Fin 6, Fin (μ r) → Fin 6) : Prop :=
  (∀ r, Monotone (T r)) ∧ ∀ r s, r < s → ∀ j : Fin (μ r), ∀ k : Fin (μ s),
    j.val = k.val → T r j < T s k

/-- The degree of a tableau is its size divided by three, because a
Plücker variable accounts for three labels. The content records each
letter separately. -/
def tableauGrade (μ : Shape) (T : ∀ r : Fin 6, Fin (μ r) → Fin 6) : Grade :=
  (↑((∑ r, μ r) / 3), ∑ r, ∑ j, Finsupp.single (T r j) 1)

/-- Multiplicity at one grade, summed over the Schur modules in term n. -/
def multiplicity (n : ℕ) (a : Grade) : ℕ :=
  ((shapes n).map fun μ =>
    Nat.card {T : ∀ r : Fin 6, Fin (μ r) → Fin 6 //
      Semistandard μ T ∧ tableauGrade μ T = a}).sum

/-- Indices of the minimal free generators in degree n. -/
abbrev Gen (n : ℕ) := Fin (rank n)

/-- The generator of the degree-zero term. -/
def baseGen : Gen 0 := ⟨0, by decide⟩

/-- A shifted basis has the prescribed characters if counts agree in each
homological degree, ordinary degree and six-letter content. -/
def Characters (t : ∀ n, Gen n → Grade) : Prop :=
  t 0 baseGen = 0 ∧ ∀ n a, Nat.card {j : Gen n // t n j = a} = multiplicity n a

/-- The rank-one term maps to the coordinate ring by the canonical quotient. -/
def aug : (Gen 0 → R) →ₗ[R] Cone := coneIdeal.mkQ.comp (LinearMap.proj baseGen)

/-- The desired characteristic-zero resolution in the graded torus formulation.
The differential out of term n+1 is a single polynomial-linear map preserving
all seven degrees. Its reduction at the origin vanishes, as in Definition 1.1
of Gruson, Sam and Weyman, arXiv:1203.2575v2, p. 4. -/
def GrusonSamWeyman2013Sec63 : Prop :=
  ∃ (t : ∀ n, Gen n → Grade) (d : ∀ n, (Gen (n+1) → R) →ₗ[R] (Gen n → R)),
    Characters t ∧
    Function.Surjective aug ∧
    LinearMap.range (d 0) = LinearMap.ker aug ∧
    (∀ n, LinearMap.range (d (n+1)) = LinearMap.ker (d n)) ∧
    (∀ n, Cancellation.Graded wt (t (n+1)) (t n) (d n)) ∧
    ∀ n x, Cancellation.origin (d n x) = 0

/-- Finite matrix and character data still to be supplied. The first
differential has the proved Plücker row. Higher columns must pass the
Schreyer tests. The normalized pivot blocks are polynomial splittings,
and the residue inequalities test whether all scalar units were removed. -/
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
  ranks : ∀ n, Module.finrank ℂ (LinearMap.range (Cancellation.residue (blocks.d n))) ≤ pivots n
  character : Characters retained

/-- Open input for the explicit polynomial certificate approach. -/
def HasCertificate : Prop := Nonempty Certificate

/-- The polynomial certificate implies the minimal resolution of the
affine Plücker cone with the torus characters listed by Gruson, Sam and
Weyman, arXiv:1203.2575v2, §6.3, pp. 30–31. The exactness argument uses
straightening at zero, Schreyer reduction in positive degrees, and the
cycle lifts through the pivot blocks. -/
theorem grusonSamWeyman2013_sec_6_3_of_certificate (h : HasCertificate) :
    GrusonSamWeyman2013Sec63 := by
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
    exact c.blocks.minimal n (by simpa using c.ranks n)

end Resolution

end Gr36
