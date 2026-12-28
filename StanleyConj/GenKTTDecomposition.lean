import StanleyConj.GenKTTEtale
import StanleyConj.GenKTTSeparation
import StanleyConj.GenKTTRepetition

/-!
# Separating a monomial triple while bounding its tangent dimension

This is the termination argument of Section 3 of
`notes/geometric_ktt/horn_separation.md`. We separate the rows of a supported
monomial triple repeatedly until no separation test of `GenKTTSeparation`
applies. The resulting triples are called terminal, and the tangent dimension
of the original triple is at most the sum of theirs. This is the upper bound in
(5). The opposite bound is `tangentLowerBound_holds` in `GenKTTDisjointLift`.
The proof uses the equations of tangent vectors in place of the flow of a
vector field.

At a terminal triple with nonempty inputs, a tight Horn index selects the same
fraction of the boxes of the two inputs, by `Triple.terminal.balanced`. The
column motions of `GenKTTColumnTests` and `GenKTTColumnBalance` refine this to
individual columns.
-/

noncomputable section
namespace UnionCorr.KTT

open MvPolynomial WGA Module StanleySmooth StanleySmooth.Horn

/-- A triple is terminal if its output is nonempty, its output size is the sum
of its input sizes, its monomial point lies on the union, and the direction of
every separation test is tangent to the union at that point. No separation
test then applies to it. -/
def Triple.terminal (T : Triple) : Prop :=
  0 < T.2.2.size ∧ T.2.2.size = T.1.size + T.2.1.size ∧ T.OnU ∧
    ∀ D : SeparationTest T.1 T.2.1 T.2.2, D.direction ∈ tanAt (unionIdeal T.1 T.2.1 T.2.2) 0

/-- At a terminal triple, consider a tight Horn inequality with positive index
coefficient at the output rank. If it selects m boxes of the first input and n
boxes of the second, then |ν| m = |μ| n. -/
theorem Triple.terminal.balanced {T : Triple} (ht : T.terminal)
    {k : ℕ} {α β γ : YoungDiagram} (hi : Indices k T.2.2.length α β γ)
    (he : width k T.2.2 γ = width k T.1 α + width k T.2.1 β) :
    T.2.1.size * width k T.1 α = T.1.size * width k T.2.1 β :=
  balanced_of_not_detecting
    (fun h => h.not_tangent ht.2.1 ht.2.2.1 (ht.2.2.2 (relativeTest _ _ _))) hi he

/-- The list `l` consists of terminal triples whose row union is T and whose
tangent dimensions add to at least d. A triple may occur more than once in the
list. The row union is expressed by adding column heights. -/
structure RowDecomposition (T : Triple) (d : ℕ) (l : List Triple) : Prop where
  /-- Each member of the list is terminal. -/
  terminal : ∀ U ∈ l, Triple.terminal U
  /-- The first inputs recover the first input rows of T. -/
  mu : ∀ j, T.1.colLen j = (l.map fun U => U.1.colLen j).sum
  /-- The second inputs recover the second input rows of T. -/
  nu : ∀ j, T.2.1.colLen j = (l.map fun U => U.2.1.colLen j).sum
  /-- The outputs recover the output rows of T. -/
  lam : ∀ j, T.2.2.colLen j = (l.map fun U => U.2.2.colLen j).sum
  /-- The output sizes also add. -/
  size : T.2.2.size = (l.map fun U => U.2.2.size).sum
  /-- The sum of the tangent dimensions of the pieces is at least d. -/
  dim : d ≤ (l.map Triple.tangentDim).sum

/-- A decomposition for the bound d is also one for every smaller bound. -/
theorem RowDecomposition.mono {T : Triple} {d e : ℕ} {l : List Triple}
    (h : RowDecomposition T d l) (hle : e ≤ d) : RowDecomposition T e l :=
  ⟨h.terminal, h.mu, h.nu, h.lam, h.size, hle.trans h.dim⟩

variable {μ ν lam : YoungDiagram}

/-- Apply the induction hypothesis to a disjoint split of the current
fixed point. Injectivity on tangent directions gives the required
inequality even for two singular children. -/
private theorem decompose_split
    (ih : ∀ m < lam.size, ∀ (a b c : YoungDiagram), c.size = m → 0 < c.size →
      c.size = a.size + b.size → ∀ z ∈ zeroLocus ℂ (unionIdeal a b c), XFixedTriple z →
      ∃ l, RowDecomposition (a,b,c) (finrank ℂ (tanAt (unionIdeal a b c) z)) l)
    (hs : lam.size = μ.size + ν.size)
    {a b c a' b' c' : YoungDiagram} {x : TVar a b c → ℂ} {y : TVar a' b' c' → ℂ}
    {z : TVar μ ν lam → ℂ} (hz : z ∈ zeroLocus ℂ (unionIdeal μ ν lam))
    (s : FixedSplit z x y) :
    ∃ l, RowDecomposition (μ,ν,lam) (finrank ℂ (tanAt (unionIdeal μ ν lam) z)) l := by
  obtain ⟨hx, hy, -⟩ := etale_split hs s.hm s.hn s.hl hz s.h₁ s.h₂ s.h₃ s.h₄ s.h₅ s.h₆ s.h₇
  obtain ⟨l, hl⟩ := ih c.size (by rw [s.hl]; exact Nat.lt_add_of_pos_right s.hp₂)
    a b c rfl s.hp₁ s.hs₁ x hx s.hf₁
  obtain ⟨r, hr⟩ := ih c'.size (by rw [s.hl]; exact Nat.lt_add_of_pos_left s.hp₁)
    a' b' c' rfl s.hp₂ s.hs₂ y hy s.hf₂
  refine ⟨l ++ r, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U hU
    exact (List.mem_append.mp hU).elim (hl.terminal U) (hr.terminal U)
  · intro j
    rw [List.map_append, List.sum_append, ← hl.mu, ← hr.mu]
    exact s.cm j
  · intro j
    rw [List.map_append, List.sum_append, ← hl.nu, ← hr.nu]
    exact s.cn j
  · intro j
    rw [List.map_append, List.sum_append, ← hl.lam, ← hr.lam]
    exact s.cl j
  · rw [List.map_append, List.sum_append, ← hl.size, ← hr.size]
    exact s.hl
  · rw [List.map_append, List.sum_append]
    exact (s.finrank_le hz).trans (Nat.add_le_add hl.dim hr.dim)

/-- Let z be a point of the union that is fixed by horizontal scaling, for a
size-matched triple with nonempty output. The rows of the triple can be divided
into terminal triples whose tangent dimensions add to at least the dimension of
the tangent space at z. The proof is by induction on the output size. -/
theorem decompose_fixed (hp : 0 < lam.size) (hs : lam.size = μ.size + ν.size)
    {z : TVar μ ν lam → ℂ} (hz : z ∈ zeroLocus ℂ (unionIdeal μ ν lam)) (hf : XFixedTriple z) :
    ∃ l, RowDecomposition (μ,ν,lam) (finrank ℂ (tanAt (unionIdeal μ ν lam) z)) l := by
  suffices h : ∀ n, ∀ (a b c : YoungDiagram), c.size = n → 0 < c.size →
      c.size = a.size + b.size → ∀ p ∈ zeroLocus ℂ (unionIdeal a b c), XFixedTriple p →
      ∃ l, RowDecomposition (a,b,c) (finrank ℂ (tanAt (unionIdeal a b c) p)) l from
    h _ μ ν lam rfl hp hs z hz hf
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c he hp' hs' p hpz hpf
    subst n
    rcases fixed_decomposition hp' hpz hpf with
      ⟨P, hP, -, ha, hb, hc⟩ | ⟨_, _, _, _, _, _, _, _, s⟩
    · have hon := (move_to_origin hpz hP ha hb hc).1
      have hd := finrank_move_le hP (Move.triple_zero hpz hP ha hb hc)
      by_cases ht : ∀ D : SeparationTest a b c, D.direction ∈ tanAt (unionIdeal a b c) 0
      · refine ⟨[(a,b,c)], ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [List.mem_singleton, forall_eq] using
            (show Triple.terminal (a,b,c) from ⟨hp', hs', hon, ht⟩)
        · simp
        · simp
        · simp
        · simp
        · simpa [Triple.tangentDim] using hd
      obtain ⟨D, hD⟩ := not_forall.mp ht
      obtain ⟨q, hq, hdim, _, _, _, _, _, _, _, _, s⟩ := D.split hp' hs' hon hD
      obtain ⟨l, hl⟩ := decompose_split ih hs' hq s
      exact ⟨l, hl.mono (hd.trans hdim.le)⟩
    · exact decompose_split ih hs' hpz s

/-- The rows of a supported size-matched triple with nonempty output can be
divided into terminal triples whose tangent dimensions add to at least that of
the triple. This is the upper bound for e(T) in (5). -/
theorem decompose_monomial {T : Triple} (hp : 0 < T.2.2.size)
    (hs : T.2.2.size = T.1.size + T.2.1.size) (hon : T.OnU) :
    ∃ l, RowDecomposition T T.tangentDim l := by
  have hz : (0 : T.V → ℂ) ∈ zeroLocus ℂ (unionIdeal T.1 T.2.1 T.2.2) := by
    intro f hf
    rw [aeval_eq_eval, eval_zero]
    exact hon f hf
  exact decompose_fixed hp hs hz (fun _ _ => rfl)

end UnionCorr.KTT
