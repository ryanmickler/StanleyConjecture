import StanleyConj.HoneycombOrthogonal
import StanleyConj.HoneycombDegree

/-!
# The transpose formula for the geometric row relations

The signed incidence matrix of `notes/stanley_8_5/canonical_diagram/canonical_diagram.md`
(6d4d077, §The signed matrix) is the matrix of row observations of the
three column constructions. Their contractions read the row tests on
the opposite chart. Lagrangian orthogonality then identifies the two
annihilators without any choice of independent rows.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram


open WGA KTT
variable {T : Triple} {n a l : ℕ}

/-- The incidence predicate in column coordinates. -/
theorem entry_same (T : Triple) (s : Fin 3) (a l : ℕ) (j i : Fin n) :
    entry ℂ T a l (s,j) (s,i) =
      (if s = 2 then (-1:ℂ) else 1) *
      (if j.val+l < (T.part s).transpose.rowLen i ∧
        j.val < (T.part s).transpose.rowLen (i.val+a) then 1 else 0) := by
  have h₁ : j.val+l < (T.part s).colLen i ↔ i.val < T.d s (j.val+l) :=
    mem_iff_lt_colLen.symm.trans mem_iff_lt_rowLen
  have h₂ : j.val < (T.part s).colLen (i.val+a) ↔ i.val+a < T.d s j :=
    mem_iff_lt_colLen.symm.trans mem_iff_lt_rowLen
  simp only [entry, rowLen_transpose, h₁, h₂, true_and, and_comm]
  split <;> simp

/-- The trace pairing with a tangent on the interchanged chart reads
the border entry on the original chart. -/
theorem column_pair {ρ : YoungDiagram} {j : ℕ}
    (h : ρ.rowLen j - ρ.rowLen (j+l) ≤ a)
    {z : ChartVar ρ → ℂ} (hz : z ∘ Horn.swapVar ρ ∈ tanSpace ρ.transpose) :
    symp ρ.transpose (column ρ.transpose l a j) (z ∘ Horn.swapVar ρ) =
      xRow ρ a l j z := by
  rw [symp_column (by simpa only [colLen_transpose] using h) hz, jump_trace]

/-- Assemble an ambient vector from homogeneous chart tangents. -/
theorem assemble {u : ChartVar T.μ → ℂ} {v : ChartVar T.ν → ℂ}
    {w : ChartVar T.lam → ℂ}
    (hu : u ∈ tanSpace T.μ ⊓ wtPiece (chartWt T.μ) (lowerWt a l))
    (hv : v ∈ tanSpace T.ν ⊓ wtPiece (chartWt T.ν) (lowerWt a l))
    (hw : w ∈ tanSpace T.lam ⊓ wtPiece (chartWt T.lam) (lowerWt a l)) :
    Sum.elim u (Sum.elim v w) ∈ Ambient T a l := by
  refine ⟨mem_vT.mpr ⟨hu.1,hv.1,hw.1⟩, ?_⟩
  rintro (i|i|i) hi
  · exact hu.2 i hi
  · exact hv.2 i hi
  · exact hw.2 i hi

set_option maxHeartbeats 900000 in
/-- A kept row gives an ambient column vector on the dual boundary.
The output block has sign minus in both the lift and the symplectic
form, so its contraction has the same sign as for the two inputs. -/
theorem incidence_column (r : Row n) (hr : Kept T a l r) :
    ∃ v ∈ Ambient T.dual l a,
      (∀ i : Row n, Kept T.dual l a i →
        readRows T.dual n l a v i = entry ℂ T a l r i) ∧
      ∀ z ∈ tangent T, sympL T.dual.μ T.dual.ν T.dual.lam v
        (z ∘ Horn.swapTriple T.μ T.ν T.lam) = readRows T n a l z r := by
  obtain ⟨s,j⟩ := r
  have hz (ρ : YoungDiagram) (w : ChartVar ρ → ℂ) : symp ρ 0 w = 0 := by simp [symp]
  have hc (ρ : YoungDiagram) (h : ρ.rowLen j - ρ.rowLen (j.val+l) ≤ a) :
      column ρ.transpose l a j ∈ tanSpace ρ.transpose ⊓
        wtPiece (chartWt ρ.transpose) (lowerWt l a) :=
    ⟨column_mem (by simpa only [colLen_transpose] using h), column_weight ρ.transpose l a j⟩
  have he (s : Fin 3) (i : Fin n) (hi : Kept T.dual l a (s,i)) :
      entry ℂ T a l (s,j) (s,i) =
        (if s = 2 then (-1:ℂ) else 1) *
          xRow (T.part s).transpose l a i (column (T.part s).transpose l a j) := by
    rw [entry_same, xRow_column]
    simpa only [Kept, Triple.d, Triple.part_dual] using hi
  have ht (z : Vectors T) (hv : z ∈ tangent T) :=
    mem_vT.mp (tanAt_union_le_vT _ _ _ (Horn.tangent_swap hv))
  fin_cases s
  · refine ⟨Sum.elim (column T.μ.transpose l a j) (Sum.elim 0 0), assemble (hc T.μ hr) (Submodule.zero_mem _) (Submodule.zero_mem _), ?_, ?_⟩
    · rintro ⟨t,i⟩ hi
      fin_cases t
      · refine Eq.trans ?_ (he 0 i hi).symm
        change xRow T.μ.transpose l a i (column T.μ.transpose l a j) = _
        rw [if_neg (by decide), one_mul]
        rfl
      · change xRow T.ν.transpose l a i 0 = _
        rw [map_zero]
        simp [entry]
      · change xRow T.lam.transpose l a i 0 = _
        rw [map_zero]
        simp [entry]
    · intro z hv
      change symp T.μ.transpose (column T.μ.transpose l a j) (comp1 z ∘ Horn.swapVar T.μ) +
        symp T.ν.transpose 0 (comp2 z ∘ Horn.swapVar T.ν) -
        symp T.lam.transpose 0 (comp3 z ∘ Horn.swapVar T.lam) = _
      rw [column_pair (z := comp1 z) (ρ := T.μ) (a := a) (l := l) (j := j) hr (ht z hv).1, hz, hz]
      change _ = xRow T.μ a l j (comp1 z)
      simp
  · refine ⟨Sum.elim 0 (Sum.elim (column T.ν.transpose l a j) 0), assemble (Submodule.zero_mem _) (hc T.ν hr) (Submodule.zero_mem _), ?_, ?_⟩
    · rintro ⟨t,i⟩ hi
      fin_cases t
      · change xRow T.μ.transpose l a i 0 = _
        rw [map_zero]
        simp [entry]
      · refine Eq.trans ?_ (he 1 i hi).symm
        change xRow T.ν.transpose l a i (column T.ν.transpose l a j) = _
        rw [if_neg (by decide), one_mul]
        rfl
      · change xRow T.lam.transpose l a i 0 = _
        rw [map_zero]
        simp [entry]
    · intro z hv
      change symp T.μ.transpose 0 (comp1 z ∘ Horn.swapVar T.μ) +
        symp T.ν.transpose (column T.ν.transpose l a j) (comp2 z ∘ Horn.swapVar T.ν) -
        symp T.lam.transpose 0 (comp3 z ∘ Horn.swapVar T.lam) = _
      rw [column_pair (z := comp2 z) (ρ := T.ν) (a := a) (l := l) (j := j) hr (ht z hv).2.1, hz, hz]
      change _ = xRow T.ν a l j (comp2 z)
      simp
  · refine ⟨Sum.elim 0 (Sum.elim 0 ((-1:ℂ) • column T.lam.transpose l a j)), assemble (Submodule.zero_mem _) (Submodule.zero_mem _) (Submodule.smul_mem _ _ (hc T.lam hr)), ?_, ?_⟩
    · rintro ⟨t,i⟩ hi
      fin_cases t
      · change xRow T.μ.transpose l a i 0 = _
        rw [map_zero]
        simp [entry]
      · change xRow T.ν.transpose l a i 0 = _
        rw [map_zero]
        simp [entry]
      · refine Eq.trans ?_ (he 2 i hi).symm
        change xRow T.lam.transpose l a i ((-1:ℂ) • column T.lam.transpose l a j) = _
        rw [map_smul, smul_eq_mul, if_pos rfl]
        rfl
    · intro z hv
      change symp T.μ.transpose 0 (comp1 z ∘ Horn.swapVar T.μ) +
        symp T.ν.transpose 0 (comp2 z ∘ Horn.swapVar T.ν) -
        symp T.lam.transpose ((-1:ℂ) • column T.lam.transpose l a j) (comp3 z ∘ Horn.swapVar T.lam) = _
      rw [symp_smul_left, column_pair (z := comp3 z) (ρ := T.lam) (a := a) (l := l) (j := j) hr (ht z hv).2.2, hz, hz]
      change _ = xRow T.lam a l j (comp3 z)
      simp

/-- Linear combination of the three column constructions. Its row
pairing is the incidence pairing and its contraction is the dot product
with the observed rows of the original tangent. -/
theorem incidence_lift {u : Rows ℂ n} (hu : u ∈ eligible ℂ n T a l) :
    ∃ v ∈ Ambient T.dual l a,
      (∀ w ∈ eligible ℂ n T.dual l a, ∑ i, w i * readRows T.dual n l a v i =
        pairing ℂ T a l u w) ∧
      ∀ z ∈ tangent T, sympL T.dual.μ T.dual.ν T.dual.lam v
        (z ∘ Horn.swapTriple T.μ T.ν T.lam) = ∑ r, u r * readRows T n a l z r := by
  classical
  have h (r : Row n) : ∃ v ∈ Ambient T.dual l a,
      (∀ i : Row n, Kept T.dual l a i →
        readRows T.dual n l a v i = u r * entry ℂ T a l r i) ∧
      ∀ z ∈ tangent T, sympL T.dual.μ T.dual.ν T.dual.lam v
        (z ∘ Horn.swapTriple T.μ T.ν T.lam) = u r * readRows T n a l z r := by
    by_cases hr : Kept T a l r
    · obtain ⟨v,hv,hm,hp⟩ := incidence_column r hr
      refine ⟨u r • v, Submodule.smul_mem _ _ hv, ?_, ?_⟩
      · intro i hi
        rw [map_smul, Pi.smul_apply, smul_eq_mul, hm i hi]
      · intro z hz
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hp z hz]
    · exact ⟨0,Submodule.zero_mem _,by simp [hu _ hr],by simp [hu _ hr]⟩
  choose v hv hm hp using h
  refine ⟨∑ r, v r, Submodule.sum_mem _ (fun r _ => hv r), ?_, ?_⟩
  · intro w hw
    simp only [map_sum, Finset.sum_apply, Finset.mul_sum, pairing, rowForm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : Kept T.dual l a i
    · rw [hm r i hi]
      ring
    · simp [hw i hi]
  · intro z hz
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun r _ => hp r z hz

/-- **The signed matrix rule.** At multiplicity one the geometric
relations are the left annihilator of the transposed geometric relations
inside the kept rows. This holds for every arm and leg independently
of the existence of a honeycomb decomposition. -/
theorem geometric_dual (hc : T.One) (hd : T.dual.One) (fit : T.dual.Fits n)
    (a l : ℕ) :
    geometric n T a l = polar ℂ T a l (geometric n T.dual l a) := by
  ext u
  by_cases hu : u ∈ eligible ℂ n T a l
  · obtain ⟨v,hv,hm,hp⟩ := incidence_lift hu
    have he : u ∈ geometric n T a l ↔ v ∈ tangent T.dual := by
      rw [geometric_all hc hu, tangent_orthogonal hd hv.1]
      constructor
      · intro h w hw
        obtain ⟨z,hz,rfl⟩ := tangent_swap_onto hc hd w hw
        exact (hp z hz).trans (h z hz)
      · intro h z hz
        exact (hp z hz).symm.trans (h _ (Horn.tangent_swap hz))
    rw [he, tangent_iff_tests hd fit hv]
    constructor
    · intro h
      exact ⟨hu,fun w hw => (hm w (geometric_le _ _ _ _ hw)).symm.trans (h w hw)⟩
    · intro h w hw
      exact (hm w (geometric_le _ _ _ _ hw)).trans (h.2 w hw)
  · exact iff_of_false (fun h => hu (geometric_le _ _ _ _ h)) (fun h => hu h.1)

end UnionCorr.StanleySmooth.Honeycomb
end
