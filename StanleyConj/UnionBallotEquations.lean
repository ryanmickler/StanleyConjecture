import StanleyConj.UnionBallotEuler

/-!
# Polynomial equations for the ballot charts

Each chart integrated in `UnionBallotEuler` is the set of common zeros of
finitely many complex polynomials. It suffices to test nesting and the two shift
conditions on the rows of the reduced echelon matrices, and each test is a
polynomial equation in the entries. See Section 8 of
`notes/skew_flag_lr/reflection.md` (29 December 2026).
-/

noncomputable section
open scoped Classical
open Finset MvPolynomial

namespace ComplexEuler

variable {I : Type}

/-- A function represented by a complex polynomial in the chart coordinates. -/
def Regular (f : (I → ℂ) → ℂ) : Prop :=
  ∃ p : MvPolynomial I ℂ, ∀ c, eval c p = f c

/-- The set `S` is the set of common zeros of finitely many polynomials. -/
def Equations (S : Set (I → ℂ)) : Prop :=
  ∃ E : Finset (MvPolynomial I ℂ), ∀ c, c ∈ S ↔ ∀ p ∈ E, eval c p = 0

/-- Constants are polynomial. -/
theorem regular_const (a : ℂ) : Regular (I := I) (fun _ => a) :=
  ⟨C a,fun _ => eval_C _⟩

/-- Chart projections are polynomial. -/
theorem regular_proj (i : I) : Regular (fun c => c i) :=
  ⟨X i,fun _ => eval_X _⟩

/-- Polynomial functions are closed under addition. -/
theorem Regular.add {f g : (I → ℂ) → ℂ} (hf : Regular f) (hg : Regular g) :
    Regular (fun c => f c + g c) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨r,hr⟩ := hg
  exact ⟨p+r, fun c => by rw [map_add,hp,hr]⟩

/-- Polynomial functions are closed under multiplication. -/
theorem Regular.mul {f g : (I → ℂ) → ℂ} (hf : Regular f) (hg : Regular g) :
    Regular (fun c => f c * g c) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨r,hr⟩ := hg
  exact ⟨p*r, fun c => by rw [map_mul,hp,hr]⟩

/-- Finite sums of polynomial functions are polynomial. -/
theorem regular_sum {J : Type} [Fintype J] {f : (I → ℂ) → J → ℂ}
    (hf : ∀ j, Regular (fun c => f c j)) : Regular (fun c => ∑ j, f c j) := by
  unfold Regular at hf
  choose p hp using hf
  exact ⟨∑ j, p j, fun c => by simp [map_sum,hp]⟩

/-- One polynomial equality gives one equation. -/
theorem equations_eq {f g : (I → ℂ) → ℂ} (hf : Regular f) (hg : Regular g) :
    Equations {c | f c = g c} := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨r,hr⟩ := hg
  exact ⟨{p-r}, fun c => by simp [hp,hr,sub_eq_zero]⟩

/-- Conjunction joins two finite systems. -/
theorem equations_and {P Q : (I → ℂ) → Prop}
    (hp : Equations {c | P c}) (hq : Equations {c | Q c}) :
    Equations {c | P c ∧ Q c} := by
  obtain ⟨s,hs⟩ := hp
  obtain ⟨t,ht⟩ := hq
  exact ⟨s ∪ t, fun c => by simp_all only [Set.mem_ofPred_eq, Finset.forall_mem_union]⟩

/-- Finite intersections combine the corresponding polynomial systems. -/
theorem equations_all {J : Type} [Fintype J] {P : (I → ℂ) → J → Prop}
    (h : ∀ j, Equations {c | P c j}) : Equations {c | ∀ j, P c j} := by
  unfold Equations at h
  choose s hs using h
  refine ⟨univ.biUnion s, ?_⟩
  intro c
  simp only [Set.mem_ofPred_eq] at hs ⊢
  simp [hs]
  exact ⟨fun h p j => h j p, fun h j p => h p j⟩

/-- A condition independent of the coefficients can restrict the index set. -/
theorem equations_if {P : (I → ℂ) → Prop} (b : Prop)
    (h : Equations {c | P c}) : Equations {c | b → P c} := by
  by_cases hb : b
  · simpa [hb] using h
  · exact ⟨∅, fun _ => by simp [hb]⟩

end ComplexEuler

namespace UnionCorr.Horizontal.Ballot
open ComplexEuler
variable {μ ν lam : YoungDiagram} {n : ℕ}

/-- An entry is either a coordinate or the constant zero. -/
theorem entry_regular (j : Fin (n+1)) (p q : BoxIndex μ lam) :
    Regular (fun c => entry c j p q) := by
  by_cases h : p = q
  · simpa [entry,h] using (regular_const (I := Slot μ lam n) 0)
  · simpa [entry,h] using (regular_proj ((j,⟨(p,q),h⟩) : Slot μ lam n))

/-- The images of pivot rows under a shift have polynomial coordinates. -/
theorem moved_regular (d : ℕ × ℕ) (j : Fin (n+1)) (p q : BoxIndex μ lam) :
    Regular (fun c => move d (graphRow c j p) q) := by
  unfold move
  apply regular_sum
  intro r
  by_cases h : r.val + d = q.val
  · simp only [h, ↓reduceIte]
    exact (regular_const _).add (entry_regular _ _ _)
  · simp only [h, ↓reduceIte]
    exact regular_const _

/-- A monomial shift is linear on the skew module. -/
def moveLinear (μ lam : YoungDiagram) (d : ℕ × ℕ) :
    (BoxIndex μ lam → ℂ) →ₗ[ℂ] (BoxIndex μ lam → ℂ) where
  toFun := move d
  map_add' v w := by
    funext q
    unfold move
    rw [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    split <;> simp
  map_smul' a v := by
    funext q
    simp [move,mul_sum,mul_ite]

/-- The shift by zero tests nesting. -/
theorem move_zero (v : BoxIndex μ lam → ℂ) : move (0,0) v = v := by
  funext q
  change move 0 v q = _
  simp [move]

/-- A shift sends stage `j` into stage `k` if and only if it sends the pivot
rows of stage `j` into stage `k`. The hypothesis is that the entries outside the
free slots are zero. -/
theorem test_rows {A : Locus μ ν lam n} {c : Slot μ lam n → ℂ}
    (hc : ∀ s, ¬ FreeSlot A s → c s = 0) (d : ℕ × ℕ) (j k : Fin (n+1)) :
    (∀ v ∈ space A c j, move d v ∈ space A c k) ↔
    ∀ p, Pivot A j p → move d (graphRow c j p) ∈ space A c k := by
  refine ⟨fun h _ hp => h _ (graphRow_mem hc hp), ?_⟩
  intro h v hv
  change moveLinear μ lam d v ∈ _
  rw [← graphRow_sum hc hv, map_sum]
  apply Submodule.sum_mem
  intro p hp
  rw [map_smul]
  exact Submodule.smul_mem _ _ (h p (mem_filter.mp hp).2)

/-- The conditions on the pivot rows form a finite system of polynomial
equations. -/
theorem row_equations (A : Locus μ ν lam n) (d : ℕ × ℕ) (j k : Fin (n+1)) :
    Equations {c | ∀ p, Pivot A j p → move d (graphRow c j p) ∈ space A c k} := by
  apply equations_all
  intro p
  apply equations_if
  change Equations {c | ∀ q, ¬ Pivot A k q → move d (graphRow c j p) q =
    ∑ r, move d (graphRow c j p) r * entry c k r q}
  apply equations_all
  intro q
  apply equations_if
  apply equations_eq (moved_regular _ _ _ _)
  exact regular_sum fun r => (moved_regular _ _ _ r).mul (entry_regular _ r _)

/-- Every chart of the ballot locus is the set of common zeros of finitely many
polynomials in its matrix entries. -/
theorem chart_equations (A : Locus μ ν lam n) : Equations (chart A) := by
  let test (c : Slot μ lam n → ℂ) (d : ℕ × ℕ) (j k : Fin (n+1)) :=
    ∀ p, Pivot A j p → move d (graphRow c j p) ∈ space A c k
  have he : chart A = {c | (∀ s, ¬ FreeSlot A s → c s = 0) ∧
      (∀ j : Fin n, test c (0,0) j.succ j.castSucc) ∧
      (∀ j, test c (0,1) j j) ∧
      (∀ j : Fin n, test c (1,0) j.castSucc j.succ)} := by
    ext c
    simp only [chart, Set.mem_ofPred_eq]
    apply and_congr_right
    intro hc
    simp only [test, ← test_rows hc, move_zero]
    rfl
  rw [he]
  refine equations_and (equations_all fun s =>
    equations_if _ (equations_eq (regular_proj s) (regular_const 0))) ?_
  exact equations_and (equations_all fun _ => row_equations A _ _ _)
    (equations_and (equations_all fun _ => row_equations A _ _ _)
      (equations_all fun _ => row_equations A _ _ _))

end UnionCorr.Horizontal.Ballot
