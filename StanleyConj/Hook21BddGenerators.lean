import StanleyConj.Hook21BddFeasible

/-!
# The full demand vectors of the hook labels

The table in our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), §4, records
the projections to the interior. We keep both endpoint coordinates.
The first cost counts the number of edges, with the pivot costing
`m`. Subtracting the common total from this cost gives the second cost.
Every nonnegative integral combination satisfies the two lower bounds.
-/

namespace UnionCorr.Zeta.HookFan.Lattice

open Finset

variable {n m : ℕ}

/-- A directed edge gives one demand at each of its two endpoints. -/
def pairVec (i j : Vertex n) : Demands n := unit i + unit j

/-- The even edge at a column. -/
def evenVec (i : Fin n) : Demands n := pairVec (.inl i) (.inr i)

/-- The odd edge crossing a gap. -/
def oddVec (i : Fin m) : Demands (m + 1) := pairVec (.inr i.succ) (.inl i.castSucc)

/-- A square position decreases one row demand and one column demand. -/
def squareVec (i j : Fin n) : Demands n := -pairVec (.inl i) (.inr j)

/-- The full displacement of a label. The corner is replaced by the pivot,
which increases every demand, including both endpoint demands. -/
def vector : Index m → Demands (m + 1)
  | .inl ij => if ij = corner m then uniform (m + 1) 1 else squareVec ij.1 ij.2
  | .inr (.inl i) => evenVec i
  | .inr (.inr i) => oddVec i

/-- The number of powers of `β` in a generator. -/
def cost : Index m → ℤ
  | .inl ij => if ij = corner m then m else 0
  | .inr _ => 1

/-- A nonnegative integral representation with the given demands and
first cost. The second cost then equals `t - total p`. -/
def Represents (m : ℕ) (p : Demands (m + 1)) (t : ℤ) : Prop :=
  ∃ k : Index m → ℕ, (∑ i, k i • vector i) = p ∧ (∑ i, (k i : ℤ) * cost i) = t

/-- A relation holds on consecutive nodes of the reverse path exactly
when it holds on all matching pairs and all consecutive gaps. -/
theorem order_chain_iff (R : Vertex n → Vertex n → Prop) (u v : Fin (m + 1) → Fin n) :
    (order n m u v).IsChain R ↔ (∀ i, R (.inl (u i)) (.inr (v i))) ∧
      ∀ i : Fin m, R (.inr (v i.succ)) (.inl (u i.castSucc)) := by
  induction m with
  | zero => simp [order, Fin.forall_fin_one]
  | succ m ih =>
    obtain ⟨l, hl⟩ := order_head (fun i : Fin (m+1) => u i.castSucc)
      (fun i => v i.castSucc)
    have h := ih (fun i => u i.castSucc) (fun i => v i.castSucc)
    rw [hl] at h
    rw [order, hl, List.isChain_cons_cons, List.isChain_cons_cons, h]
    conv_rhs =>
      lhs
      rw [Fin.forall_fin_succ']
    conv_rhs =>
      rhs
      rw [Fin.forall_fin_succ']
    simp only [Fin.succ_castSucc, Fin.succ_last]
    tauto

/-- Each edge has full independent maximum one, since its two demands
are adjacent in the path order. -/
theorem edge_heights (m : ℕ) :
    (∀ i : Fin (m + 1), height (evenVec i) = 1) ∧
      ∀ j : Fin m, height (oddVec j) = 1 := by
  have he : (full m).IsChain (fun i j => height (pairVec i j) = 1) := by
    have h := Path.edge_height (full m) (full_nodup m)
    have eq (i j : Vertex (m + 1)) : coord (pairVec i j) = Path.incident (i,j) := by
      funext k
      rw [pairVec, coord_add, coord_unit, coord_unit]
      rfl
    simp only [height, read, eq]
    exact h
  exact (order_chain_iff _ id id).mp he

/-- The pivot alone fits the feasibility criterion with one pivot copy
and zero residual charges. -/
theorem feasible_pivot (m : ℕ) : Feasible m (uniform (m + 1) 1) m := by
  refine ⟨balanced_uniform _ _, 1, ?_⟩
  have hz : height (0 : Demands (m + 1)) = 0 := height_nonpos (by rintro (i|j) <;> exact le_rfl)
  simp only [Nat.cast_one, sub_self, hz, mul_one, le_refl]

/-- Every generator has a feasible full demand vector at its stated cost. -/
theorem feasible_vector (i : Index m) : Feasible m (vector i) (cost i) := by
  rcases i with ij | i | j
  · simp only [vector, cost]
    split
    · exact feasible_pivot m
    · apply feasible_direct (balanced_neg (balanced_edge _ _))
      apply le_of_eq
      refine height_nonpos ?_
      rintro (a | a) <;> simp [coord, unit, Pi.single_apply] <;>
        split <;> omega
  · exact feasible_direct (balanced_edge _ _) ((edge_heights m).1 i).le
  · have h : Balanced (oddVec j) := by
      rw [oddVec, pairVec, add_comm (unit _)]
      exact balanced_edge _ _
    exact feasible_direct h ((edge_heights m).2 j).le

/-- Feasibility is closed under all nonnegative integer combinations. -/
theorem feasible_sum (k : Index m → ℕ) (s : Finset (Index m)) :
    Feasible m (∑ i ∈ s, k i • vector i) (∑ i ∈ s, (k i : ℤ) * cost i) := by
  have hz : Feasible m 0 0 :=
    feasible_direct (by simp [Balanced]) (height_nonpos (by rintro (i | i) <;> exact le_rfl)).le
  have hs (i : Index m) (a : ℕ) : Feasible m (a • vector i) (a * cost i) := by
    induction a with
    | zero => simpa using hz
    | succ a ih =>
      rw [succ_nsmul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact ih.add (feasible_vector i)
  induction s using Finset.induction_on with
  | empty => simpa using hz
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (hs i _).add ih

/-- Every integral representation satisfies the independent-maximum
bound after removing the designated pivot copies. -/
theorem Represents.feasible {p : Demands (m + 1)} {t : ℤ} (h : Represents m p t) :
    Feasible m p t := by
  obtain ⟨k, rfl, rfl⟩ := h
  exact feasible_sum k univ

/-- The empty combination represents zero. -/
theorem represents_zero (m : ℕ) : Represents m 0 0 := ⟨fun _ => 0, by simp, by simp⟩

/-- A generator is represented by its own unit coefficient. -/
theorem represents_single (i : Index m) : Represents m (vector i) (cost i) := by
  refine ⟨Pi.single i 1, ?_, ?_⟩ <;> simp [Pi.single_apply, ite_smul]

/-- Addition of representations adds the full demands and the first costs. -/
theorem Represents.add {p q : Demands (m + 1)} {a b : ℤ}
    (h : Represents m p a) (k : Represents m q b) : Represents m (p + q) (a + b) := by
  obtain ⟨f, rfl, rfl⟩ := h
  obtain ⟨g, rfl, rfl⟩ := k
  exact ⟨f + g, by simp [add_smul, sum_add_distrib], by simp [add_mul, sum_add_distrib]⟩

/-- Every adjacent edge is represented by an actual edge label. -/
theorem full_represents (m : ℕ) :
    (full m).IsChain (fun i j => Represents m (pairVec i j) 1) :=
  (order_chain_iff _ id id).mpr
    ⟨fun i => represents_single (.inr (.inl i)), fun j => represents_single (.inr (.inr j))⟩

end UnionCorr.Zeta.HookFan.Lattice
