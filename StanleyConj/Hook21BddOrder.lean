import StanleyConj.Hook21BddCoordinates

/-!
# The ordered vertices of the hook path

Our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), §3, lists the vertices
from left to right. We list them in reverse order, consistent with
`Path.vertices`, and retain the original node indices. This file proves
that each vertex occurs once and computes the product of edge factors.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Lattice

open Finset

variable {K : Type*} [Field K] {n m : ℕ}

/-- A path through the specified pairs of nodes, starting with the last
row and ending with the first column. The final argument is the number
of gaps between consecutive pairs. -/
def order (n : ℕ) : (m : ℕ) → (Fin (m + 1) → Fin n) → (Fin (m + 1) → Fin n) → List (Vertex n)
  | 0, u, v => [.inl (u 0), .inr (v 0)]
  | k + 1, u, v => .inl (u (Fin.last _)) :: .inr (v (Fin.last _)) ::
      order n k (fun i => u i.castSucc) (fun i => v i.castSucc)

/-- Left and right vertices in the chosen reverse order start with the
last row and column. -/
theorem order_head (u v : Fin (m + 1) → Fin n) :
    ∃ l, order n m u v = .inl (u (Fin.last m)) :: .inr (v (Fin.last m)) :: l := by
  cases m <;> exact ⟨_, rfl⟩

/-- Vertices of the path belong to the images of the row and column lists. -/
theorem mem_order (u v : Fin (m + 1) → Fin n) (i : Vertex n) :
    i ∈ order n m u v ↔ (∃ j, i = .inl (u j)) ∨ ∃ j, i = .inr (v j) := by
  induction m with
  | zero => simp [order, Fin.exists_fin_one]
  | succ m ih =>
    rw [order, List.mem_cons, List.mem_cons, ih]
    simp only [Fin.exists_fin_succ' (n := m + 1)]
    tauto

/-- Injective row and column index lists give a path with no repetitions. -/
theorem nodup_order {u v : Fin (m + 1) → Fin n} (hu : Function.Injective u)
    (hv : Function.Injective v) : (order n m u v).Nodup := by
  induction m with
  | zero => simp [order]
  | succ m ih =>
    rw [order, List.nodup_cons, List.nodup_cons, List.mem_cons, mem_order, mem_order]
    refine ⟨?_, ?_, ih (hu.comp (Fin.castSucc_injective _)) (hv.comp (Fin.castSucc_injective _))⟩
    · simp
      intro j hj
      exact (Fin.castSucc_lt_last j).ne (hu hj).symm
    · simp
      intro j hj
      exact (Fin.castSucc_lt_last j).ne (hv hj).symm

/-- Every edge crosses the two sides of the full path. -/
theorem order_alternates (u v : Fin (m + 1) → Fin n) : Alternates (order n m u v) := by
  induction m with
  | zero => exact ⟨balanced_edge _ _, trivial⟩
  | succ m ih =>
    have h := ih (fun i => u i.castSucc) (fun i => v i.castSucc)
    obtain ⟨l, hl⟩ := order_head (fun i : Fin (m+1) => u i.castSucc)
      (fun i => v i.castSucc)
    rw [hl] at h
    rw [order, hl, Alternates, Alternates]
    refine ⟨balanced_edge _ _, ?_, h⟩
    rw [Opposite, add_comm]
    exact balanced_edge _ _

/-- Reverse path through every node of the physical dictionary. -/
def full (m : ℕ) := order (m + 1) m id id

/-- Every full-path vertex occurs exactly once. -/
theorem full_nodup (m : ℕ) : (full m).Nodup := nodup_order Function.injective_id Function.injective_id

/-- Every node belongs to the full path. -/
theorem mem_full (i : Vertex (m + 1)) : i ∈ full m := by
  rw [full, mem_order]
  cases i <;> simp

/-- Weighted edge factor joining a row to a column. -/
def edge (β : K) (x y : Fin n → K) (i j : Fin n) : K := 1 - β / (x i * y j)

/-- Each adjacent pair of opposite vertices contributes the dictionary
factor at precisely those two indices. -/
theorem edge_eq {x y : Fin n → K} (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0)
    (β : K) (i j : Fin n) :
    1 - β * demandWeight x y (unit (.inl i) + unit (.inr j)) = edge β x y i j := by
  rw [weight_add hx hy, weight_unit, weight_unit, edge, div_eq_mul_inv, mul_inv]
  rfl

/-- In path order the even edges use matching indices. The odd edges
join the preceding row to the next column. -/
theorem edgeProduct_order {x y : Fin n → K} (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0)
    (β : K) (u v : Fin (m + 1) → Fin n) :
    edgeProduct β x y (order n m u v) =
      (∏ i, edge β x y (u i) (v i)) * ∏ i : Fin m, edge β x y (u i.castSucc) (v i.succ) := by
  induction m with
  | zero => simp [order, edgeProduct, edge_eq hx hy]
  | succ m ih =>
    obtain ⟨l, hl⟩ := order_head (fun i : Fin (m+1) => u i.castSucc)
      (fun i => v i.castSucc)
    have h := ih (fun i => u i.castSucc) (fun i => v i.castSucc)
    rw [hl] at h
    rw [order, hl, edgeProduct, edgeProduct, h, edge_eq hx hy, add_comm (unit (.inr _)),
      edge_eq hx hy, Fin.prod_univ_castSucc (f := fun i => edge β x y (u i) (v i)),
      Fin.prod_univ_castSucc
        (f := fun i : Fin (m+1) => edge β x y (u i.castSucc) (v i.succ))]
    simp only [Fin.succ_last, Fin.succ_castSucc]
    ring

/-- `W` in (6) and (7) at the physical nodes, before simplification of
the individual edge characters to monomials in `q,t`. -/
theorem edgeProduct_full {x y : Fin (m+1) → K} (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0)
    (β : K) :
    edgeProduct β x y (full m) =
      (∏ i, edge β x y i i) * ∏ i : Fin m, edge β x y i.castSucc i.succ :=
  edgeProduct_order hx hy β id id

/-- The product of any function of the path demands splits into its row
and column products. -/
theorem read_prod (p : Demands n) (u v : Fin (m + 1) → Fin n) (f : ℤ → K) :
    ((read (order n m u v) p).map f).prod =
      (∏ i, f (p.1 (u i))) * ∏ i, f (p.2 (v i)) := by
  induction m with
  | zero => simp [order, read, coord]
  | succ m ih =>
    rw [order, Fin.prod_univ_castSucc (f := fun i => f (p.1 (u i))),
      Fin.prod_univ_castSucc (f := fun i => f (p.2 (v i)))]
    have h := ih (fun i => u i.castSucc) (fun i => v i.castSucc)
    unfold read at *
    simp only [List.map_cons, List.prod_cons, h]
    simp only [coord, Sum.elim_inl, Sum.elim_inr]
    ring

/-- Convert the interior of a full path with at least two column pairs to
the list recursion of `Path`. Each gap uses the preceding row and the
following column. -/
def interior : (m : ℕ) → Demands (m + 2) → Path
  | 0, p => .pair (p.1 0) (p.2 1)
  | k + 1, p => .snoc (interior k (fun i => p.1 i.castSucc, fun j => p.2 j.castSucc))
      (p.1 (Fin.last _).castSucc) (p.2 (Fin.last _))

/-- The number of pairs of interior vertices is one less than the
number of active columns. -/
theorem pairs_interior (p : Demands (m + 2)) : (interior m p).pairs = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [interior, Path.pairs, ih]

/-- The reverse path reading consists of the right endpoint, the list
of interior demands, and the left endpoint in that order. -/
theorem read_interior_aux (p : Demands n) (u v : Fin (m + 2) → Fin n) :
    read (order n (m + 1) u v) p =
      p.1 (u (Fin.last _)) ::
        ((interior m (p.1 ∘ u, p.2 ∘ v)).vertices ++ [p.2 (v 0)]) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [order]
    change _ :: _ :: read _ _ = _
    rw [ih, interior, Path.vertices]
    rfl

/-- Reading all physical vertices recovers the path with its endpoints. -/
theorem read_full (p : Demands (m + 2)) :
    read (full (m + 1)) p =
      p.1 (Fin.last _) :: ((interior m p).vertices ++ [p.2 0]) :=
  read_interior_aux p id id

/-- Side sums on the lattice compute the sums in the path recursion. -/
theorem sums_order (p : Demands n) (u v : Fin (m + 1) → Fin n) :
    Path.sideSums (read (order n m u v) p) =
      (∑ i, p.1 (u i), ∑ i, p.2 (v i)) := by
  induction m with
  | zero => simp [order, read, Path.sideSums, coord]
  | succ m ih =>
    rw [order, Fin.sum_univ_castSucc (f := fun i => p.1 (u i)),
      Fin.sum_univ_castSucc (f := fun i => p.2 (v i))]
    change Path.sideSums (p.1 _ :: p.2 _ :: read _ _) = _
    rw [Path.sideSums, Path.sideSums, ih]
    simp only [Prod.mk.injEq]
    omega

/-- Deleting the endpoints subtracts the two endpoint coordinates from
their respective side totals. -/
theorem interior_sums (p : Demands (m + 2)) :
    p.1 (Fin.last _) + (interior m p).data.U = ∑ i, p.1 i ∧
    p.2 0 + (interior m p).data.V = ∑ i, p.2 i := by
  have h := sums_order (m := m + 1) p id id
  rw [← full, read_full, Path.full_sides, Prod.mk.injEq] at h
  exact h

/-- The two endpoint coordinates of any balanced demand at total `δ`
are determined by its interior. -/
theorem endpoints (p : Demands (m + 2)) (hp : Balanced p) :
    p.1 (Fin.last _) = (∑ i, p.1 i) - (interior m p).data.U ∧
    p.2 0 = (∑ i, p.1 i) - (interior m p).data.V := by
  have := interior_sums p
  unfold Balanced at hp
  omega

/-- Reading a difference with a constant demand vector subtracts the
same constant at every interior vertex. -/
theorem interior_shift (p : Demands (m + 2)) (j : ℤ) :
    interior m (p - (fun _ => j, fun _ => j)) = Path.shift j (interior m p) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [interior, interior, Path.shift, ← ih]
    rfl

end UnionCorr.Zeta.HookFan.Lattice
