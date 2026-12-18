import StanleyConj.Hook21BddFiber

/-!
# Edge differences on the full demand lattice

For the comparison in §3 of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), one coordinate on each side of the path changes when we
use an edge. We read demands in path order and prove that the lattice
differences are exactly those of `Path.clearEdges`. We also relate the
ordinary shifts to shifts weighted by the physical characters.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan

open Finset

/-- Vertices on the two sides of the full path. We use `inl` for
the `u` side and `inr` for the `v` side. -/
abbrev Vertex (n : ℕ) := Fin n ⊕ Fin n

namespace Lattice

variable {n : ℕ} {K : Type*} [Field K]

/-- The coordinate on the side specified by the vertex. -/
def coord (p : Demands n) : Vertex n → ℤ := Sum.elim p.1 p.2

/-- The unit vector at a single vertex. -/
def unit : Vertex n → Demands n
  | .inl i => (Pi.single i 1, 0)
  | .inr j => (0, Pi.single j 1)

/-- Each of the two vertex types selects a coordinate homomorphism. -/
theorem coord_sub (p q : Demands n) (i : Vertex n) :
    coord (p - q) i = coord p i - coord q i := by cases i <;> rfl

/-- Coordinate of a sum of two demands. -/
theorem coord_add (p q : Demands n) (i : Vertex n) :
    coord (p + q) i = coord p i + coord q i := by cases i <;> rfl

/-- A unit vector affects precisely its own coordinate. -/
theorem coord_unit (i j : Vertex n) : coord (unit i) j = if j = i then 1 else 0 := by
  cases i <;> cases j <;> simp [coord, unit, Pi.single_apply]

/-- Read the demands at the indicated vertices from right to left. -/
def read (l : List (Vertex n)) (p : Demands n) : List ℤ := l.map (coord p)

/-- Reading a list after subtracting a unit outside that list gives the
same demands. -/
theorem read_sub_unit (l : List (Vertex n)) (p : Demands n) (i : Vertex n)
    (hi : i ∉ l) : read l (p - unit i) = read l p := by
  apply List.map_congr_left
  intro j hj
  rw [coord_sub, coord_unit, if_neg (show j ≠ i by rintro rfl; exact hi hj), sub_zero]

/-- Subtracting the first edge affects only the first two demands of a
list with distinct vertices. -/
theorem read_sub_edge {i j : Vertex n} {l : List (Vertex n)}
    (hl : (i :: j :: l).Nodup) (p : Demands n) :
    read (i :: j :: l) (p - (unit i + unit j)) =
      (coord p i - 1) :: (coord p j - 1) :: read l p := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hl
  obtain ⟨⟨hne, hi⟩, hj, _⟩ := hl
  change _ :: _ :: read l _ = _
  rw [← sub_sub, read_sub_unit _ _ _ hj, read_sub_unit _ _ _ hi]
  simp [coord_sub, coord_unit, hne, Ne.symm hne]

/-- Apply one difference for each successive edge in path order. The
unweighted shift factor `β` records the number of edges used. -/
def reduce (β : K) : List (Vertex n) → (Demands n → K) → Demands n → K
  | i :: j :: l, f => reduce β (j :: l) (difference (unit i + unit j) β f)
  | _, f => f

/-- An initial factor invariant under the remaining shifts can be kept
as a parameter in the shorter array. This statement lets us hold a
removed vertex fixed during the recursive calculation. -/
private theorem reduce_read_aux (β : K) (l : List (Vertex n)) (hl : l.Nodup)
    (F : List ℤ → K) (f : Demands n → K) (p : Demands n)
    (hf : ∀ q, (∀ i ∉ l, coord q i = coord p i) → f q = F (read l q)) :
    reduce β l f p = Path.clearEdges β F (read l p) := by
  induction l generalizing F f with
  | nil => exact hf p (by simp)
  | cons i l ih =>
    cases l with
    | nil => exact hf p (by simp)
    | cons j l =>
      rw [reduce]
      change _ = Path.clearEdges β F (coord p i :: read (j :: l) p)
      rw [Path.clearEdges]
      apply ih hl.of_cons (Path.edgeFactor β F (coord p i))
      intro q hq
      have hi := (List.nodup_cons.mp hl).1
      have h₀ := hq i hi
      have hs (u : Vertex n) (hu : u ∉ i :: j :: l) : coord q u = coord p u :=
        hq u (fun h => hu (List.mem_cons_of_mem _ h))
      have ht (u : Vertex n) (hu : u ∉ i :: j :: l) :
          coord (q - (unit i + unit j)) u = coord p u := by
        have := hs u hu
        simp only [List.mem_cons, not_or] at hu
        simp [coord_sub, coord_add, coord_unit, hu.1, hu.2.1, this]
      rw [difference, hf q hs, hf _ ht, read_sub_edge hl]
      simp only [read, List.map_cons, Path.edgeFactor, h₀]

/-- The product of edge differences on the demand lattice agrees with
the edge calculation on a list for every array depending on that list. -/
theorem reduce_read (β : K) (l : List (Vertex n)) (hl : l.Nodup)
    (F : List ℤ → K) (p : Demands n) :
    reduce β l (fun q => F (read l q)) p = Path.clearEdges β F (read l p) :=
  reduce_read_aux β l hl F _ p (fun _ _ => rfl)

/-- Edge differences commute with translating the argument of an array. -/
theorem reduce_translate (β : K) (l : List (Vertex n)) (f : Demands n → K)
    (v p : Demands n) :
    reduce β l (fun q => f (q - v)) p = reduce β l f (p - v) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    cases l with
    | nil => rfl
    | cons j l =>
      rw [reduce, reduce]
      have he : difference (unit i + unit j) β (fun q => f (q - v)) =
          fun q => difference (unit i + unit j) β f (q - v) := by
        funext q
        simp only [difference, sub_right_comm q v]
      rw [he, ih]

/-- The edge operation distributes over arbitrary linear combinations
of two arrays. -/
theorem reduce_linear (β : K) (l : List (Vertex n)) (f g : Demands n → K)
    (a b : K) (p : Demands n) :
    reduce β l (fun q => a * f q + b * g q) p = a * reduce β l f p + b * reduce β l g p := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih =>
    cases l with
    | nil => rfl
    | cons j l =>
      rw [reduce, reduce, reduce]
      have he : difference (unit i + unit j) β (fun q => a * f q + b * g q) =
          fun q => a * difference (unit i + unit j) β f q +
            b * difference (unit i + unit j) β g q := by
        funext q
        unfold difference
        ring
      rw [he, ih]

/-- The physical character at a vertex. Its inverse is the corresponding
factor of the weight of a unit demand. -/
def node (x y : Fin n → K) : Vertex n → K := Sum.elim x y

/-- The character of a sum of demands is the product of their characters. -/
theorem weight_add {x y : Fin n → K} (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (p q : Demands n) :
    demandWeight x y (p + q) = demandWeight x y p * demandWeight x y q := by
  simp only [demandWeight, Prod.fst_add, Prod.snd_add, Pi.add_apply, neg_add,
    zpow_add₀ (hx _), zpow_add₀ (hy _), prod_mul_distrib]
  ring

/-- Unit demand has reciprocal node weight. -/
theorem weight_unit (x y : Fin n → K) (i : Vertex n) :
    demandWeight x y (unit i) = (node x y i)⁻¹ := by
  cases i with
  | inl i =>
    simp only [demandWeight, unit, node, Sum.elim_inl, Pi.zero_apply, neg_zero, zpow_zero,
      prod_const_one, mul_one]
    rw [prod_eq_single i]
    · simp
    · intro j _ h
      simp [Pi.single_eq_of_ne h]
    · simp
  | inr i =>
    simp only [demandWeight, unit, node, Sum.elim_inr, Pi.zero_apply, neg_zero, zpow_zero,
      prod_const_one, one_mul]
    rw [prod_eq_single i]
    · simp
    · intro j _ h
      simp [Pi.single_eq_of_ne h]
    · simp

open Classical in
/-- Take the constant term in the auxiliary variable by keeping equal
totals and include the monomial in all the other variables. -/
def weighted (x y : Fin n → K) (f : Demands n → K) (p : Demands n) : K :=
  if Balanced p then demandWeight x y p * f p else 0

/-- Shifting by a vector with equal side totals preserves the balance test. -/
theorem balanced_sub (p : Demands n) {v : Demands n} (hv : Balanced v) :
    Balanced (p - v) ↔ Balanced p := by
  simp only [Balanced, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sum_sub_distrib] at *
  omega

/-- A binomial shift preserving both totals equally acquires the weight
of its shift vector after including the node monomials. -/
theorem weighted_difference {x y : Fin n → K} (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    {v : Demands n} (hv : Balanced v) (c : K) (f : Demands n → K) :
    weighted x y (difference v c f) = difference v (c * demandWeight x y v) (weighted x y f) := by
  funext p
  have he : demandWeight x y (p - v) * demandWeight x y v = demandWeight x y p := by
    rw [← weight_add hx hy, sub_add_cancel]
  by_cases hp : Balanced p
  · simp only [weighted, difference, if_pos hp, if_pos ((balanced_sub p hv).mpr hp)]
    linear_combination c * f (p - v) * he
  · simp only [weighted, difference, if_neg hp, if_neg (mt (balanced_sub p hv).mp hp)]
    ring

/-- The row-column pair at one edge increases both side totals by one. -/
theorem balanced_edge (i j : Fin n) : Balanced (unit (.inl i) + unit (.inr j)) := by
  simp [Balanced, unit, Pi.single_apply]

/-- Adjacent vertices in an alternating path lie on different sides. -/
def Opposite (i j : Vertex n) : Prop := Balanced (unit i + unit j)

/-- Every successive pair of the list is an edge joining the two sides. -/
def Alternates : List (Vertex n) → Prop
  | i :: j :: l => Opposite i j ∧ Alternates (j :: l)
  | _ => True

/-- The denominator of the edges in the chosen path order. -/
def edgeProduct (β : K) (x y : Fin n → K) : List (Vertex n) → K
  | i :: j :: l => (1 - β * demandWeight x y (unit i + unit j)) * edgeProduct β x y (j :: l)
  | _ => 1

/-- A rational total on a balanced array gives the total after clearing
all edge factors, with the expected multiplication by `W`. -/
theorem total_reduce {x y : Fin n → K} (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (β : K) (l : List (Vertex n)) (hl : Alternates l) {f : Demands n → K} {a : K}
    (h : HasTotal (weighted x y f) a) :
    HasTotal (weighted x y (reduce β l f)) (edgeProduct β x y l * a) := by
  induction l generalizing a f with
  | nil => simpa [edgeProduct, reduce]
  | cons i l ih =>
    cases l with
    | nil => simpa [edgeProduct, reduce]
    | cons j l =>
      rw [Alternates] at hl
      rw [reduce, edgeProduct, mul_comm (1 - _), mul_assoc]
      apply ih hl.2
      rw [weighted_difference hx hy hl.1]
      exact h.diff _ _

end Lattice

end UnionCorr.Zeta.HookFan
