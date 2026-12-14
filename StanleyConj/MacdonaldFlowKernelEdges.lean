import StanleyConj.MacdonaldFlowKernelWord

/-!
# The series of the universal forward graph

Attach an ordinary generating series to each edge in the table
of `fd31fdf:notes/bdd_kernel_flows.md`, §1. Mark the edges leaving
an original source with its letter. Each coefficient then includes
the corresponding contribution to the source monomial. Sink degrees
are prescribed separately.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open PowerSeries Classical

variable {n R s : ℕ}

/-- The targets are the intermediate vertices followed by the sinks. -/
abbrev Target (n R : ℕ) := Fin R ⊕ Fin n

/-- Original sources require no conservation equation. -/
def origin : Forward n R s → Option (Target n R)
  | .inl _ | .inr (.inr (.inr _)) => none
  | .inr (.inl (j,_)) => some (.inl j)
  | .inr (.inr (.inl (p,_))) => some (.inl p.val.1)

/-- Target of an edge in the forward graph. -/
def target : Forward n R s → Target n R
  | .inl (_,j) => .inl j
  | .inr (.inl (_,i)) => .inr i
  | .inr (.inr (.inl (p,_))) => .inl p.val.2
  | .inr (.inr (.inr (_,i,_))) => .inr i

/-- Edges included after the first k intermediate positions. -/
def initial (k : ℕ) : Finset (Forward n R s) :=
  univ.filter fun e => ∀ j, origin e = some (.inl j) → j.val < k

/-- All outgoing edges of a single intermediate vertex. -/
def row (a : Fin R) : Finset (Forward n R s) :=
  univ.filter fun e => origin e = some (.inl a)

/-- Binary clearing factor for a direct edge. -/
def binomSeries (x : QQt) : PowerSeries QQt := 1 - C x * X

/-- The source letter on a boundary or direct edge. An edge that
starts at an intermediate vertex has no source letter. -/
def letter (x : Fin n → QQt) : Forward n R s → QQt
  | .inl (j,_) | .inr (.inr (.inr (j,_,_))) => x j
  | _ => 1

/-- The series of a single edge. Unit series forbid positive flow,
and the direct linear factors impose capacity one. -/
def edgeSeries (κ : YoungDiagram) (x : Fin n → QQt) : Forward n R s → PowerSeries QQt
  | .inl (j,_) => omegaSeries z (x j)
  | .inr (.inl _) => omegaSeries z 1
  | .inr (.inr (.inl (_,false))) => omegaSeries z⁻¹ z
  | .inr (.inr (.inl (p,true))) =>
      if sameBlock κ p.val.1 p.val.2 then 1 else omegaSeries z u
  | .inr (.inr (.inr (j,_,a))) => binomSeries (u ^ a.val * x j)

/-- Direct labels are either unused or selected once. -/
theorem binom_coeff (x : QQt) (k : ℕ) :
    coeff k (binomSeries x) = if k = 0 then 1 else if k = 1 then -x else 0 := by
  rw [binomSeries, map_sub, coeff_one, coeff_C_mul, coeff_X]
  split_ifs <;> first | omega | ring

/-- The edge table, including the source monomial. A direct edge of
flow greater than one is excluded by the series. -/
theorem edgeSeries_coeff (κ : YoungDiagram) (x : Fin n → QQt) (e : Forward n R s) (k : ℕ) :
    coeff k (edgeSeries κ x e) =
      if ∀ j i a, e = direct j i a → k ≤ 1 then
        edgeWeight κ e (k:ℤ) * (letter x e)^k else 0 := by
  rcases e with ⟨j,b⟩ | ⟨b,i⟩ | ⟨p, j⟩ | ⟨j,i,a⟩
  · simp [edgeSeries, omega_coeff, letter, direct, edgeWeight, eta]
  · simp [edgeSeries, omega_coeff, letter, direct, edgeWeight, eta]
  · cases j
    · simp [edgeSeries, omega_coeff, letter, direct, edgeWeight]
      cases k with
      | zero => simp
      | succ k =>
        simp [pow_succ,eta]
        field_simp [z_ne]
        ring
    · cases k <;> by_cases h : sameBlock κ p.val.1 p.val.2 <;>
        simp [edgeSeries, h, omega_coeff, letter, direct, edgeWeight, eta, coeff_one] <;> omega
  · simp only [edgeSeries, binom_coeff, letter, direct, edgeWeight, Int.natCast_eq_zero]
    have ht : (∀ j' i' a', (j,i,a) = (j',i',a') → k ≤ 1) ↔ k ≤ 1 :=
      ⟨fun h => h j i a rfl,fun h _ _ _ _ => h⟩
    simp only [Sum.inr.injEq, ht]
    rcases k with _|⟨_|k⟩ <;> simp

/-- Every unused edge has weight one. -/
theorem edgeSeries_zero (κ : YoungDiagram) (x : Fin n → QQt) (e : Forward n R s) :
    coeff 0 (edgeSeries κ x e) = 1 := by simp [edgeSeries_coeff,edgeWeight]

/-- A row is disjoint from the edges already processed. -/
theorem initial_disjoint (a : Fin R) :
    Disjoint (initial a.val : Finset (Forward n R s)) (row a) := by
  exact disjoint_left.mpr fun _ he hh => lt_irrefl a.val
    ((mem_filter.mp he).2 a (mem_filter.mp hh).2)

/-- Adding one vertex adds exactly its outgoing row. -/
theorem initial_succ (a : Fin R) :
    (initial (a.val+1) : Finset (Forward n R s)) = initial a.val ∪ row a := by
  ext e
  simp only [initial, row, mem_filter, mem_union, mem_univ, true_and]
  constructor
  · intro he
    by_cases hh : origin e = some (.inl a)
    · exact Or.inr hh
    left
    intro j hj
    have hn : j.val ≠ a.val := fun h => hh (by rwa [Fin.ext h] at hj)
    have := he j hj
    omega
  · rintro (hh|hh) j hj
    · exact (hh j hj).trans (Nat.lt_succ_self _)
    · obtain rfl := Sum.inl.inj (Option.some.inj (hh.symm.trans hj))
      exact Nat.lt_succ_self _

/-- Every new edge targets a sink or a strictly later intermediate
vertex, where no outgoing edge has been included yet. -/
theorem row_later (a : Fin R) (e : Forward n R s) (he : e ∈ row a)
    (j : Forward n R s) (hj : j ∈ initial a.val ∪ row a) : origin j ≠ some (target e) := by
  rw [← initial_succ] at hj
  have hh := (mem_filter.mp hj).2
  have hp := (mem_filter.mp he).2
  rcases e with e | e | ⟨p,b⟩ | e
  · cases hp
  · rcases j with j | j | j | j <;> simp [origin,target]
  · have ha : p.val.1 = a := Sum.inl.inj (Option.some.inj hp)
    intro hn
    have ht := hh p.val.2 hn
    have hk : p.val.1.val < p.val.2.val := p.property
    rw [ha] at hk
    omega
  · cases hp

/-- For a demand supported strictly after a processed vertex, all
its earlier intermediate demands are zero. -/
def PastZero (k : ℕ) (d : Target n R → ℕ) : Prop :=
  ∀ j : Fin R, j.val < k → d (.inl j) = 0

/-- Before adding row a the earlier positions have zero demand. -/
theorem PastZero.earlier {a : Fin R} {d : Target n R → ℕ} (hd : PastZero (a.val+1) d)
    (b : Forward n R s → ℕ) : PastZero a.val (earlier target (.inl a) d b) := by
  intro j hj
  have hn : j ≠ a := Fin.ne_of_val_ne hj.ne
  simp [MacdonaldFlow.Kernel.earlier, hd j (Nat.lt_succ_of_lt hj), hn]
end MacdonaldFlow.Kernel
