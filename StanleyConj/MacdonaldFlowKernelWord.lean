import StanleyConj.MacdonaldFlowKernelTransfer

/-!
# Appending a vertex to a block of the graph

The last position of an incomplete block acts on the terminal function
of its marked transform. Appending the last position to a complete
block uses the elementary shift of `fd31fdf:notes/bdd_kernel_flows.md`,
§2, (4). The linear maps here allow the computation of earlier blocks
to be applied before any target coefficients are fixed.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

variable {ι : Type*} [DecidableEq ι]

/-- Action of one positive-throughput vertex on the available letters. -/
def positive (x : ι → QQt) (f : Finset ι → QQt) (S : Finset ι) : QQt :=
  (z ^ S.card - 1) * f S + ∑ i ∈ S, eta * residue z x S i * f (S.erase i)

/-- The final vertex may act first on the terminal function. -/
theorem active_snoc (x : ι → QQt) (f : Finset ι → QQt) (k : ℕ) (S : Finset ι) :
    active x f (k+1) S = active x (positive x f) k S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    conv_lhs => rw [active]
    conv_rhs => rw [active]
    simp only [ih]

/-- The two cases for the last vertex use the current weight or its
one-step shift according to the new vertex's activity. -/
theorem marked_snoc (x : ι → QQt) (f : Finset ι → QQt) (w : ℕ → QQt)
    (d : ℕ) (S : Finset ι) :
    marked x f w (d+1) S = marked x f w d S +
      marked x (positive x f) (fun h => w (h+1)) d S := by
  rw [marked, binomial_succ, marked, marked]
  simp only [active_snoc]

/-- The contribution of the earlier vertices is linear in the final
function on subalphabets. -/
def markedMap (x : ι → QQt) (w : ℕ → QQt) (k : ℕ) (S : Finset ι) :
    (Finset ι → QQt) →ₗ[QQt] QQt where
  toFun f := marked x f w k S
  map_add' f g := by
    have hh (d : ℕ) (I : Finset ι) : active x (f+g) d I = active x f d I + active x g d I := by
      induction d generalizing I with
      | zero => rfl
      | succ d ih =>
        simp only [active, ih, mul_add, sum_add_distrib]
        ring
    simp only [marked, binomial, hh, mul_add, sum_add_distrib]
  map_smul' c f := by
    have hh (d : ℕ) (I : Finset ι) : active x (c • f) d I = c * active x f d I := by
      induction d generalizing I with
      | zero => rfl
      | succ d ih =>
        simp only [active, ih, mul_add, mul_sum]
        rw [mul_left_comm _ c]
        congr 1
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    simp only [marked, binomial, hh, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

variable {n : ℕ}

/-- A difference word is linear in its terminal function. -/
def pathMap (X : Fin n → QQt) (w : List ℕ) (a : Fin n → ℕ) :
    ((Fin n → ℕ) → QQt) →ₗ[QQt] QQt where
  toFun f := pathSum X f w a
  map_add' f g := by
    induction w generalizing a with
    | nil => rfl
    | cons d w ih => simp only [pathSum, ih, mul_add, sum_add_distrib]
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_mul]
    induction w generalizing a with
    | nil => rfl
    | cons d w ih =>
      simp only [pathSum, ih, mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Adding a final block applies its one-step operator to the terminal
function. -/
theorem path_snoc (X : Fin n → QQt) (w : List ℕ) (a : Fin n → ℕ)
    (d : ℕ) (f : (Fin n → ℕ) → QQt) :
    pathSum X f (w ++ [d]) a = pathSum X (fun b => pathSum X f [d] b) w a := by
  induction w generalizing a with
  | nil => rfl
  | cons e w ih =>
    rw [List.cons_append, pathSum]
    conv_rhs => rw [pathSum]
    exact sum_congr rfl fun I _ => by rw [ih]

/-- The state at a partially processed block consists of the earlier
shift vector and the set of current letters still available. -/
abbrev RecordState (n : ℕ) := (Fin n → ℕ) × Finset (Fin n)

/-- The nodes after applying the earlier shift vector. -/
def nodes (X : Fin n → QQt) (a : Fin n → ℕ) (i : Fin n) := u ^ a i * X i

/-- Compose the earlier word with the marked positions in the current
block, retaining both parts of the state for the terminal function. -/
def partialMap (X : Fin n → QQt) (w : List ℕ) (b : ℕ → QQt) (k : ℕ) :
    (RecordState n → QQt) →ₗ[QQt] QQt where
  toFun f := pathMap X w 0 (fun a => markedMap (nodes X a) b k univ (fun S => f (a,S)))
  map_add' f g := by
    change pathMap X w 0 (fun a => markedMap (nodes X a) b k univ
      ((fun S => f (a,S)) + (fun S => g (a,S)))) = _
    simp only [map_add]
    exact map_add (pathMap X w 0) _ _
  map_smul' c f := by
    change pathMap X w 0 (fun a => markedMap (nodes X a) b k univ
      (c • (fun S => f (a,S)))) = _
    simp only [map_smul, RingHom.id_apply]
    exact map_smul (pathMap X w 0) _ _

/-- The zero-length prefix contributes just its block weight at zero,
with all letters available. -/
theorem partialMap_zero (X : Fin n → QQt) (w : List ℕ) (b : ℕ → QQt)
    (f : RecordState n → QQt) :
    partialMap X w b 0 f = b 0 * pathSum X (fun a => f (a,univ)) w 0 := by
  change pathMap X w 0 (fun a => marked (nodes X a) (fun S => f (a,S)) b 0 univ) = _
  simp only [marked, binomial, zero_add, range_one, sum_singleton, Nat.choose_zero_right,
    Nat.cast_one, one_mul, active]
  exact map_smul (pathMap X w 0) (b 0) (fun a => f (a,univ))

/-- Appending the last vertex separates its idle and positive summands.
A positive vertex changes the weight used for the earlier vertices. -/
theorem partialMap_succ (X : Fin n → QQt) (w : List ℕ) (b : ℕ → QQt)
    (k : ℕ) (f : RecordState n → QQt) :
    partialMap X w b (k+1) f = partialMap X w b k f +
      partialMap X w (fun h => b (h+1)) k
        (fun r => positive (nodes X r.1) (fun S => f (r.1,S)) r.2) := by
  change pathMap X w 0 (fun a => marked (nodes X a) (fun S => f (a,S)) b (k+1) univ) = _
  simp only [marked_snoc]
  exact map_add (pathMap X w 0)
    (fun a => marked (nodes X a) (fun S => f (a,S)) b k univ)
    (fun a => marked (nodes X a) (positive (nodes X a) (fun S => f (a,S))) (fun h => b (h+1)) k univ)

/-- A source alphabet X is regular if, for every vector a of nonnegative
shifts, the letters u^(aᵢ) Xᵢ are nonzero and pairwise distinct.
This condition permits the residue computation at every intermediate
state. It concerns only the sources. The sink letters may coincide
or vanish. The physical sources satisfy it by `regular_Xnode`. -/
structure Regular (X : Fin n → QQt) : Prop where
  /-- Distinct letters stay distinct. -/
  inj : ∀ a, Function.Injective (nodes X a)
  /-- No shifted letter vanishes. -/
  ne : ∀ a i, nodes X a i ≠ 0

/-- For a regular alphabet, completing a block of d positions with
`blockWeight n d` appends a degree-d shift to the word already
processed. At the end of a block the complement of the available
letters is the selected subset. Advance those coordinates once,
then begin the next block with the full alphabet. -/
theorem partialMap_complete {X : Fin n → QQt} (hx : Regular X) (w : List ℕ)
    (d : ℕ) (f : (Fin n → ℕ) → QQt) :
    partialMap X w (blockWeight n d) d (fun r => f (advance r.1 r.2ᶜ)) =
      pathSum X f (w ++ [d]) 0 := by
  rw [path_snoc]
  change pathSum X (fun a => marked (nodes X a) (fun S => f (advance a Sᶜ))
    (blockWeight n d) d univ) w 0 = _
  congr 1
  funext a
  exact marked_shift X a (hx.inj a) (hx.ne a) d (fun I => f (advance a I))
end MacdonaldFlow.Kernel
