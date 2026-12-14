import StanleyConj.MacdonaldFlowKernelStateCombination

/-!
# Appending positions and blocks to a word of elementary shifts

The modules `MacdonaldFlowKernel*` prove
`MacdonaldFlow.clearedWordIdentity` in four steps, numbered as in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. Step 2 eliminates the intermediate vertices one
at a time and iterates over the blocks of the word. This module gives
the linear maps that record the state after some blocks and some
positions of the next block, and shows that completing a block with the
block weight appends one elementary shift to the word.

## Notation

Work in ℚ(q,t) with z := t/q, u := t⁻¹, β := q/t and η := 1 − z. Let X
be an alphabet of n source letters. For a shift vector
a : {0, …, n−1} → ℕ the shifted letters are u^(aᵢ) Xᵢ (`nodes`), and
u^a X denotes this alphabet. With yⱼ := u^(aⱼ) Xⱼ, the elementary shift
coefficient (`MacdonaldFlow.shiftCoeff`) of a subset I of {0, …, n−1}
is

    σ_X(a, I) := β^C(|I|,2) ∏_{j ∈ I} ∏_{l ∉ I} (y_l − β yⱼ)/(y_l − yⱼ),

with C(m,2) := m(m − 1)/2. For a list w = (d₁, …, d_ℓ) of degrees, a
terminal function F on shift vectors and a starting vector a, the shift
sum (`MacdonaldFlow.shiftSum`) is

    𝒟_w F(a) := ∑_{I₁, …, I_ℓ} ∏_{k=1}^{ℓ} σ_X(a_{k−1}, I_k) · F(a_ℓ),

summed over subsets I_k of {0, …, n−1} with |I_k| = d_k, where a₀ := a
and a_k := a_{k−1} + 1_{I_k}. It is the expansion of the product of the
Macdonald difference operators of degrees d₁, …, d_ℓ with all shifts
moved to the right. Write (w, d) for the list w followed by d. A state
(a, S) (`RecordState`) consists of the shift vector a after the
completed blocks and the set S of letters still available in the
current block. The alphabet X is *regular* (`Regular`) if for every
shift vector a the letters u^(aᵢ) Xᵢ are pairwise distinct and nonzero.
M_{b,k} is the block transform of `marked` with weight b, and L_{n,d,h}
is the block weight (`MacdonaldFlow.blockWeight`). For an alphabet x, a
function f on finite sets of letters and the residue ρ_S(i) of
`MacdonaldFlowKernelSource`, the action of one active position is

    Δ_x f(S) := (z^|S| − 1) f(S) + ∑_{i ∈ S} η ρ_S(i) f(S ∖ {i})   (`positive`).

For a function f on states, a list w, a weight function b and k ≥ 0, put

    Φ_{w,b,k}(f) := 𝒟_w G(0),   G(a) := M_{b,k}(S ↦ f(a, S))   (`partialMap`),

where M_{b,k} is taken on the letters u^a X and the full set
{0, …, n−1}. It records the earlier blocks w and the first k positions
of the current block.

## Main results

* `MacdonaldFlow.Kernel.partialMap_succ`: appending one position to the
  current block gives the idle term with the same weight plus the active
  term with the weight h ↦ b(h+1).
* `MacdonaldFlow.Kernel.partialMap_complete`: for a regular alphabet,
  completing a block of d positions with the block weight L_{n,d,·}
  gives the shift sum 𝒟_{(w,d)} f(0) of the word w followed by d.

## Sources

The composition of blocks is the subsection “Composing the blocks” of
§2 of the note `bdd_kernel_flows.md`, on the unpushed branch
`codex/bdd-circular-lattice` (commit `fd31fdf`). The Lean outline is
step 2 of `notes/inprogress/macdonald_flow_polytope/lean_formalization.md`,
section “From edges to shifts”.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

variable {ι : Type*} [DecidableEq ι]

/-- The action Δ_x f(S) := (z^|S| − 1) f(S) + ∑_{i ∈ S} η ρ_S(i) f(S ∖ {i}) of
one active vertex on a function f of the available letters S. It is the
active term of `rowValue_active`. -/
def positive (x : ι → QQt) (f : Finset ι → QQt) (S : Finset ι) : QQt :=
  (z ^ S.card - 1) * f S + ∑ i ∈ S, eta * residue z x S i * f (S.erase i)

/-- The transform A_{k+1} with terminal function f equals the transform A_k
with terminal function Δ_x f. The last active position may be applied
first to the terminal function. -/
theorem active_snoc (x : ι → QQt) (f : Finset ι → QQt) (k : ℕ) (S : Finset ι) :
    active x f (k+1) S = active x (positive x f) k S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    conv_lhs => rw [active]
    conv_rhs => rw [active]
    simp only [ih]

/-- Splitting off the last position of a block: M_{w,d+1}(S) with terminal
function f equals M_{w,d}(S) with terminal function f plus M_{w',d}(S)
with terminal function Δ_x f, where w'(h) := w(h+1). If the
last position is idle the weight is unchanged. If it is active the
other positions use w'. -/
theorem marked_snoc (x : ι → QQt) (f : Finset ι → QQt) (w : ℕ → QQt)
    (d : ℕ) (S : Finset ι) :
    marked x f w (d+1) S = marked x f w d S +
      marked x (positive x f) (fun h => w (h+1)) d S := by
  rw [marked, binomial_succ, marked, marked]
  simp only [active_snoc]

/-- The block transform M_{w,k}(S) of `marked` as a ℚ(q,t)-linear function
of its terminal function. -/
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

/-- The shift sum 𝒟_w F(a) as a ℚ(q,t)-linear function of the terminal
function F. -/
def pathMap (X : Fin n → QQt) (w : List ℕ) (a : Fin n → ℕ) :
    ((Fin n → ℕ) → QQt) →ₗ[QQt] QQt where
  toFun f := shiftSum X f w a
  map_add' f g := by
    induction w generalizing a with
    | nil => rfl
    | cons d w ih => simp only [shiftSum, ih, mul_add, sum_add_distrib]
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_mul]
    induction w generalizing a with
    | nil => rfl
    | cons d w ih =>
      simp only [shiftSum, ih, mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Appending a block of degree d to the word: 𝒟_{(w,d)} F(a) = 𝒟_w G(a)
with G(b) := 𝒟_{(d)} F(b). -/
theorem path_snoc (X : Fin n → QQt) (w : List ℕ) (a : Fin n → ℕ)
    (d : ℕ) (f : (Fin n → ℕ) → QQt) :
    shiftSum X f (w ++ [d]) a = shiftSum X (fun b => shiftSum X f [d] b) w a := by
  induction w generalizing a with
  | nil => rfl
  | cons e w ih =>
    rw [List.cons_append, shiftSum]
    conv_rhs => rw [shiftSum]
    exact sum_congr rfl fun I _ => by rw [ih]

/-- A state (a, S) during the elimination of a block. The vector a is the
shift vector after the completed blocks, and S is the set of letters
still available in the current block. -/
abbrev RecordState (n : ℕ) := (Fin n → ℕ) × Finset (Fin n)

/-- The shifted letters u^(aᵢ) Xᵢ after the shift vector a, with u := t⁻¹. -/
def nodes (X : Fin n → QQt) (a : Fin n → ℕ) (i : Fin n) := u ^ a i * X i

/-- The earlier word w followed by the first k positions of the current
block with weight b, as a linear function Φ_{w,b,k} of a function f on
states. Its value is the shift sum 𝒟_w G(0), starting at the zero
vector, of the terminal function G sending a to the block transform
M_{b,k} on the letters u^a X with terminal function S ↦ f(a, S). -/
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

/-- With no position of the current block processed, Φ_{w,b,0}(f) is b(0)
times 𝒟_w F(0) for F(a) := f(a, {0, …, n−1}). -/
theorem partialMap_zero (X : Fin n → QQt) (w : List ℕ) (b : ℕ → QQt)
    (f : RecordState n → QQt) :
    partialMap X w b 0 f = b 0 * shiftSum X (fun a => f (a,univ)) w 0 := by
  change pathMap X w 0 (fun a => marked (nodes X a) (fun S => f (a,S)) b 0 univ) = _
  simp only [marked, binomial, zero_add, range_one, sum_singleton, Nat.choose_zero_right,
    Nat.cast_one, one_mul, active]
  exact map_smul (pathMap X w 0) (b 0) (fun a => f (a,univ))

/-- Appending one position to the current block:

    Φ_{w,b,k+1}(f) = Φ_{w,b,k}(f) + Φ_{w,b′,k}(g),

where b′(h) := b(h+1) and g(a, S) := Δ_{u^a X} f(a, ·)(S). The first term
is the case of an idle position and the second the case of an active
one. -/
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

/-- An alphabet X of n source letters is regular if, for every shift vector
a of natural numbers, the letters u^(aᵢ) Xᵢ are pairwise distinct and
nonzero. This permits the partial fraction expansion at every
intermediate state. The condition concerns only the source letters. The
sink letters may coincide or vanish. The physical source letters are
regular by `regular_Xnode`. -/
structure Regular (X : Fin n → QQt) : Prop where
  /-- For every shift vector a, the shifted letters are pairwise distinct. -/
  inj : ∀ a, Function.Injective (nodes X a)
  /-- For every shift vector a, no shifted letter is zero. -/
  ne : ∀ a i, nodes X a i ≠ 0

/-- Completing a block appends one elementary shift. For a regular alphabet
X, a word w and a degree d,

    Φ_{w, L_{n,d,·}, d}((a, S) ↦ f(a + 1_{Sᶜ})) = 𝒟_{(w,d)} f(0).

At the end of the block, the complement of the available letters is the
selected subset. Its coordinates are advanced by one, and the next block
starts with the full alphabet. The proof applies `marked_shift`. -/
theorem partialMap_complete {X : Fin n → QQt} (hx : Regular X) (w : List ℕ)
    (d : ℕ) (f : (Fin n → ℕ) → QQt) :
    partialMap X w (blockWeight n d) d (fun r => f (advance r.1 r.2ᶜ)) =
      shiftSum X f (w ++ [d]) 0 := by
  rw [path_snoc]
  change shiftSum X (fun a => marked (nodes X a) (fun S => f (advance a Sᶜ))
    (blockWeight n d) d univ) w 0 = _
  congr 1
  funext a
  exact marked_shift X a (hx.inj a) (hx.ne a) d (fun I => f (advance a I))
end MacdonaldFlow.Kernel
