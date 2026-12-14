import StanleyConj.Hook21FlowPairing
import StanleyConj.Hook21FlowWall

/-!
# Mickler's normalized lattice wall and active pivot completion

**Source.** Mickler, *Macdonald Littlewood–Richardson coefficients via
congruences*, unpublished manuscript `hidden_structure_2/wall_factorization.tex`,
version of 5 September 2026 (Git blob `01e14a87271fab179fea2e302f5acce9b64ee76a`,
commit `340f07f6`), `prop:dictionary`, `def:etaB`, `thm:gwallsub`, `eq:UnvsUall`
and `eq:stanleydef`.

**Notation.** We use the notation of `Hook21FlowWall`: the lattice monomials
M_e = Z_i X_j, the variables x_e = η M_e / (1 − M_e), Δ = ∏_e (1 − M_e) (the all-upper
lattice product), the double star W_b with its window W_b ∖ {b}, the weight Σₙ, the
lattice factor 𝔤ₙ and the bounded sum with a weight. The variables x_e are called
Mészáros variables after Mickler's draft *One decomposition and two kernels*
(`hidden_structure_2/two_kernels.tex`, August 2026); the September manuscript calls
them the variables x_e (`def:kernel`). For a parameter B, Mickler's upper and lower
hooks of a lattice monomial M are 1 − M and 1 − B M, and η := 1 − B (`def:etaB`).

In the first two results B is an arbitrary field element. From `pivot` on,
B := t/q (`MacdonaldFlow.z`), β := q/t (`MacdonaldFlow.beta`) and η := 1 − t/q
(`MacdonaldFlow.eta`). This module takes the hook (2,1^k) as the first input μ and
ν as the second input; the project's main convention takes ν = (2,1^k). For ν ⊆ λ
with |λ| = |ν| + k + 2, T = (μ, ν; λ), n is the number of growing columns of λ/ν, E₁
is the endpoint factor and G_T := ⟨J_μ J_ν, J_λ⟩_{q,t} is the integral Macdonald
pairing. The pivot monomial is M_p := q² t^k (`pivot`),
H_k := (q − 1) ∏_{i=1}^{k} (tⁱ − 1) (`hookScalar`), and the weight of the two
first-column words is

  F_{k,n}(h) := H_k ((q t^{k+1} − 1) β^{n−1} Σₙ(h) − (t^{k+2} − 1) [h = 0])

(`hookCoefficient`). The second term is the column correction.

**Results.** The manuscript leaves the proof of `thm:gwallsub` as TODO, with computer
checks for n = 3, …, 6 (`rem:gwallchecks`); the proof here is ours and uses the
cleared face sum of `Hook21FlowWall`. The comparison with the active pivot completion
uses the all-upper product Δ in place of Mickler's reference hook product 𝖴ₙ
(`def:Un`). `Hook21FlowMixed` converts it with the unit of `eq:UnvsUall`. These are
identities of lattice factors. The physical Stanley diagram also involves the
exterior factor, the observer factor and the residual unit, which this module does
not identify.
-/

noncomputable section
open Finset SymFun UnionCorr UnionCorr.Windowing Hook21
namespace MacdonaldFlow.Hook
variable {K : Type} [Field K] {n k : ℕ} {ν lam : YoungDiagram}

/-- Mickler, `def:etaB`. For any B and any box e with 1 − M_e ≠ 0, the variable x_e
at η = 1 − B satisfies 1 + x_e = (1 − B M_e)/(1 − M_e): one plus x_e is the lower hook
divided by the upper hook. -/
theorem mickler2026_meszaros_hook_ratio (B : K) (M : Box n → K) (e : Box n)
    (h : 1 - M e ≠ 0) :
    1 + meszaros (1-B) M e = (1 - B * M e) / (1 - M e) := by
  rw [meszaros]
  field_simp
  ring

/-- Mickler, `thm:gwallsub`. Let B be arbitrary, η := 1 − B and M_b = 1. Then the
bounded sum with weight Σₙ is

  ∏_{e ∈ W_b} (1 − B M_e) · ∏_{e ∉ W_b} (1 − M_e),

with lower hooks on the double star of b and upper hooks elsewhere. For η ≠ 0 the
bounded sum with weight Σₙ equals Δ · 𝔤ₙ off the walls (`Triangulation.bounded_sigma`),
so the left side is the cleared lattice factor that the manuscript evaluates at
M_b = 1. No other upper hook needs to be nonzero. Since 1 − B M_b = η, this is the
formula of `sigma_wall`. The manuscript leaves the proof as TODO, with computer
checks for n = 3, …, 6 (`rem:gwallchecks`); the proof here is ours. -/
theorem mickler2026_lattice_wall_factorization (B : K) {X Z : Fin n → K}
    {b : Box n} (hb : node X Z b = 1) :
    bounded (sigma n (1-B)) X Z =
      (∏ e ∈ insert b (arms b), (1 - B * node X Z e)) * outside b (node X Z) := by
  rw [sigma_wall _ hb,prod_insert (show b ∉ arms b by simp [arms]),hb,mul_one,sub_sub_cancel]

/-- The pivot monomial M_p := q² t^k of the hook (2,1^k) of size k + 2. -/
def pivot (k : ℕ) : QQt := macQ^2 * macT^k

/-- Mickler, `prop:dictionary`, in cleared form. Let ν ⊆ λ and |λ| = |ν| + k + 2, and
let M_ii = Z_i X_i at the physical nodes of the n growing columns. Then, with B = t/q
and M_p = q² t^k,

  B² M_p = Bⁿ ∏_i M_ii.

Mickler states M_p = B^{n−2} ∏_i M_ii; multiplying by B² avoids a negative power of
B when n = 1. Each product B M_ii is t raised to the height of the i-th growing
column, and the heights sum to k + 2. This deduction for arbitrary column heights
is ours. -/
theorem pivot_dictionary (hs : (hook21 k).size + ν.size = lam.size) (hle : ν ≤ lam) :
    z^2 * pivot k = z^(growingColumns ν lam) *
      ∏ i, node (Xnode ν lam) (Znode ν lam) (i,i) := by
  have hh (i : Fin (growingColumns ν lam)) :
      z * node (Xnode ν lam) (Znode ν lam) (i,i) = macT ^ height ν lam i := by
    have h := colLen_mono hle (column ν lam i)
    have he : lam.colLen (column ν lam i) = height ν lam i + ν.colLen (column ν lam i) :=
      (Nat.sub_add_cancel h).symm
    simp only [z,node,Xnode,Znode,he,pow_add,pow_one]
    field_simp [macT_ne_zero,macQ_ne_zero]
  have he : ∑ i, height ν lam i = k+2 := by
    rw [Cone.Character.sum_height hle]
    rw [hook21_size_eq] at hs
    omega
  have h := prod_congr (s₁ := univ) rfl (fun i _ => hh i)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,Finset.prod_pow_eq_pow_sum,he] at h
  rw [h,z,pivot,pow_add]
  field_simp [macQ_ne_zero]

/-- Mickler's active pivot completion, `eq:stanleydef`:

  A_n(B, U, g, p) := −U · (g (1 − B p) + Bⁿ (1 − p) − (Bⁿ + B^{n−1}) (1 − B p)).

Mickler writes it as G^act_{*,C} with C = n − 1 and takes U = 𝖴ₙ (the mixed lattice
product of `Hook21FlowMixed`), g = 𝔤ₙ and p = M_p, so that 1 − B p and 1 − p are the
lower and upper hooks of the pivot. Here U, g and p are arbitrary. -/
def mickler2026_active_pivot_completion (n : ℕ) (B U g p : K) : K :=
  -U * (g * (1-B*p) + B^n * (1-p) - (B^n + B^(n-1)) * (1-B*p))

/-- For n > 0 the last two terms of the active pivot completion combine into one:

  A_n(B, U, g, p) = U · ((B p − 1) g − B^{n−1} (B² p − 1)).

For B = t/q and p = M_p, B² p − 1 = t^{k+2} − 1 is the factor of the column
correction. -/
theorem pivot_completion_eq (hn : 0 < n) (B U g p : K) :
    mickler2026_active_pivot_completion n B U g p =
      U * ((B*p-1) * g - B^(n-1) * (B^2*p-1)) := by
  have h : B^n = B^(n-1)*B := by rw [← pow_succ,Nat.sub_add_cancel hn]
  rw [mickler2026_active_pivot_completion,h]
  ring

/-- Let n > 0 and let X, Z be arbitrary node values with 1 − M_e ≠ 0 for every box e.
Then the bounded sum with weight F_{k,n} is H_k β^{n−1} A_n(t/q, Δ, 𝔤ₙ, M_p): the
active pivot completion with the all-upper product Δ in place of 𝖴ₙ and with 𝔤ₙ at
η = 1 − t/q. -/
theorem bounded_hook_eq_active (k : ℕ) (hn : 0 < n) {X Z : Fin n → QQt}
    (hm : ∀ e, 1 - node X Z e ≠ 0) :
    bounded (hookCoefficient k n) X Z = hookScalar k * beta^(n-1) *
      mickler2026_active_pivot_completion n z (delta (node X Z))
        (latticeFactor eta X Z) (pivot k) := by
  have h1 : z * pivot k = macQ * macT^(k+1) := by
    rw [z,pivot,pow_succ macT k]; field_simp [macQ_ne_zero]
  have h2 : z^2 * pivot k = macT^(k+2) := by
    rw [z,pivot,pow_add]; field_simp [macQ_ne_zero]
  have h3 : beta^(n-1) * z^(n-1) = 1 := by
    rw [← mul_pow,beta,z,div_mul_div_cancel₀ macT_ne_zero,div_self macQ_ne_zero,one_pow]
  rw [bounded_hook_eq_latticeFactor k hm,pivot_completion_eq hn,h1,h2]
  linear_combination hookScalar k * delta (node X Z) * (macT^(k+2)-1) * h3

/-- Let P be a Macdonald family, ν ⊆ λ and |λ| = |ν| + k + 2, and suppose that
1 − M_e ≠ 0 for every box e at the physical nodes. Then

  G_T = E₁ · H_k β^{n−1} · A_n(t/q, Δ, 𝔤ₙ, M_p),

with the all-upper lattice product Δ in place of Mickler's 𝖴ₙ. -/
theorem macPair_eq_active {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (hs : (hook21 k).size + ν.size = lam.size) (hle : ν ≤ lam)
    (hm : ∀ e, 1 - node (Xnode ν lam) (Znode ν lam) e ≠ 0) :
    macPair macQ macT P (hook21 k) ν lam = endpointFactor ν lam 1 *
      (hookScalar k * beta^(growingColumns ν lam-1) *
        mickler2026_active_pivot_completion (growingColumns ν lam) z
          (delta (node (Xnode ν lam) (Znode ν lam)))
          (latticeFactor eta (Xnode ν lam) (Znode ν lam)) (pivot k)) := by
  rw [macPair_eq_faces hP hs hle (staircase _),← (staircase _).bounded_eq_faces,
    bounded_hook_eq_active k (growing_pos hs) hm]

end MacdonaldFlow.Hook
