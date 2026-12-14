import StanleyConj.Hook21FlowPairing
import StanleyConj.Hook21FlowWall

/-!
# Mickler's normalized lattice wall and active pivot completion

**Source.** Mickler, *Macdonald Littlewood-Richardson coefficients via
congruences*, `hidden_structure_2/wall_factorization.tex`, blob
`01e14a87271fab179fea2e302f5acce9b64ee76a`, `prop:dictionary`,
`def:etaB`, `thm:gwallsub`, `eq:UnvsUall` and `eq:stanleydef`.
The proof of `thm:gwallsub` is marked TODO there. We deduce it from
the cleared face sum. The pivot comparison uses the all-upper product
Δ. To use Mickler's mixed product one multiplies by the unit in
`eq:UnvsUall`. This is an identity of lattice factors. The identification
of physical Stanley diagrams involves additional exterior and observer
factors.
-/

noncomputable section
open Finset SymFun UnionCorr UnionCorr.Windowing Hook21
namespace MacdonaldFlow.Hook
variable {K : Type} [Field K] {n k : ℕ} {ν lam : YoungDiagram}

/-- Mickler, `def:etaB`. One plus the Mészáros variable is the ratio
of the lower hook to the upper hook whenever the upper hook is nonzero. -/
theorem mickler2026_meszaros_hook_ratio (B : K) (M : Box n → K) (e : Box n)
    (h : 1 - M e ≠ 0) :
    1 + meszaros (1-B) M e = (1 - B * M e) / (1 - M e) := by
  rw [meszaros]
  field_simp
  ring

/-- Mickler, `thm:gwallsub`. The cleared lattice factor has lower
hooks in the entire double star of b and upper hooks elsewhere.
Here B = 1 − η. This proof works at all rank-one specializations with
M_b = 1, even when other upper hooks vanish. -/
theorem mickler2026_lattice_wall_factorization (B : K) {X Z : Fin n → K}
    {b : Box n} (hb : node X Z b = 1) :
    bounded (sigma n (1-B)) X Z =
      (∏ e ∈ insert b (arms b), (1 - B * node X Z e)) * outside b (node X Z) := by
  rw [sigma_wall _ hb,prod_insert (show b ∉ arms b by simp [arms]),hb,mul_one,sub_sub_cancel]

/-- The hook pivot monomial for size k+2 in the uniform lattice convention. -/
def pivot (k : ℕ) : QQt := macQ^2 * macT^k

/-- The pivot in the physical nodes obeys Mickler's `prop:dictionary`
in the form B² M_p = Bⁿ ∏ Mᵢᵢ. Clearing B² also covers n = 1.
We deduce it for arbitrary growing column heights by summing them. -/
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

/-- Mickler, `eq:stanleydef`, with U the chosen lattice product, g
the normalized lattice factor, and p the pivot monomial. -/
def mickler2026_active_pivot_completion (n : ℕ) (B U g p : K) : K :=
  -U * (g * (1-B*p) + B^n * (1-p) - (B^n + B^(n-1)) * (1-B*p))

/-- The two terms of the pivot completion combine to a single column
correction. With the hook pivot the remaining factor is 1 − t^{k+2}. -/
theorem pivot_completion_eq (hn : 0 < n) (B U g p : K) :
    mickler2026_active_pivot_completion n B U g p =
      U * ((B*p-1) * g - B^(n-1) * (B^2*p-1)) := by
  have h : B^n = B^(n-1)*B := by rw [← pow_succ,Nat.sub_add_cancel hn]
  rw [mickler2026_active_pivot_completion,h]
  ring

/-- With Δ as the all-upper product, the actual numerator is the active
pivot completion times the common first-column scalar and β^{n−1}.
This comparison is off the ray walls. -/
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

/-- At the diagram's nodes and away from the ray walls, the pairing is
the endpoint factor times the hook scalar, β^{n−1} and Mickler's pivot
completion with the all-upper lattice product. -/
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
