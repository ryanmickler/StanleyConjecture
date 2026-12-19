import StanleyConj.MacdonaldFlowSliceTransport
import StanleyConj.Hook21FlowMixed

/-!
# Component specialization of Mickler's hook kernel

Mickler, *Macdonald Littlewood–Richardson coefficients via congruences*,
`hidden_structure_2/wall_factorization.tex`, 5 September 2026, blob
`01e14a87271fab179fea2e302f5acce9b64ee76a`, `lem:Miszeta`, `def:trichartkernel`,
`lem:trichartindep`, `def:master`, `def:gfrak`, `eq:UnvsUall` and `eq:stanleydef`.
The hook is the first input, as in `Hook21FlowPairing`. The manuscript's
ζ is indexed by boxes. We substitute the quotient of component characters
times the physical box monomial. The comparison with the GSG coefficient
is ours. We use the rational master sum, without an analytic convergence
assumption on the formal variables.
-/

noncomputable section
open Finset SymFun UnionCorr Hook21
namespace MacdonaldFlow.Hook
open Component

variable {n k : ℕ} {ι : Type} {ν lam : YoungDiagram}

/-- Coefficients in the fraction field of component characters. -/
def scalar (ι : Type) [Fintype ι] : QQt →+* Ratios ι :=
  includeLaurent.comp (algebraMap QQt (Laurent ι))

/-- The twisted source divides by its component character. -/
def source (X : Fin n → QQt) (a : Fin n → ι → ℤ) (j : Fin n) : Ratios ι :=
  includeLaurent (AddMonoidAlgebra.single (-a j) (X j))

/-- The twisted sink multiplies by its component character. -/
def sink (Z : Fin n → QQt) (a : Fin n → ι → ℤ) (i : Fin n) : Ratios ι :=
  includeLaurent (AddMonoidAlgebra.single (a i) (Z i))

/-- Mickler's box variable ζᵢⱼ at the component specialization. -/
def boxZeta (X Z : Fin n → QQt) (a : Fin n → ι → ℤ) (e : Box n) : Ratios ι :=
  includeLaurent (AddMonoidAlgebra.single (a e.1 - a e.2) (Z e.1 * X e.2))

/-- The box variables factor into one row and one column variable. -/
theorem node_eq_boxZeta (X Z : Fin n → QQt) (a : Fin n → ι → ℤ) :
    node (source X a) (sink Z a) = boxZeta X Z a := by
  funext e
  rw [node,source,sink,← map_mul,AddMonoidAlgebra.single_mul_single,← sub_eq_add_neg]
  rfl

/-- The general kernel is the hook margin kernel at the twisted nodes. -/
theorem kernel_eq_twisted (X Z : Fin n → QQt) (a : Fin n → ι → ℤ) (m : Margins n) :
    includeLaurent (Component.kernel X Z a m) =
      Hook.kernel (source X a) (sink Z a) m := by
  simp only [Component.kernel,Hook.kernel,source,sink,map_mul,map_prod,map_pow]

/-- Chart formula for any nonnegative integral return table with the
specified margins, independently of its support. -/
theorem kernel_eq_box_product (X Z : Fin n → QQt) (a : Fin n → ι → ℤ)
    {T : Box n → ℤ} (ht : ∀ e, 0 ≤ T e) :
    includeLaurent (Component.kernel X Z a (boundary T)) =
      ∏ e, boxZeta X Z a e ^ (T e).toNat := by
  rw [kernel_eq_twisted,mickler2026_kernel_table _ _ ht,node_eq_boxZeta]

variable [Fintype ι]

/-- The bounded sum after extending scalars to the component field.
The separate edge counts allow dependent reindexing at the hook. -/
def twistedSum (P : YoungDiagram → SymFun QQt) (μ : YoungDiagram) (R s : ℕ)
    (X Z : Fin n → QQt) (a : Fin n → ι → ℤ) : Ratios ι :=
  ∑ x ∈ flows n R s, scalar ι (signedWeight P μ x) *
    Hook.kernel (source X a) (sink Z a) (margins x)

/-- At the hook the component numerator is the cleared master sum with
the two-word coefficient, including the column correction at zero. -/
theorem numerator_eq_bounded {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (k : ℕ) (hn : 0 < growingColumns ν lam) (a : Fin (growingColumns ν lam) → ι → ℤ) :
    includeLaurent (numerator P (hook21 k) ν lam a) =
      bounded (scalar ι ∘ hookCoefficient k (growingColumns ν lam))
        (source (Xnode ν lam) a) (sink (Znode ν lam) a) := by
  have h (μ : YoungDiagram) : includeLaurent (numerator P μ ν lam a) =
      twistedSum P μ (μ.size - μ.length) (μ.colLen 1) (Xnode ν lam) (Znode ν lam) a := by
    simp only [numerator,latticeSum,twistedSum,map_sum,map_mul,kernel_eq_twisted,
      scalar,RingHom.comp_apply]
  rw [h,(hook_parameters k).2.1,(hook_parameters k).2.2,twistedSum,bounded]
  refine sum_congr rfl fun x hx => ?_
  rw [signedWeight_hook hP k hn hx,map_mul,map_pow,map_neg,map_one,mul_assoc]
  rfl

/-- Extension of scalars preserves the normalized lattice weight,
including its exceptional value at zero. -/
theorem scalar_sigma (ι : Type) [Fintype ι] (n h : ℕ) :
    scalar ι (sigma n eta h) = sigma n (scalar ι eta) h := by
  unfold sigma
  split <;> simp

/-- The normalized rational master sum and pivot completion after
substitution of arbitrary nodes in the component field. -/
theorem bounded_eq_twisted_active (k : ℕ) (hn : 0 < n) {X Z : Fin n → Ratios ι}
    (hm : ∀ e, 1 - node X Z e ≠ 0) :
    bounded (scalar ι ∘ hookCoefficient k n) X Z = scalar ι (hookScalar k * beta^(n-1)) *
      mickler2026_active_pivot_completion n (scalar ι z) (delta (node X Z))
        (latticeFactor (scalar ι eta) X Z) (scalar ι (pivot k)) := by
  let f := scalar ι
  have hη : f eta ≠ 0 := (map_ne_zero_iff f f.injective).mpr eta_ne
  have h1 : z * pivot k = macQ * macT^(k+1) := by
    rw [z,pivot,pow_succ macT k]; field_simp [macQ_ne_zero]
  have h2 : z^2 * pivot k = macT^(k+2) := by
    rw [z,pivot,pow_add]; field_simp [macQ_ne_zero]
  have h3 : beta^(n-1) * z^(n-1) = 1 := by
    rw [← mul_pow,beta,z,div_mul_div_cancel₀ macT_ne_zero,div_self macQ_ne_zero,one_pow]
  calc
    _ = f (hookScalar k) * (f ((macQ * macT^(k+1) - 1) * beta^(n-1)) *
        bounded (sigma n (f eta)) X Z - f (macT^(k+2) - 1) *
        bounded (fun h => if h = 0 then 1 else 0) X Z) := by
      simp only [bounded,mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      simp only [Function.comp_apply,hookCoefficient,map_mul,map_sub,scalar_sigma,f]
      split <;> simp only [map_one,map_zero] <;> ring
    _ = _ := by
      rw [(staircase n).bounded_sigma hη hm,(staircase n).bounded_zero,pivot_completion_eq hn,
        ← h1,← h2]
      have he := congrArg f h3
      simp only [map_mul,map_sub,map_pow,map_one,f] at he ⊢
      linear_combination scalar ι (hookScalar k) * delta (node X Z) *
        ((scalar ι z)^2 * scalar ι (pivot k) - 1) * he

/-- A nonzero physical coefficient gives a nonzero character monomial. -/
theorem single_ne (a : ι → ℤ) {c : QQt} (hc : c ≠ 0) :
    includeLaurent (AddMonoidAlgebra.single a c) ≠ (0 : Ratios ι) := by
  rw [map_ne_zero_iff _ (IsFractionRing.injective (Laurent ι) (Ratios ι))]
  intro h
  apply hc
  simpa [shift] using congrArg (atGap (0 : ι → ℕ)) h

/-- The monomial specialization is nonzero in every box. -/
theorem box_ne (a : Fin (growingColumns ν lam) → ι → ℤ)
    (e : Box (growingColumns ν lam)) :
    boxZeta (Xnode ν lam) (Znode ν lam) a e ≠ 0 :=
  single_ne _ (mul_ne_zero
    (div_ne_zero (pow_ne_zero _ macQ_ne_zero) (pow_ne_zero _ macT_ne_zero))
    (div_ne_zero (pow_ne_zero _ macT_ne_zero) (pow_ne_zero _ macQ_ne_zero)))

set_option maxHeartbeats 600000 in
/-- The vertical strip condition precludes a unit box. Equality of
exponents would force two new cells in a common row. -/
theorem vertical_regular {r : ℕ} (hv : lam ∈ vStrips ν r)
    (a : Fin (growingColumns ν lam) → ι → ℤ) (e : Box (growingColumns ν lam)) :
    1 - node (source (Xnode ν lam) a) (sink (Znode ν lam) a) e ≠ 0 := by
  rw [node_eq_boxZeta,boxZeta]
  intro h
  have he := (IsFractionRing.injective (Laurent ι) (Ratios ι))
    ((sub_eq_zero.mp h).symm.trans (map_one includeLaurent).symm)
  have hp := congrArg (atGap (0 : ι → ℕ)) he
  let i := column ν lam e.1
  let j := column ν lam e.2
  have hne : ((i+1 : ℕ) : ℤ) - j ≠ 0 ∨
      ((ν.colLen i + 1 : ℕ) : ℤ) - lam.colLen j ≠ 0 := by
    by_contra! h0
    have hr := (SchurFacts.mem_vStrips_iff _ _ _).mp hv
    have hr' := hr.2.2 (ν.colLen i)
    have hν : ν.rowLen (ν.colLen i) ≤ i := by
      by_contra! hlt
      exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr hlt))
    have hl : j < lam.rowLen (ν.colLen i) :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
    omega
  apply macQ_zpow_mul_ne_one _ _ hne
  simp [shift] at hp
  rw [zpow_sub₀ macQ_ne_zero,zpow_sub₀ (inv_ne_zero macT_ne_zero)]
  simp only [zpow_natCast,inv_pow,div_eq_mul_inv,inv_inv]
  simpa only [Znode,Xnode,i,j,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hp


/-- Hook numerator on every triangulation, including boxes on a wall.
This uses the cleared face polynomial before any division by upper hooks. -/
theorem numerator_eq_faces {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (k : ℕ) (hn : 0 < growingColumns ν lam) (a : Fin (growingColumns ν lam) → ι → ℤ)
    (D : Triangulation (growingColumns ν lam)) :
    includeLaurent (numerator P (hook21 k) ν lam a) =
      ∑ G ∈ D.faces, clearedFace (scalar ι ∘ hookCoefficient k (growingColumns ν lam))
        (boxZeta (Xnode ν lam) (Znode ν lam) a) G := by
  rw [numerator_eq_bounded hP k hn,D.bounded_eq_faces,node_eq_boxZeta]

/-- Mickler's normalized master sum in the Mészáros variables, computed
by any triangulation. The empty face supplies the constant term of Φ. -/
def chartFactor (D : Triangulation n) (M : Box n → Ratios ι) : Ratios ι :=
  (forestSum D (scalar ι eta) (meszaros (scalar ι eta) M) -
    (1 - scalar ι eta)^n) / scalar ι eta

/-- The reference product and pivot completion in Mickler's
`eq:stanleydef`, using the mixed upper and conjugate lower hooks. -/
def activeFactor (k : ℕ) (D : Triangulation n) (M : Box n → Ratios ι) : Ratios ι :=
  mickler2026_active_pivot_completion n (scalar ι z) (mixedProduct M)
    (chartFactor D M) (scalar ι (pivot k))

/-- For a vertical strip the mixed unit converts the entire twisted
numerator to the active factor, times the scalar from the two words. -/
theorem numerator_eq_mixed_active {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (hv : lam ∈ vStrips ν (k+2))
    (a : Fin (growingColumns ν lam) → ι → ℤ) (D : Triangulation (growingColumns ν lam)) :
    let M := boxZeta (Xnode ν lam) (Znode ν lam) a
    mixedUnit M * includeLaurent (numerator P (hook21 k) ν lam a) =
      scalar ι (hookScalar k * beta^(growingColumns ν lam-1)) * activeFactor k D M := by
  intro M
  have hn : 0 < growingColumns ν lam := by
    apply growing_pos (k := k)
    rw [hook21_size_eq,add_comm,(SchurFacts.mem_vStrips_iff _ _ _ |>.mp hv).1]
  have hm := vertical_regular hv a
  have hη := (map_ne_zero_iff (scalar ι) (scalar ι).injective).mpr eta_ne
  rw [numerator_eq_bounded hP k hn,bounded_eq_twisted_active k hn hm,
    latticeFactor,D.mickler2026_triangulation_expansion hη hm,node_eq_boxZeta,
    activeFactor,chartFactor,mickler2026_mixed_lattice_product (M := M) (fun e _ => box_ne a e)]
  unfold M mickler2026_active_pivot_completion
  ring

end MacdonaldFlow.Hook
