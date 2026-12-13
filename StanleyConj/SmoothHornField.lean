import StanleyConj.SmoothHornDensity
import StanleyConj.SmoothHornTranslation

/-!
# A polynomial Hamiltonian field on the disjoint graph

This proves the vector field assertion used for the separation step in §3,
Lemma 4 of `notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026). We add the
differentials of independent chart equations to the trace pairing and
clear denominators in the resulting linear system by its determinant.
On the disjoint graph the tangent space is isotropic and has dimension
at least half the product dimension. Consequently a Hamiltonian for a
vanishing equation is tangent there. At the monomial point the determinant
is nonzero, so clearing denominators preserves the nonzero derivative.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Horn

open WGA Module Matrix MvPolynomial

namespace Field

/-! ## The trace pairing with linear constraints

The extra coordinates are Lagrange multipliers. The lower block of the
system forces its first component to satisfy the linearized chart equations.
The upper block determines that component modulo the constraint covectors.
-/

variable {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

/-- For a nonsingular matrix, an isotropic subspace of at least half
the ambient dimension contains every vector orthogonal to it on the right. -/
theorem mem_of_orthogonal {M : Matrix σ σ ℂ} (hdet : M.det ≠ 0)
    (T : Submodule ℂ (σ → ℂ)) (hdim : Fintype.card σ ≤ 2 * finrank ℂ T)
    (hiso : ∀ x ∈ T, ∀ y ∈ T, x ⬝ᵥ M *ᵥ y = 0)
    {z : σ → ℂ} (hz : ∀ x ∈ T, x ⬝ᵥ M *ᵥ z = 0) : z ∈ T := by
  let B := M.toBilin'
  let U := T.dualAnnihilator.comap B.flip
  have hu (y : σ → ℂ) : y ∈ U ↔ ∀ x ∈ T, x ⬝ᵥ M *ᵥ y = 0 := by
    rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
    change (∀ x ∈ T, M.toBilin' x y = 0) ↔ _
    simp only [Matrix.toBilin'_apply']
  have hinj := Matrix.mulVec_injective_of_isUnit
    ((M.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hle : T ≤ U := fun y hy => (hu y).mpr fun x hx => hiso x hx y hy
  have hb : finrank ℂ T + finrank ℂ U ≤ finrank ℂ (⊤ : Submodule ℂ (σ → ℂ)) := by
    apply Isotropic.finrank_add_le_of_pairing B _ le_top
    · intro x hx y hy
      rw [show B x y = _ from M.toBilin'_apply' x y]
      exact (hu y).mp hy x hx
    · intro y _ h
      apply hinj
      rw [mulVec_zero]
      funext i
      simpa only [B, Matrix.toBilin'_apply', single_dotProduct, one_mul, Pi.zero_apply] using
        h (Pi.single i 1) Submodule.mem_top
  rw [finrank_top, finrank_pi] at hb
  rw [Submodule.eq_of_le_of_finrank_le hle (by omega)]
  exact (hu z).mpr hz

/-- Add auxiliary coordinates for the chart equations to the matrix
of the trace form. Its two off-diagonal blocks impose the constraints
on the left and right arguments. -/
def augment {R : Type} [Zero R] (Ω : Matrix σ σ R) (D : Matrix ι σ R) :
    Matrix (σ ⊕ ι) (σ ⊕ ι) R :=
  fromBlocks Ω Dᵀ D 0

omit [DecidableEq σ] [DecidableEq ι] in
/-- Pairing with the augmented matrix gives the trace pairing and
two terms pairing the constraints with the auxiliary variables. -/
theorem augment_pair (Ω : Matrix σ σ ℂ) (D : Matrix ι σ ℂ)
    (x y : σ ⊕ ι → ℂ) :
    x ⬝ᵥ augment Ω D *ᵥ y =
      (x ∘ Sum.inl) ⬝ᵥ Ω *ᵥ (y ∘ Sum.inl) +
      (D *ᵥ (x ∘ Sum.inl)) ⬝ᵥ (y ∘ Sum.inr) +
      (x ∘ Sum.inr) ⬝ᵥ D *ᵥ (y ∘ Sum.inl) := by
  rw [augment, fromBlocks_mulVec, zero_mulVec, add_zero]
  have split (a : σ → ℂ) (b : ι → ℂ) :
      x ⬝ᵥ Sum.elim a b = (x ∘ Sum.inl) ⬝ᵥ a + (x ∘ Sum.inr) ⬝ᵥ b :=
    Fintype.sum_sum_type _
  rw [split, dotProduct_add, dotProduct_mulVec (x ∘ Sum.inl) Dᵀ, vecMul_transpose]

omit [DecidableEq σ] [DecidableEq ι] in
/-- The lower block of a solution to the augmented system imposes
the homogeneous chart equations on its original coordinates. -/
theorem lower_block (Ω : Matrix σ σ ℂ) (D : Matrix ι σ ℂ)
    {y : σ ⊕ ι → ℂ} (hy : ∀ i, (augment Ω D *ᵥ y) (.inr i) = 0) :
    D *ᵥ (y ∘ Sum.inl) = 0 := by
  rw [augment, fromBlocks_mulVec, zero_mulVec, add_zero] at hy
  exact funext hy

/-- The augmented determinant does not vanish when the constraints
are independent and the form is nondegenerate on their joint kernel. -/
theorem det_augment_ne (Ω : Matrix σ σ ℂ) (D : Matrix ι σ ℂ)
    (hnd : ∀ y, D *ᵥ y = 0 → (∀ x, D *ᵥ x = 0 → x ⬝ᵥ Ω *ᵥ y = 0) → y = 0)
    (hind : ∀ u, (∀ x, (D *ᵥ x) ⬝ᵥ u = 0) → u = 0) :
    (augment Ω D).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  suffices ∀ y, augment Ω D *ᵥ y = 0 → y = 0 by
    intro a b hab
    exact sub_eq_zero.mp (this (a-b) (by rw [mulVec_sub, hab, sub_self]))
  intro y hy
  have h₁ := lower_block Ω D (y := y) (by simp [hy])
  have he (x : σ → ℂ) :
      x ⬝ᵥ Ω *ᵥ (y ∘ Sum.inl) + (D *ᵥ x) ⬝ᵥ (y ∘ Sum.inr) = 0 := by
    have h := augment_pair Ω D (Sum.elim x 0) y
    rw [hy, dotProduct_zero, h₁, dotProduct_zero, add_zero] at h
    exact h.symm
  have h₂ : y ∘ Sum.inl = 0 := by
    apply hnd _ h₁
    intro x hx
    simpa only [hx, zero_dotProduct, add_zero] using he x
  have h₃ : y ∘ Sum.inr = 0 := by
    apply hind
    intro x
    simpa only [h₂, mulVec_zero, dotProduct_zero, zero_add] using he x
  funext i
  cases i with
  | inl j => exact congrFun h₂ j
  | inr j => exact congrFun h₃ j

/-- For a transverse system of constraints, any solution testing to zero
against an isotropic tangent space of half the constrained dimension
has original coordinates in that tangent space. -/
theorem augmented_mem {Ω : Matrix σ σ ℂ} {D : Matrix ι σ ℂ}
    (T : Submodule ℂ (σ → ℂ)) (hdet : (augment Ω D).det ≠ 0)
    (hdim : Fintype.card σ ≤ 2 * finrank ℂ T + Fintype.card ι)
    (hsub : ∀ x ∈ T, D *ᵥ x = 0) (hiso : ∀ x ∈ T, ∀ y ∈ T, x ⬝ᵥ Ω *ᵥ y = 0)
    {z : σ ⊕ ι → ℂ} (hz : ∀ x : σ ⊕ ι → ℂ, x ∘ Sum.inl ∈ T →
      x ⬝ᵥ augment Ω D *ᵥ z = 0) : z ∘ Sum.inl ∈ T := by
  let P := prodSub T (⊤ : Submodule ℂ (ι → ℂ))
  have hd : Fintype.card (σ ⊕ ι) ≤ 2 * finrank ℂ P := by
    unfold P
    rw [finrank_prodSub, finrank_top, finrank_pi, Fintype.card_sum]
    omega
  have hi : ∀ x ∈ P, ∀ y ∈ P, x ⬝ᵥ augment Ω D *ᵥ y = 0 := by
    intro x hx y hy
    have hx' := (mem_prodSub.mp hx).1
    have hy' := (mem_prodSub.mp hy).1
    rw [augment_pair, hsub _ hx', hsub _ hy', zero_dotProduct, dotProduct_zero,
      add_zero, add_zero, hiso _ hx' _ hy']
  have hm := mem_of_orthogonal hdet P hd hi (z := z) (fun x hx => hz x (mem_prodSub.mp hx).1)
  exact (mem_prodSub.mp hm).1

omit [DecidableEq σ] in
/-- If the tangent space cut out by an ideal lies in `V`, we can
choose equations from the ideal whose differentials at the origin
are a basis of the annihilator of `V`. -/
theorem constraints (J : Ideal (MvPolynomial σ ℂ)) (V : Submodule ℂ (σ → ℂ))
    (hsub : tanAt J 0 ≤ V) :
    ∃ (r : ℕ) (g : Fin r → MvPolynomial σ ℂ), (∀ i, g i ∈ J) ∧
      finrank ℂ V + r = Fintype.card σ ∧
      LinearIndependent ℂ (fun i => derivAt 0 (g i)) ∧
      ∀ z, z ∈ V ↔ ∀ i, derivAt 0 (g i) z = 0 := by
  let A := V.dualAnnihilator
  let b := Module.finBasis ℂ A
  have hs := Submodule.dualAnnihilator_anti hsub
  rw [tanAt, Subspace.dualCoannihilator_dualAnnihilator_eq] at hs
  have hex (i : Fin (finrank ℂ A)) : ∃ f ∈ J, derivAt 0 f = (b i : Dual ℂ (σ → ℂ)) :=
    hs (b i).property
  choose g hg he using hex
  refine ⟨finrank ℂ A, g, hg, ?_, ?_, ?_⟩
  · simpa only [finrank_pi] using Subspace.finrank_add_finrank_dualAnnihilator_eq V
  · have h : (fun i => derivAt 0 (g i)) = A.subtype ∘ b := funext he
    rw [h]
    exact b.linearIndependent.map' A.subtype (Submodule.ker_subtype A)
  · intro z
    constructor
    · intro hz i
      rw [he]
      exact (Submodule.mem_dualAnnihilator _).mp (b i).property z hz
    · intro hz
      rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := V),
        Submodule.mem_dualCoannihilator]
      intro φ hφ
      rw [show φ = ((⟨φ,hφ⟩ : A) : Dual ℂ (σ → ℂ)) from rfl,
        SmoothLag.eq_sum_basis b, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [LinearMap.smul_apply, ← he, hz i, smul_zero]

/-- The Jacobian of the chosen equations at a chart point. -/
def jac (g : ι → MvPolynomial σ ℂ) (p : σ → ℂ) : Matrix ι σ ℂ :=
  Matrix.of fun i j => eval p (pderiv j (g i))

omit [DecidableEq σ] [DecidableEq ι] [Fintype ι] in
/-- Applying the Jacobian to a vector differentiates each equation. -/
theorem jac_apply (g : ι → MvPolynomial σ ℂ) (p v : σ → ℂ) (i : ι) :
    (jac g p *ᵥ v) i = derivAt p (g i) v := by
  rw [derivAt_apply]
  rfl

omit [DecidableEq σ] [DecidableEq ι] [Fintype ι] in
/-- The joint kernel of the selected differentials is the kernel of
the Jacobian. -/
theorem jac_ker (g : ι → MvPolynomial σ ℂ) (p v : σ → ℂ) :
    jac g p *ᵥ v = 0 ↔ ∀ i, derivAt p (g i) v = 0 := by
  rw [funext_iff]
  simp only [jac_apply, Pi.zero_apply]

omit [DecidableEq σ] [DecidableEq ι] in
/-- Independence of the differentials makes the transpose of the
Jacobian injective. -/
theorem jac_independent {g : ι → MvPolynomial σ ℂ} {p : σ → ℂ}
    (hi : LinearIndependent ℂ (fun i => derivAt p (g i))) :
    ∀ u, (∀ x, (jac g p *ᵥ x) ⬝ᵥ u = 0) → u = 0 := by
  intro u hu
  have h : ∑ i, u i • derivAt p (g i) = 0 := by
    refine LinearMap.ext fun x => ?_
    have he := hu x
    rw [dotProduct_comm] at he
    simpa only [dotProduct, jac_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] using he
  exact funext (Fintype.linearIndependent_iff.mp hi u h)

/-! ## A polynomial field on the whole chart

The adjugate replaces the inverse on the open set where the system is
invertible. Multiplying once more by the determinant makes the field zero
elsewhere. At the origin this scales the desired pairing by a nonzero square.
-/

/-- A polynomial solution with an extra determinant factor. This
makes the entire vector vanish on the degenerate locus. -/
def solve {α : Type} [Fintype α] [DecidableEq α]
    (M : Matrix α α (MvPolynomial σ ℂ)) (w : α → MvPolynomial σ ℂ) :
    α → MvPolynomial σ ℂ :=
  M.det • (M.adjugate *ᵥ w)

omit [Fintype σ] [DecidableEq σ] in
/-- The adjugate gives the prescribed right hand side times the square
of the specialized determinant at every point. -/
theorem eval_solve {α : Type} [Fintype α] [DecidableEq α]
    (M : Matrix α α (MvPolynomial σ ℂ)) (w : α → MvPolynomial σ ℂ) (p : σ → ℂ) :
    M.map (eval p) *ᵥ (eval p ∘ solve M w) =
      ((M.map (eval p)).det ^ 2) • (eval p ∘ w) := by
  have he : M *ᵥ solve M w = (M.det ^ 2) • w := by
    rw [solve, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
      smul_smul, pow_two]
  funext i
  rw [← RingHom.map_mulVec, he, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, RingHom.map_det,
    RingHom.mapMatrix_apply]
  rfl

omit [Fintype σ] [DecidableEq σ] in
/-- The specialized solution is zero wherever the determinant vanishes. -/
theorem eval_solve_zero {α : Type} [Fintype α] [DecidableEq α]
    (M : Matrix α α (MvPolynomial σ ℂ)) (w : α → MvPolynomial σ ℂ) (p : σ → ℂ)
    (hz : (M.map (eval p)).det = 0) : eval p ∘ solve M w = 0 := by
  funext i
  rw [Function.comp_apply, solve, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.map_det,
    RingHom.mapMatrix_apply, hz, zero_mul]
  rfl

/-- The polynomial coefficient matrix of the constrained pairing. -/
def system (Ω : Matrix σ σ ℂ) (g : ι → MvPolynomial σ ℂ) :
    Matrix (σ ⊕ ι) (σ ⊕ ι) (MvPolynomial σ ℂ) :=
  augment (Ω.map C) (Matrix.of fun i j => pderiv j (g i))

omit [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] in
/-- The polynomial system specializes to the augmented matrix formed
with the Jacobian at the given point. -/
theorem eval_system (Ω : Matrix σ σ ℂ) (g : ι → MvPolynomial σ ℂ) (p : σ → ℂ) :
    (system Ω g).map (eval p) = augment Ω (jac g p) := by
  ext (i|i) (j|j) <;> simp [system, augment, jac]

/-- The gradient of the vanishing equation with zero auxiliary components. -/
def rhs (ι : Type) (f : MvPolynomial σ ℂ) : σ ⊕ ι → MvPolynomial σ ℂ :=
  Sum.elim (fun j => pderiv j f) 0

omit [DecidableEq σ] [DecidableEq ι] in
/-- The right hand side tests a vector by the directional derivative
of the chosen equation, ignoring the auxiliary components. -/
theorem rhs_pair (f : MvPolynomial σ ℂ) (p : σ → ℂ) (x : σ ⊕ ι → ℂ) :
    x ⬝ᵥ (eval p ∘ rhs ι f) = derivAt p f (x ∘ Sum.inl) := by
  rw [dotProduct_comm, dotProduct, Fintype.sum_sum_type, derivAt_apply]
  simp [rhs]

/-- Let `J ≤ I` be the chart and union ideals. Suppose the trace pairing
is nondegenerate on `V`, which contains the chart tangent at zero. On `S`,
assume the union tangent is isotropic of dimension at least half that of
`V`. Any vector in `V` outside the union tangent at zero then pairs
nontrivially at zero with a polynomial field tangent to the union on `S`. -/
theorem exists_field (Ω : Matrix σ σ ℂ) (J I : Ideal (MvPolynomial σ ℂ))
    (V : Submodule ℂ (σ → ℂ)) (S : Set (σ → ℂ)) (d : σ → ℂ)
    (hnd : ∀ y ∈ V, (∀ x ∈ V, x ⬝ᵥ Ω *ᵥ y = 0) → y = 0)
    (hJI : J ≤ I) (hV : tanAt J 0 ≤ V)
    (hdim : ∀ p ∈ S, finrank ℂ V ≤ 2 * finrank ℂ (tanAt I p))
    (hiso : ∀ p ∈ S, ∀ x ∈ tanAt I p, ∀ y ∈ tanAt I p, x ⬝ᵥ Ω *ᵥ y = 0)
    (hd : d ∈ V) (hne : d ∉ tanAt I 0) :
    ∃ H : σ → MvPolynomial σ ℂ, (∀ p ∈ S, eval p ∘ H ∈ tanAt I p) ∧
      eval 0 ∘ H ∈ V ∧ d ⬝ᵥ Ω *ᵥ (eval 0 ∘ H) ≠ 0 := by
  rw [mem_tanAt] at hne
  push Not at hne
  -- Choose a union equation detecting d, then a basis of constraints cutting out V.
  obtain ⟨f, hf, hn⟩ := hne
  obtain ⟨r,g,hg,hr,hlin,hker⟩ := constraints J V hV
  have hker' (x) : x ∈ V ↔ jac g 0 *ᵥ x = 0 := (hker x).trans (jac_ker g 0 x).symm
  have hdet : (augment Ω (jac g 0)).det ≠ 0 := by
    apply det_augment_ne _ _ _ (jac_independent hlin)
    exact fun y hy h => hnd y ((hker' y).mpr hy) fun x hx => h x ((hker' x).mp hx)
  let z := solve (system Ω g) (rhs (Fin r) f)
  have he (p : σ → ℂ) :
      augment Ω (jac g p) *ᵥ (eval p ∘ z) =
        (augment Ω (jac g p)).det ^ 2 • (eval p ∘ rhs (Fin r) f) := by
    rw [← eval_system]
    exact eval_solve _ _ _
  have hzero : jac g 0 *ᵥ ((eval 0 ∘ z) ∘ Sum.inl) = 0 := by
    apply lower_block Ω _ (y := eval 0 ∘ z)
    intro i
    rw [he]
    simp [rhs]
  refine ⟨z ∘ Sum.inl, ?_, (hker' _).mpr hzero, ?_⟩
  · intro p hp
    by_cases h : (augment Ω (jac g p)).det = 0
    · rw [← eval_system] at h
      have hz : eval p ∘ z = 0 := eval_solve_zero _ _ p h
      rw [← Function.comp_assoc, hz, Pi.zero_comp]
      exact Submodule.zero_mem _
    apply augmented_mem (tanAt I p) h (z := eval p ∘ z)
    · rw [Fintype.card_fin]
      have := hdim p hp
      omega
    · exact fun x hx => (jac_ker g p x).mpr fun i => mem_tanAt.mp hx _ (hJI (hg i))
    · exact hiso p hp
    · intro x hx
      rw [he, dotProduct_smul, rhs_pair, mem_tanAt.mp hx f hf, smul_zero]
  · have hpair := augment_pair Ω (jac g 0) (Sum.elim d 0) (eval 0 ∘ z)
    rw [he, dotProduct_smul, rhs_pair, Sum.elim_comp_inl, (hker' _).mp hd,
      zero_dotProduct, hzero, dotProduct_zero, add_zero, add_zero, smul_eq_mul] at hpair
    exact hpair ▸ mul_ne_zero (pow_ne_zero 2 hdet) hn

end Field

/-! ## Application to the disjoint graph of the union correspondence -/

variable {μ ν lam : YoungDiagram}

/-- The tangent dimension on the disjoint graph is at least twice the
output size. The dimension lower bound for the graph component applies
at every graph point since both input charts are irreducible. -/
theorem tangent_lower_bound (hs : lam.size = μ.size + ν.size)
    {p : TVar μ ν lam → ℂ} (hp : p ∈ unionSet μ ν lam) :
    2 * lam.size ≤ finrank ℂ (tanAt (unionIdeal μ ν lam) p) := by
  have hcard : Fintype.card (Cell lam) = Fintype.card (Cell μ ⊕ Cell ν) := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
    exact hs
  let e := Fintype.equivOfCardEq hcard
  have hp' : p ∈ UnionDim.YT μ ν lam :=
    ⟨hp, mem_component_of_chart hp.1, mem_component_of_chart hp.2.1⟩
  have hle : vanishingIdeal ℂ (UnionDim.YT μ ν lam) ≤ WGA.ptIdeal p :=
    fun f hf => WGA.mem_ptIdeal.mpr (mem_vanishingIdeal_iff.mp hf p hp')
  have hprime : (vanishingIdeal ℂ (UnionDim.YT μ ν lam)).IsPrime := by
    refine ⟨fun htop => ?_, fun {f g} hfg => ?_⟩
    · have h1 : (1 : MvPolynomial (TVar μ ν lam) ℂ) ∈ WGA.ptIdeal p :=
        hle (htop ▸ Submodule.mem_top)
      rw [WGA.mem_ptIdeal, map_one] at h1
      exact one_ne_zero h1
    · rw [mem_vanishingIdeal_iff] at hfg
      rcases UnionDim.isIrrSet_YT e f g (fun y hy => hfg y hy) with h | h
      · exact Or.inl (mem_vanishingIdeal_iff.mpr fun y hy => h y hy)
      · exact Or.inr (mem_vanishingIdeal_iff.mpr fun y hy => h y hy)
  have hJP : unionIdeal μ ν lam ≤ vanishingIdeal ℂ (UnionDim.YT μ ν lam) :=
    vanishingIdeal_anti_mono fun z hz => hz.1
  have hlo := DimLB.le_ringKrullDim_locQuot _ _ hJP p hle _ (UnionDim.le_trdeg_YT e)
  have hhi := SmoothLag.ringKrullDim_locQuot_le _ p (hJP.trans hle)
  exact_mod_cast hlo.trans hhi

/-- At a size-matched triple whose relative translation is excluded
from the union tangent space, there is a polynomial field tangent along
the disjoint graph and with nonzero relative trace derivative at zero.
The determinant factors clear the local Hamiltonian equation without
changing nonvanishing at the monomial point. -/
theorem exists_hamiltonian (hs : lam.size = μ.size + ν.size)
    (hne : relativeX μ ν lam μ.size ν.size ∉ tanAt (unionIdeal μ ν lam) 0) :
    ∃ H : TVar μ ν lam → MvPolynomial (TVar μ ν lam) ℂ,
      (∀ p ∈ unionSet μ ν lam, eval p ∘ H ∈ tanAt (unionIdeal μ ν lam) p) ∧
      relativeTrace μ ν lam (eval 0 ∘ H) ≠ 0 := by
  let Ω := Matrix.toBilin'.symm (sympL μ ν lam)
  have he (x y : TVar μ ν lam → ℂ) : x ⬝ᵥ Ω *ᵥ y = sympT μ ν lam x y := by
    rw [← Matrix.toBilin'_apply']
    simp only [Ω, LinearEquiv.apply_symm_apply, sympL_apply]
  have hnd : ∀ y ∈ vT μ ν lam, (∀ x ∈ vT μ ν lam, x ⬝ᵥ Ω *ᵥ y = 0) → y = 0 :=
    fun y hy h => sympT_nondeg hy fun x hx => (he x y).symm.trans (h x hx)
  have hdim : ∀ p ∈ unionSet μ ν lam, finrank ℂ (vT μ ν lam) ≤
      2 * finrank ℂ (tanAt (unionIdeal μ ν lam) p) := by
    intro p hp
    have := tangent_lower_bound hs hp
    rw [finrank_vT]
    omega
  obtain ⟨H,hH,hV,ht⟩ := Field.exists_field Ω _ _ _ _ _ hnd
    (chartIdealT_le_unionIdeal μ ν lam) (tanAt_chartIdealT_le_vT μ ν lam) hdim
    (fun _ hp x hx y hy =>
      (he x y).trans (SmoothLag.sympT_eq_zero_of_mem_unionSet hs hp hx hy))
    (relativeX_mem μ ν lam μ.size ν.size) hne
  rw [he, symp_relativeX hV] at ht
  exact ⟨H,hH,ht⟩

end UnionCorr.StanleySmooth.Horn
