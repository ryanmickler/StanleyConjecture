import StanleyConj.UnionGorensteinPairing

/-!
# The top cycles of the actual block-invariant ordered complex

We only need the two ends of the duality in the unpublished working note
*Finite intersections and duality for the Macdonald pairing*, §2,
Proposition 2 (13 December 2026), listed in `notes/grojnowski_union/gorenstein.md`. At the top, contraction produces every coordinate
difference as a boundary. We compute before taking invariants and then use
the Reynolds retraction, including its compatibility with the differential.
-/

open CategoryTheory MvPolynomial
namespace UnionCorr.Isospectral
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section Volume
variable {K V E : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E]
  {n : ℕ}

/-- Evaluation on a basis identifies a top alternating form with its value,
also for vector-valued forms. -/
def topFormValue (b : Module.Basis (Fin n) K V) : (V [⋀^Fin n]→ₗ[K] E) ≃ₗ[K] E where
  toFun a := a b
  invFun z := (LinearMap.id.smulRight z).compAlternatingMap b.det
  left_inv a := by
    apply b.ext_alternating
    intro v hv
    let act := Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv)
    change ((LinearMap.id.smulRight (a b)).compAlternatingMap b.det) (b ∘ act) = a (b ∘ act)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
    simp [Module.Basis.det_self]
  right_inv z := by simp [Module.Basis.det_self]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- At the top degree a functional kills coboundaries exactly when its
coefficient functional kills all the Koszul operators. The reverse
inclusion of images follows by inserting an arbitrary vector. -/
theorem topFormValue_boundary_iff (b : Module.Basis (Fin (n+1)) K V)
    (D : V →ₗ[K] Module.End K E) (F : Module.Dual K (V [⋀^Fin (n+1)]→ₗ[K] E)) :
    (∀ a, F (koszulCochainDifferential D n a) = 0) ↔
    ∀ v z, F ((topFormValue b).symm (D v z)) = 0 := by
  let e : (V [⋀^Fin (n+1)]→ₗ[K] E) ≃ₗ[K] E := topFormValue b
  constructor
  · intro h v z
    let a := e.symm z
    have hz : koszulCochainDifferential D (n+1) a = 0 := by
      apply b.ext_alternating
      intro w hw
      have := Fintype.card_le_of_injective w hw
      simp only [Fintype.card_fin] at this
      omega
    have t := koszul_insert_succ D v n a
    rw [hz, show (0 : V [⋀^Fin (n+2)]→ₗ[K] E).curryLeft v = 0 from rfl, add_zero] at t
    have he : e.symm (D v z) = koszulCochainDifferential D n (a.curryLeft v) := by
      rw [t]
      apply e.injective
      rw [e.apply_symm_apply]
      change D v z = D v (e (e.symm z))
      rw [e.apply_symm_apply]
    exact (congrArg F he).trans (h _)
  · intro h a
    rw [← e.symm_apply_apply (koszulCochainDifferential D n a)]
    let f := F.comp e.symm.toLinearMap
    have hf (v : V) (z : E) : f (D v z) = 0 := h v z
    change f ((koszulCochainDifferential D n a) b) = 0
    simp only [koszulCochainDifferential_apply, map_sum, LinearMap.map_smul_of_tower,
      hf, smul_zero, Finset.sum_const_zero]

end Volume

section Ordered
variable {μ ν lam : YoungDiagram} {ι κ K : Type} [Fintype ι] [Fintype κ] [Field K] [Algebra ℂ K]
  (p : ChartRing lam →ₐ[ℂ] K) (p₁ : ChartRing μ →ₐ[ℂ] K) (p₂ : ChartRing ν →ₐ[ℂ] K)
local notation "G" => Equiv.Perm ι × Equiv.Perm κ
local notation "Z" => ((ι ⊕ κ) × Fin 2)
local notation "V" => (Z →₀ K)
local notation "A" => MvPolynomial Z K
local notation "M" => (A ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p)
local notation "N" => (A ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)
local notation "E" => (M →ₗ[K] N)
local notation "U" => outputRepresentation (ι := ι) (κ := κ) p
local notation "W" => inputProductRepresentation (ι := ι) (κ := κ) p₁ p₂
local notation "ρ" => Representation.linHom U W
local notation "act" => orderedCochainRepresentation (ι := ι) (κ := κ) p p₁ p₂
local notation "av" => orderedCochainAverage (ι := ι) (κ := κ) p p₁ p₂
local notation "I" => orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂
local notation "d" => orderedFibreInvariantDifferential (ι := ι) (κ := κ) p p₁ p₂
local notation "D" => coordinateKoszulAction (σ := Z) (R := K) M N
local notation "L" => orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂

/-- Each block permutation acts by two copies on directions. Their
combined sign is one, so evaluation on the coordinate basis is equivariant. -/
theorem ordered_topFormValue_action {n : ℕ} (e : Z ≃ Fin n)
    (g : G) (a : V [⋀^Fin n]→ₗ[K] E) :
    let b := (Finsupp.basisSingleOne : Module.Basis Z K V).reindex e
    topFormValue b (act n g a) = ρ g (topFormValue b a) := by
  classical
  let b := (Finsupp.basisSingleOne : Module.Basis Z K V).reindex e
  let τ := Equiv.prodCongrLeft (fun _ : Fin 2 => g⁻¹.1.sumCongr g⁻¹.2)
  have hs : Equiv.Perm.sign (e.permCongr τ) = 1 := by
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrLeft]
    simp
  have hb : (fun j => directionRepresentation ι κ K g⁻¹ (b j)) = b ∘ e.permCongr τ := by
    funext j
    simp [b, directionRepresentation, τ, Equiv.permCongr_apply]
    rfl
  change ρ g (a (fun j => directionRepresentation ι κ K g⁻¹ (b j))) = ρ g (a b)
  rw [hb, AlternatingMap.map_perm, hs, one_smul]

/-- The dual Reynolds map embeds invariant top cycles as the invariant
functionals killing the whole preceding coboundary. -/
theorem ordered_topCycles_range {n : ℕ} (F : Module.Dual K (V [⋀^Fin (n+1)]→ₗ[K] E)) :
    F ∈ LinearMap.range (((av (n+1)).dualMap).comp ((d n).dualMap.ker.subtype)) ↔
      (∀ g a, F (act (n+1) g a) = F a) ∧ (∀ a, F (koszulCochainDifferential D n a) = 0) := by
  classical
  let c := algebraMap ℂ K (Fintype.card G : ℂ)⁻¹
  constructor
  · rintro ⟨⟨f,hf⟩, rfl⟩
    constructor
    · intro g a
      apply congrArg f
      apply Subtype.ext
      change (c • ∑ h : G, act (n+1) h) (act (n+1) g a) = (c • ∑ h : G, act (n+1) h) a
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, ← Module.End.mul_apply, ← map_mul]
      exact congrArg (c • ·) (Equiv.sum_comp (Equiv.mulRight g) fun h => act (n+1) h a)
    · intro a
      change f (av (n+1) (koszulCochainDifferential D n a)) = 0
      rw [orderedCochainAverage_differential]
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp hf) _
  · rintro ⟨hi,hz⟩
    refine ⟨⟨F.comp (I (n+1)).subtype, LinearMap.ext fun a => hz a.val⟩, ?_⟩
    apply LinearMap.ext
    intro a
    change F ((c • ∑ h : G, act (n+1) h) a) = F a
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, hi,
      Finset.sum_const, Finset.card_univ]
    unfold c
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, ← map_natCast (algebraMap ℂ K), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), map_one, one_smul]

end Ordered
end
end UnionCorr.Isospectral
