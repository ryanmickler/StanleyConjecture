import StanleyConj.UnionHorizontalDimension
import StanleyConj.UnionCycleStratumDimension

/-!
# Field descent for the endpoint dimension bound

Section 3 of `notes/skew_flag_lr/flag_pushforward.md`, commit 643222a.
Use the actual chart families of `UnionCycleStratumFamilies`. Forgetting
the middle ideal also forgets its punctual parameters, and vertical
coordinates on the added support are zero. Field descent then bounds
the closure of the endpoint point, rather than just a parameter count.
-/

namespace UnionCorr.Horizontal
open Isospectral MvPolynomial
open scoped TensorProduct
noncomputable section

set_option maxSynthPendingDepth 6

-- The following private helper is the descent argument from
-- UnionCycleStratumDimension, now applied to two Hilbert factors.
/-- If every field of definition of a parameter point is a field of
definition of a second point, the closure of the second point has
dimension at most that of the parameter scheme. Apply the hypothesis to
the fraction field of the parameter point's image. The dimension of a
finite-type domain is its transcendence degree, as in
[Stacks Project, Lemma 10.116.1](https://stacks.math.columbia.edu/tag/00P0). -/
private theorem ringKrullDim_ker_le_of_descent {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B]
    {F : Type*} [Field F] [Algebra ℂ F] (p : A →ₐ[ℂ] F) (q : B →ₐ[ℂ] F)
    (descend : ∀ (E : Type) [Field E] [Algebra ℂ E] (e : E →ₐ[ℂ] F) (q₀ : B →ₐ[ℂ] E),
      e.comp q₀ = q → ∃ p₀ : A →ₐ[ℂ] E, e.comp p₀ = p) :
    ringKrullDim (A ⧸ RingHom.ker p.toRingHom) ≤ ringKrullDim B := by
  let : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
  let Q := B ⧸ RingHom.ker q
  let E := FractionRing Q
  let g : Q →ₐ[ℂ] F := Ideal.kerLiftAlg q
  let e : E →ₐ[ℂ] F := IsFractionRing.liftAlgHom (K := E) (g := g) (Ideal.kerLiftAlg_injective q)
  let q₀ := (IsScalarTower.toAlgHom ℂ Q E).comp (Ideal.Quotient.mkₐ ℂ (RingHom.ker q))
  have hq : e.comp q₀ = q := by
    ext x
    exact IsFractionRing.lift_algebraMap (A := Q) (K := E) (g := g.toRingHom) (Ideal.kerLiftAlg_injective q) _
  obtain ⟨p₀, rfl⟩ := descend E e q₀ hq
  have hp : RingHom.ker (e.comp p₀).toRingHom = RingHom.ker p₀ := by
    ext x
    exact e.injective.eq_iff' (map_zero e)
  rw [hp]
  let : (RingHom.ker p₀).IsPrime := RingHom.ker_isPrime p₀
  obtain ⟨a, fA, hiA, htA, hA⟩ := Geo.KrullAux.exists_noether ℂ (A ⧸ RingHom.ker p₀)
  obtain ⟨b, fB, hiB, htB, hB⟩ := Geo.KrullAux.exists_noether ℂ Q
  have htr := lift_trdeg_le_of_injective (Ideal.kerLiftAlg p₀) (Ideal.kerLiftAlg_injective p₀)
  let : Algebra.IsAlgebraic Q E := IsLocalization.isAlgebraic (R := Q) (S := E) (nonZeroDivisors Q)
  let : FaithfulSMul ℂ Q :=
    (faithfulSMul_iff_algebraMap_injective ℂ Q).mpr (algebraMap ℂ Q).injective
  have hE := trdeg_add_eq ℂ Q (A := E)
  rw [trdeg_eq_zero (R := Q) (A := E), add_zero] at hE
  rw [Geo.KrullAux.trdeg_eq_of_integral a fA hiA htA, ← hE, Geo.KrullAux.trdeg_eq_of_integral b fB hiB htB] at htr
  have hab : a ≤ b := by simpa using htr
  refine (show ringKrullDim (A ⧸ RingHom.ker p₀) ≤ ringKrullDim Q from ?_).trans
    (ringKrullDim_quotient_le (RingHom.ker q))
  rw [hA, hB]
  exact_mod_cast hab
variable {R : Type*} [CommRing R] [Algebra ℂ R]
set_option maxSynthPendingDepth 5

/-- Two affine complex parameter spaces have product coordinate ring given
by their tensor product. Restricting a point to the two factors gives its
two algebra maps into the test ring. -/
private def tensorChartPoints (A B : Type*) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B] :
    ((A ⊗[ℂ] B) →ₐ[ℂ] R) ≃ ((A →ₐ[ℂ] R) × (B →ₐ[ℂ] R)) :=
  Algebra.TensorProduct.liftEquiv.symm.trans (Equiv.subtypeUnivEquiv fun _ _ _ => Commute.all _ _)

/-- Evaluation on the variables identifies points of complex affine space
with ordered tuples of elements of the test ring. -/
private def affineChartPoints (σ : Type*) : (MvPolynomial σ ℂ →ₐ[ℂ] R) ≃ (σ → R) where
  toFun p i := p (X i)
  invFun x := aeval x
  left_inv _ := MvPolynomial.algHom_ext (fun _ => aeval_X ..)
  right_inv x := funext fun i => aeval_X x i

variable {n : ℕ}

/-- The support variables and the two tuples of punctual families are
independent on the endpoint parameter chart. -/
def parameters (μ ρ : Fin n → YoungDiagram) (b : Fin n → ℕ) :
    (Chart μ ρ b →ₐ[ℂ] R) ≃
      (Positions b → R) ×
      ((i : Fin n) → {I : punctualSpectrumFamilies (0 : Fin 2 → R) (μ i).size //
        MonomialBasisOf (μ i) I.val}) ×
      ((i : Fin n) → {I : punctualSpectrumFamilies (0 : Fin 2 → R) (ρ i).size //
        MonomialBasisOf (ρ i) I.val}) :=
  (tensorChartPoints _ _).trans (Equiv.prodCongr (affineChartPoints _)
    ((tensorChartPoints _ _).trans (Equiv.prodCongr (punctualProductChartPoints μ)
      (punctualProductChartPoints ρ))))

/-- Restore the zero vertical coordinates on the support of the added cycle. -/
def positions (b : Fin n → ℕ) (t : Positions b → R) (i : Fin n) (j : Fin 2) : R :=
  if j = 0 then t (.inl i) else if h : b i = 0 then t (.inr ⟨i,h⟩) else 0

/-- The two endpoint ideals given by translating punctual factors. -/
def families (μ ρ : Fin n → YoungDiagram) (b : Fin n → ℕ) (p : Chart μ ρ b →ₐ[ℂ] R) :=
  let t := parameters μ ρ b p
  (movingPunctualProduct (positions b t.1) (fun i => (t.2.1 i).val.val),
   movingPunctualProduct (positions b t.1) (fun i => (t.2.2 i).val.val))

/-- Endpoint families are compatible with extension of scalars. -/
theorem families_comp {S : Type*} [CommRing S] [Algebra ℂ S]
    (μ ρ : Fin n → YoungDiagram) (b : Fin n → ℕ) (p : Chart μ ρ b →ₐ[ℂ] R)
    (f : R →ₐ[ℂ] S) :
    families μ ρ b (f.comp p) = ((families μ ρ b p).1.map (MvPolynomial.map f.toRingHom),
      (families μ ρ b p).2.map (MvPolynomial.map f.toRingHom)) := by
  let t := parameters μ ρ b p
  let u := parameters μ ρ b (f.comp p)
  let tail : (punctualProductChart μ ⊗[ℂ] punctualProductChart ρ) →ₐ[ℂ] R :=
    p.comp Algebra.TensorProduct.includeRight
  have hP : positions b u.1 = fun i => f.toRingHom ∘ positions b t.1 i := by
    funext i j
    simp only [positions, Function.comp_apply]
    split_ifs <;> first | rfl | exact (map_zero f.toRingHom).symm
  have h₁ (i) : (u.2.1 i).val.val = (t.2.1 i).val.val.map (MvPolynomial.map f.toRingHom) :=
    punctualProductChartPoints_comp μ (tail.comp Algebra.TensorProduct.includeLeft) f i
  have h₂ (i) : (u.2.2 i).val.val = (t.2.2 i).val.val.map (MvPolynomial.map f.toRingHom) :=
    punctualProductChartPoints_comp ρ (tail.comp Algebra.TensorProduct.includeRight) f i
  simp only [families, show parameters μ ρ b p = t from rfl,
    show parameters μ ρ b (f.comp p) = u from rfl, map_movingPunctualProduct, hP, h₁, h₂]

/-- An ordered triple chart with added support on the axis descends to
the smaller parameter chart after forgetting its middle ideal. -/
theorem forget_middle (μ ν ρ : Fin n → YoungDiagram)
    (p : CycleStratumChartRing μ ν ρ →ₐ[ℂ] R)
    (hy : ∀ i, 0 < (ν i).size → (cycleStratumChartPoints μ ν ρ p).1 i 1 = 0) :
    ∃ q : Chart μ ρ (fun i => (ν i).size) →ₐ[ℂ] R,
      families μ ρ (fun i => (ν i).size) q =
        ((cycleStratumFamilyIdeals μ ν ρ p).1, (cycleStratumFamilyIdeals μ ν ρ p).2.2) := by
  let t := cycleStratumChartPoints μ ν ρ p
  let b := fun i => (ν i).size
  let x : Positions b → R := Sum.elim (fun i => t.1 i 0) (fun i => t.1 i.val 1)
  have hx : positions b x = t.1 := by
    funext i j
    fin_cases j
    · rfl
    · change (if h : b i = 0 then x (.inr ⟨i,h⟩) else 0) = t.1 i 1
      split
      · rfl
      · exact (hy i (Nat.pos_of_ne_zero ‹b i ≠ 0›)).symm
  refine ⟨(parameters μ ρ b).symm (x,t.2.1,t.2.2.2), ?_⟩
  unfold families
  rw [Equiv.apply_symm_apply]
  dsimp only
  rw [hx]
  rfl

/-- At a geometric point of a triple stratum, a shared position costs at
least one dimension in the closure of the endpoint pair. The added cycle
must be on the horizontal axis. No generic reducedness is required. -/
theorem endpoint_closure_lt {α γ : YoungDiagram} {F : Type} [Field F] [Algebra ℂ F]
    (z : PairChartRing α γ →ₐ[ℂ] F) (μ ν ρ : Fin n → YoungDiagram)
    (p : CycleStratumChartRing μ ν ρ →ₐ[ℂ] F)
    (hy : ∀ i, 0 < (ν i).size → (cycleStratumChartPoints μ ν ρ p).1 i 1 = 0)
    (hi : ((cycleStratumFamilyIdeals μ ν ρ p).1, (cycleStratumFamilyIdeals μ ν ρ p).2.2) =
      ((chartFamilyEquiv α (z.comp Algebra.TensorProduct.includeLeft)).val,
       (chartFamilyEquiv γ (z.comp Algebra.TensorProduct.includeRight)).val))
    (hs : ∀ i, (ρ i).size = (μ i).size + (ν i).size) (hp : ∀ i, 0 < (ρ i).size)
    (hc : ∃ i, 0 < (μ i).size ∧ 0 < (ν i).size) :
    ringKrullDim (PairChartRing α γ ⧸ RingHom.ker z.toRingHom) <
      ((2 * (∑ i, (μ i).size) + ∑ i, (ν i).size : ℕ) : WithBot ℕ∞) := by
  obtain ⟨q,hq⟩ := forget_middle μ ν ρ p hy
  let b := fun i => (ν i).size
  let : Algebra.FiniteType ℂ (PairChartRing α γ) :=
    Algebra.FiniteType.trans (S := ChartRing α) inferInstance inferInstance
  let : Algebra.FiniteType ℂ (punctualProductChart μ ⊗[ℂ] punctualProductChart ρ) :=
    Algebra.FiniteType.trans (S := punctualProductChart μ) inferInstance inferInstance
  let : Algebra.FiniteType ℂ (Chart μ ρ b) :=
    Algebra.FiniteType.trans (S := MvPolynomial (Positions b) ℂ) inferInstance inferInstance
  refine (ringKrullDim_ker_le_of_descent z q ?_).trans_lt (shared_lt μ ρ b hs hp hc)
  intro E _ _ e q₀ he
  let := e.toAlgebra
  have : IsScalarTower ℂ E F := IsScalarTower.of_algebraMap_eq (fun x => (e.commutes x).symm)
  have hh := hq.trans hi
  rw [← he, families_comp] at hh
  obtain ⟨a,ha⟩ := exists_chartPoint_of_field_extension
    (z.comp Algebra.TensorProduct.includeLeft) _ (congrArg Prod.fst hh)
  obtain ⟨c,hc'⟩ := exists_chartPoint_of_field_extension
    (z.comp Algebra.TensorProduct.includeRight) _ (congrArg Prod.snd hh)
  let u := (tensorChartPoints (R := E) (ChartRing α) (ChartRing γ)).symm (a,c)
  have hu := (tensorChartPoints (R := E) (ChartRing α) (ChartRing γ)).apply_symm_apply (a,c)
  refine ⟨u, Algebra.TensorProduct.ext ?_ ?_⟩
  · rw [AlgHom.comp_assoc, show u.comp Algebra.TensorProduct.includeLeft = a from
      congrArg Prod.fst hu]
    exact ha
  · change (e.comp u).comp Algebra.TensorProduct.includeRight = z.comp Algebra.TensorProduct.includeRight
    rw [AlgHom.comp_assoc, show u.comp Algebra.TensorProduct.includeRight = c from
      congrArg Prod.snd hu]
    exact hc'

end
end UnionCorr.Horizontal
