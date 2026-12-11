import StanleyConj.UnionPunctualChart
import StanleyConj.GeoKrullProofs
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Affine parameter charts for cycle addition

For each ordered support point choose three punctual monomial charts, one
for each input and one for the output. Their tensor product with the affine
space of support coordinates gives the parameter chart before removing the
diagonals. The product dimension theorem reduces its Krull dimension estimate
to the punctual estimates in Briançon, Corollaire V.3.3. Compare the separation
of moving points and punctual factors in Haiman, Lemma 3.3.4.
-/

open MvPolynomial
open scoped TensorProduct

namespace UnionCorr.Isospectral
noncomputable section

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

/-- Coordinate algebra of the product of the origin-punctual charts of
shapes `ρ i`. With no support points the product is the base point. -/
def punctualProductChart : {k : ℕ} → (Fin k → YoungDiagram) → CommAlgCat.{0} ℂ
  | 0, _ => CommAlgCat.of ℂ ℂ
  | k+1, ρ => CommAlgCat.of ℂ
      (PunctualChartRing (ρ 0) ⊗[ℂ] (punctualProductChart (fun i : Fin k => ρ i.succ)))

/-- The iterated product of punctual chart algebras is of finite type over
the complex numbers, including the empty product. -/
instance punctualProductChart_finiteType {k : ℕ} (ρ : Fin k → YoungDiagram) :
    Algebra.FiniteType ℂ (punctualProductChart ρ) := by
  induction k with
  | zero => exact inferInstanceAs (Algebra.FiniteType ℂ ℂ)
  | succ k ih =>
    let T := punctualProductChart (fun i : Fin k => ρ i.succ)
    let : Algebra.FiniteType ℂ T := ih _
    change Algebra.FiniteType ℂ (PunctualChartRing (ρ 0) ⊗[ℂ] T)
    exact Algebra.FiniteType.trans (S := PunctualChartRing (ρ 0)) inferInstance inferInstance

/-- Points of an iterated product chart are tuples of punctual families
at the origin equipped with the specified monomial-basis conditions. -/
def punctualProductChartPoints {k : ℕ} (ρ : Fin k → YoungDiagram) :
    (punctualProductChart ρ →ₐ[ℂ] R) ≃
      ((i : Fin k) → {I : punctualSpectrumFamilies (0 : Fin 2 → R) (ρ i).size //
        MonomialBasisOf (ρ i) I.val}) := by
  induction k with
  | zero =>
    exact ⟨fun _ i => i.elim0, fun _ => Algebra.ofId ℂ R,
      fun _ => Subsingleton.elim (_ : ℂ →ₐ[ℂ] R) _, fun _ => Subsingleton.elim _ _⟩
  | succ k ih =>
    exact (tensorChartPoints _ _).trans ((Equiv.prodCongr (punctualChartFamilyEquiv (ρ 0))
      (ih (fun i => ρ i.succ))).trans (Fin.consEquiv (fun i => {I : punctualSpectrumFamilies (0 : Fin 2 → R) (ρ i).size // MonomialBasisOf (ρ i) I.val})))

/-- The coordinate algebra for the moving ordered support points and three
products of origin-punctual charts. Distinctness of the support sections
will restrict the moving points to an open subset of this affine space. -/
abbrev CycleStratumChartRing {k : ℕ} (μ ν ρ : Fin k → YoungDiagram) :=
  MvPolynomial (Fin k × Fin 2) ℂ ⊗[ℂ]
    ((punctualProductChart μ) ⊗[ℂ] ((punctualProductChart ν) ⊗[ℂ] (punctualProductChart ρ)))

/-- The parameters of a stratum chart over a complex algebra are its
ordered support coordinates and the three tuples of punctual families.
The residue-distinct condition concerns only the support coordinates. -/
def cycleStratumChartPoints {k : ℕ} (μ ν ρ : Fin k → YoungDiagram) :
    (CycleStratumChartRing μ ν ρ →ₐ[ℂ] R) ≃
      (Fin k → Fin 2 → R) ×
      ((i : Fin k) → {I : punctualSpectrumFamilies (0 : Fin 2 → R) (μ i).size // MonomialBasisOf (μ i) I.val}) ×
      ((i : Fin k) → {I : punctualSpectrumFamilies (0 : Fin 2 → R) (ν i).size // MonomialBasisOf (ν i) I.val}) ×
      ((i : Fin k) → {I : punctualSpectrumFamilies (0 : Fin 2 → R) (ρ i).size // MonomialBasisOf (ρ i) I.val}) :=
  (tensorChartPoints _ _).trans (Equiv.prodCongr
    ((affineChartPoints _).trans (Equiv.curry _ _ _))
    ((tensorChartPoints _ _).trans (Equiv.prodCongr (punctualProductChartPoints μ)
      ((tensorChartPoints _ _).trans (Equiv.prodCongr (punctualProductChartPoints ν)
        (punctualProductChartPoints ρ))))))

/-- The dimension of a product of two finite-type complex parameter charts
is at most the sum of their dimensions. The empty scheme also satisfies this
bound. For nonempty factors this is the product dimension formula proved
in `Geo.KrullAux.ringKrullDim_tensorProduct` by Noether normalization. -/
private theorem ringKrullDim_tensor_le (A B : Type*) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B] :
    ringKrullDim (A ⊗[ℂ] B) ≤ ringKrullDim A + ringKrullDim B := by
  rcases subsingleton_or_nontrivial (A ⊗[ℂ] B) with h | h
  · rw [ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  · let := (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] B).toRingHom.domain_nontrivial
    let := (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] A ⊗[ℂ] B).toRingHom.domain_nontrivial
    exact (Geo.KrullAux.ringKrullDim_tensorProduct ℂ A B).le

/-- A finite product of punctual charts has dimension bounded by the sum
of the dimensions of its factors. This is a bound on prime chains in the
coordinate ring, valid for the full spectrum equations. -/
theorem ringKrullDim_punctualProductChart_le {k : ℕ} (ρ : Fin k → YoungDiagram) :
    ringKrullDim (punctualProductChart ρ) ≤ ∑ i, ringKrullDim (PunctualChartRing (ρ i)) := by
  induction k with
  | zero =>
    change ringKrullDim ℂ ≤ _
    simp [ringKrullDim_eq_zero_of_field]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    exact (ringKrullDim_tensor_le _ _).trans (add_le_add_right (ih (fun i => ρ i.succ)) _)

/-- On a parameter chart the moving support coordinates contribute at most
`2k` and the three sets of punctual factors contribute the sum of their
individual Krull dimensions. -/
theorem ringKrullDim_cycleStratumChart_le {k : ℕ} (μ ν ρ : Fin k → YoungDiagram) :
    ringKrullDim (CycleStratumChartRing μ ν ρ) ≤
      (2 * k : ℕ) + ((∑ i, ringKrullDim (PunctualChartRing (μ i))) +
        ((∑ i, ringKrullDim (PunctualChartRing (ν i))) + ∑ i, ringKrullDim (PunctualChartRing (ρ i)))) := by
  let A := punctualProductChart μ
  let B := punctualProductChart ν
  let C := punctualProductChart ρ
  let : Algebra.FiniteType ℂ (B ⊗[ℂ] C) := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  let : Algebra.FiniteType ℂ (A ⊗[ℂ] (B ⊗[ℂ] C)) := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have h := ringKrullDim_tensor_le (MvPolynomial (Fin k × Fin 2) ℂ) (A ⊗[ℂ] (B ⊗[ℂ] C))
  rw [Geo.KrullAux.ringKrullDim_mvPolynomial_field] at h
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] at h
  rw [Nat.mul_comm 2 k]
  exact h.trans (add_le_add_right ((ringKrullDim_tensor_le A _).trans (add_le_add
    (ringKrullDim_punctualProductChart_le μ) ((ringKrullDim_tensor_le B C).trans (add_le_add
      (ringKrullDim_punctualProductChart_le ν) (ringKrullDim_punctualProductChart_le ρ))))) _)

/-- If each reduced punctual Hilbert–Chow chart of length at least two has
dimension at most its length minus one, the parameter scheme for a
profile of total length `N` has Krull dimension at most `2N - c`, where
`c` counts support points shared by the inputs. The output length at each
point must be the positive sum of the two input lengths. The geometric
input for positive lengths is [Briançon, Corollaire V.3.3](https://doi.org/10.1007/BF01390164). -/
theorem ringKrullDim_cycleStratumChart_le_of_punctual {k : ℕ} (μ ν ρ : Fin k → YoungDiagram)
    (hout : ∀ i, (ρ i).size = (μ i).size + (ν i).size) (hpos : ∀ i, 0 < (ρ i).size)
    (hdim : ∀ σ ∈ Set.range μ ∪ Set.range ν ∪ Set.range ρ, 2 ≤ σ.size →
      ringKrullDim (ReducedChartRing σ ⧸ (Ideal.radical (R := ReducedChartRing σ) (originChowFibreIdeal σ))) ≤
        ((σ.size - 1 : ℕ) : WithBot ℕ∞)) :
    ringKrullDim (CycleStratumChartRing μ ν ρ) ≤
      ((2 * (∑ i, (ρ i).size) -
        (Finset.univ.filter (fun i => 0 < (μ i).size ∧ 0 < (ν i).size)).card : ℕ) : WithBot ℕ∞) := by
  have bound (γ : Fin k → YoungDiagram) (hγ : Set.range γ ⊆ Set.range μ ∪ Set.range ν ∪ Set.range ρ) :
      (∑ i, ringKrullDim (PunctualChartRing (γ i))) ≤ ((∑ i, ((γ i).size - 1) : ℕ) : WithBot ℕ∞) := by
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hs : 2 ≤ (γ i).size
    · exact (ringKrullDim_punctualChart_eq_chow (γ i)).le.trans (hdim _ (hγ ⟨i, rfl⟩) hs)
    · exact (ringKrullDim_punctualChart_le_zero (γ i) (by omega)).trans (by positivity)
  have hm := bound μ (Set.Subset.trans Set.subset_union_left Set.subset_union_left)
  have hn := bound ν (Set.Subset.trans Set.subset_union_right Set.subset_union_left)
  have hr := bound ρ Set.subset_union_right
  have ht := cycleStratum_parameterCount_add_shared (fun i => (μ i).size) (fun i => (ν i).size)
    (fun i => hout i ▸ hpos i)
  simp only [← hout, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id] at ht
  refine (ringKrullDim_cycleStratumChart_le μ ν ρ).trans
    ((add_le_add_right (add_le_add hm (add_le_add hn hr)) _).trans ?_)
  have count : 2*k + ((∑ i, ((μ i).size - 1)) + ((∑ i, ((ν i).size - 1)) + ∑ i, ((ρ i).size - 1))) =
      2 * (∑ i, (ρ i).size) - (Finset.univ.filter (fun i => 0 < (μ i).size ∧ 0 < (ν i).size)).card := by
    rw [Nat.mul_comm 2 k]
    omega
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : WithBot ℕ∞)) count |>.le

/-- The parameter chart for a simple combined spectrum has dimension at
most twice the number of support points, unconditionally. The three
punctual chart factors at each point have length at most one. -/
theorem ringKrullDim_cycleStratumChart_simple_le {k : ℕ} (μ ν ρ : Fin k → YoungDiagram)
    (hout : ∀ i, (ρ i).size = (μ i).size + (ν i).size) (hs : ∀ i, (ρ i).size = 1) :
    ringKrullDim (CycleStratumChartRing μ ν ρ) ≤ ((2 * k : ℕ) : WithBot ℕ∞) := by
  have h := ringKrullDim_cycleStratumChart_le_of_punctual μ ν ρ hout (fun i => by rw [hs i]; decide)
    (by
      intro σ hσ hh
      rcases hσ with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) <;> have := hout i <;> have := hs i <;> omega)
  have hc : (∑ i, (ρ i).size) = k := by simp [hs]
  rw [hc] at h
  exact h.trans (Nat.cast_le.mpr (Nat.sub_le ..))

/-- Every tuple of punctual ideals over a complex extension field is
represented by a point of one product chart with matching lengths. Choosing
the monomial charts independently introduces no compatibility conditions. -/
private theorem exists_punctualChartTuple {F : Type*} [Field F] [Algebra ℂ F] {k : ℕ}
    (m : Fin k → ℕ) (J : (i : Fin k) → punctualSpectrumFamilies (0 : Fin 2 → F) (m i)) :
    ∃ (μ : Fin k → YoungDiagram)
      (A : (i : Fin k) → {I : punctualSpectrumFamilies (0 : Fin 2 → F) (μ i).size // MonomialBasisOf (μ i) I.val}),
      ∀ i, (μ i).size = m i ∧ (A i).val.val = (J i).val := by
  choose μ p hm hp using fun i => exists_punctualChartPoint (J i)
  exact ⟨μ, fun i => punctualChartFamilyEquiv (μ i) (p i), fun i => ⟨hm i, hp i⟩⟩

/-- The affine parameter charts cover the triples with a fixed ordered
configuration and additive spectra on field-valued points. The representing
point recovers the support coordinates and the three translated punctual
ideals from the disjoint decomposition. This includes zero input factors. -/
theorem exists_cycleStratumChartPoint {F : Type*} [Field F] [Algebra ℂ F] {k : ℕ}
    (a b : Fin k → ℕ) (P : distinctSupportSections F k)
    (I₁ : groupedSpectrumFamilies P.val a) (I₂ : groupedSpectrumFamilies P.val b)
    (I : groupedSpectrumFamilies P.val (fun i => a i + b i)) :
    let data := cycleStratumFamiliesEquiv a b ⟨P, I₁, I₂, I⟩
    ∃ (μ ν ρ : Fin k → YoungDiagram) (p : CycleStratumChartRing μ ν ρ →ₐ[ℂ] F),
      let params := cycleStratumChartPoints μ ν ρ p
      params.1 = P.val ∧ ∀ i, (μ i).size = a i ∧ (ν i).size = b i ∧ (ρ i).size = a i + b i ∧
        (params.2.1 i).val.val = (data.2.1 i).val ∧ (params.2.2.1 i).val.val = (data.2.2.1 i).val ∧
        (params.2.2.2 i).val.val = (data.2.2.2 i).val := by
  let data := cycleStratumFamiliesEquiv a b ⟨P, I₁, I₂, I⟩
  obtain ⟨μ, A, ha⟩ := exists_punctualChartTuple a data.2.1
  obtain ⟨ν, B, hb⟩ := exists_punctualChartTuple b data.2.2.1
  obtain ⟨ρ, C, hc⟩ := exists_punctualChartTuple _ data.2.2.2
  let e := cycleStratumChartPoints (R := F) μ ν ρ
  let params := (P.val, A, B, C)
  refine ⟨μ, ν, ρ, e.symm params, ?_⟩
  dsimp only
  change (e (e.symm params)).1 = _ ∧ _
  simp only [show cycleStratumChartPoints (R := F) μ ν ρ = e from rfl, e.apply_symm_apply]
  exact ⟨rfl, fun i => ⟨(ha i).1, (hb i).1, (hc i).1, (ha i).2, (hb i).2, (hc i).2⟩⟩

end
end UnionCorr.Isospectral
