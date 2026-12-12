import StanleyConj.UnionFamilyRecovery
import StanleyConj.UnionFibreFrobenius
import StanleyConj.UnionFibreIncidence

/-!
# The ordered family with two labels

The linear power sums determine the coordinates of the second label from
the first label and the two multiplication traces. Over a reduced Hilbert
chart, contraction to the first label then identifies the entire ordered
algebra with the tautological plane algebra, including after nonreduced
base change. This computes the fibres in degree two in Haiman (2001),
§3.9, equations (53)–(56).
-/

open MvPolynomial
namespace UnionCorr.Isospectral
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R] [Algebra ℂ R] {μ : YoungDiagram}
local notation "I" => orderedSpectrumFibreIdeal μ (Fin 2)
local notation "Q" => fun (p : ChartRing μ →ₐ[ℂ] R) => Ideal.Quotient.mkₐ R (I p)

/-- The sum of the two coordinates in either direction is the corresponding
scalar multiplication trace on the tautological algebra, over any chart base. -/
theorem twoLabel_coordinate_sum (p : ChartRing μ →ₐ[ℂ] R) (d : Fin 2) :
    Q p (X (0,d)) + Q p (X (1,d)) =
      algebraMap R _ (ChartBasis.ev (chartHomEquiv μ p).2 (X d)).trace := by
  have he := orderedSpectrumFibre_powerSum_eq_trace (ι := Fin 2) p (Finsupp.single d 1)
  simpa only [multisymmetricPowerSum, Fin.sum_univ_two, labelledMonomial, show monomial (Finsupp.single d 1) (1 : R) = X d from rfl, rename_X, map_add,
    Ideal.Quotient.mkₐ_eq_mk] using he

/-- Projection to the first label generates the whole ordered algebra on two
labels. Each second-label generator is a scalar trace minus its first-label
counterpart. This surjectivity holds over every affine chart base. -/
theorem twoLabel_first_surjective (p : ChartRing μ →ₐ[ℂ] R) :
    Function.Surjective ((Q p).comp (rename (Prod.mk (0 : Fin 2)))) := by
  let L := (Q p).comp (rename (Prod.mk (0 : Fin 2)))
  intro y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  change Q p f ∈ Set.range L
  change Q p f ∈ L.range
  have hX (i d : Fin 2) : Q p (X (i,d)) ∈ L.range := by
    fin_cases i
    · exact ⟨X d, by simp [L]⟩
    · change Q p (X (1,d)) ∈ L.range
      have he := twoLabel_coordinate_sum p d
      rw [eq_sub_of_add_eq' he]
      exact L.range.sub_mem (L.range.algebraMap_mem _) ⟨X d, by simp [L]⟩
  induction f using MvPolynomial.induction_on with
  | C a => simpa only [C_eq_algebraMap, AlgHom.commutes] using L.range.algebraMap_mem a
  | add f g hf hg => rw [map_add]; exact L.range.add_mem hf hg
  | mul_X f i hf => rw [map_mul]; exact L.range.mul_mem hf (hX i.1 i.2)

/-- For two boxes, ordering both labels gives the tautological plane algebra
by evaluation at the first label. The chart map must kill the nilradical of
the Hilbert chart. The test ring may have nilpotents. -/
def twoLabelPlaneEquiv (p : ChartRing μ →ₐ[ℂ] R) (hs : μ.size = 2)
    (hp : (⊥ : Ideal (ChartRing μ)).radical ≤ RingHom.ker p.toRingHom) :
    (MvPolynomial (Fin 2) R ⧸ (chartFamilyEquiv μ p).1) ≃ₐ[R]
      (MvPolynomial (Fin 2 × Fin 2) R ⧸ I p) := by
  let L := (Q p).comp (rename (Prod.mk (0 : Fin 2)))
  have hc : (chartFamilyEquiv μ p).1 = RingHom.ker L.toRingHom := by
    let e : Fin 2 ≃ Cell μ := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe]; exact hs.symm)
    rw [← comap_orderedSpectrumFibreIdeal_eq_on_family p hp (e 0)]
    ext f
    change rename (Prod.mk (e 0)) f ∈ orderedSpectrumFibreIdeal μ (Cell μ) p ↔
      Q p (rename (Prod.mk (0 : Fin 2)) f) = 0
    rw [Ideal.Quotient.mkₐ_eq_mk, ← map_rename_orderedSpectrumFibreIdeal e p,
      Ideal.Quotient.eq_zero_iff_mem]
    have he : rename (e.prodCongr (Equiv.refl (Fin 2))) (rename (Prod.mk (0 : Fin 2)) f) =
        rename (Prod.mk (e 0)) f := by rw [rename_rename]; rfl
    rw [← he]
    exact Ideal.apply_mem_of_equiv_iff (f := (renameEquiv R (e.prodCongr (Equiv.refl (Fin 2)))).toRingEquiv)
  exact (Ideal.quotientEquivAlgOfEq R hc).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := L) (twoLabel_first_surjective p))

/-- The two-label algebra equivalence takes every polynomial in the plane
coordinates to the same polynomial on the first label. -/
theorem twoLabelPlaneEquiv_mk (p : ChartRing μ →ₐ[ℂ] R) (hs : μ.size = 2)
    (hp : (⊥ : Ideal (ChartRing μ)).radical ≤ RingHom.ker p.toRingHom) (f : MvPolynomial (Fin 2) R) :
    twoLabelPlaneEquiv p hs hp (Ideal.Quotient.mk _ f) = Q p (rename (Prod.mk (0 : Fin 2)) f) := by
  rfl

/-- On any two-box chart family factoring through the reduction, first-label
cell monomials give a free basis of the ordered algebra, even at collisions. -/
def twoLabelFibreBasis (p : ChartRing μ →ₐ[ℂ] R) (hs : μ.size = 2)
    (hp : (⊥ : Ideal (ChartRing μ)).radical ≤ RingHom.ker p.toRingHom) :
    Module.Basis (Cell μ) R (MvPolynomial (Fin 2 × Fin 2) R ⧸ I p) :=
  (Module.Basis.mk (chartFamilyEquiv μ p).2.1 (chartFamilyEquiv μ p).2.2.ge).map
    (twoLabelPlaneEquiv p hs hp).toLinearEquiv

/-- The basis element at cell `(i,j)` is the monomial `x₀^j y₀^i` in
the coordinates of the first ordered label. -/
theorem twoLabelFibreBasis_apply (p : ChartRing μ →ₐ[ℂ] R) (hs : μ.size = 2)
    (hp : (⊥ : Ideal (ChartRing μ)).radical ≤ RingHom.ker p.toRingHom) (c : Cell μ) :
    twoLabelFibreBasis p hs hp c = Q p (rename (Prod.mk (0 : Fin 2)) (cellMono c.1)) := by
  rw [twoLabelFibreBasis, Module.Basis.map_apply, Module.Basis.mk_apply]
  exact twoLabelPlaneEquiv_mk p hs hp (cellMono c.1)

/-- At the monomial chart point the second label has the negative of the
first label's coordinates. Multiplication by either plane variable shifts
every cell out of its diagonal entry, so both multiplication traces vanish. -/
theorem twoLabel_monomial_coordinate_neg (μ : YoungDiagram) (d : Fin 2) :
    Ideal.Quotient.mk (orderedSpectrumFibreIdeal μ (Fin 2) (monomialChartPoint μ)) (X (1,d)) =
      -Ideal.Quotient.mk (orderedSpectrumFibreIdeal μ (Fin 2) (monomialChartPoint μ)) (X (0,d)) := by
  have htr (a : Dir) : (mulMat μ (0 : ChartVar μ → ℂ) a).trace = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    have hn : c.1 ≠ step a c.1 := by
      cases a
      · exact fun h => Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg Prod.snd h)
      · exact fun h => Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg Prod.fst h)
    simp [Matrix.diag_apply, mulMat, hn]
  have ht (a : Dir) :
      (ChartBasis.ev (chartHomEquiv μ (monomialChartPoint μ)).2 (ChartBasis.dirVar a)).trace = 0 := by
    rw [ChartBasis.ev_dirVar]
    simpa [monomialChartPoint] using htr a
  have he := twoLabel_coordinate_sum (monomialChartPoint μ) d
  have hd : (ChartBasis.ev (chartHomEquiv μ (monomialChartPoint μ)).2 (X d)).trace = 0 := by
    fin_cases d
    · exact ht .x
    · exact ht .y
  rw [hd, map_zero] at he
  exact eq_neg_of_add_eq_zero_right he

/-- On the ordered monomial fibre with two labels, permuting the first-label
coordinate fixes it or negates it according as the permutation fixes or
exchanges the labels. Plane scaling contributes the weight of the direction. -/
theorem twoLabel_monomial_action_coordinate (μ : YoungDiagram) (t : PlaneTorus)
    (g : Equiv.Perm (Fin 2)) (d : Fin 2) :
    orderedMonomialFibreAction μ t g (Ideal.Quotient.mk (orderedSpectrumFibreIdeal μ (Fin 2) (monomialChartPoint μ)) (X (0,d))) =
      ((if g 0 = 0 then (1 : ℂ) else -1) * (t d : ℂ)) •
        Ideal.Quotient.mk (orderedSpectrumFibreIdeal μ (Fin 2) (monomialChartPoint μ)) (X (0,d)) := by
  rw [orderedMonomialFibreAction_X]
  by_cases h : g 0 = 0
  · simp [h]
  · have h1 : g 0 = 1 := by omega
    simp [h1, twoLabel_monomial_coordinate_neg]

/-- The two-box fixed-fibre character is the sum of its cell weights.
If the labels are exchanged, each cell also contributes the sign of its
total monomial degree. This computes the trace appearing in Haiman's
Frobenius formula (2001, §3.9, equation (53)) before averaging over labels. -/
theorem twoLabel_monomial_character (μ : YoungDiagram) (hs : μ.size = 2)
    (t : PlaneTorus) (g : Equiv.Perm (Fin 2)) :
    orderedMonomialFibreCharacter μ t g =
      ∑ c : Cell μ, ((if g 0 = 0 then (1 : ℂ) else -1) * (t 0 : ℂ)) ^ c.1.2 *
        ((if g 0 = 0 then (1 : ℂ) else -1) * (t 1 : ℂ)) ^ c.1.1 := by
  let p := monomialChartPoint μ
  have hp : (⊥ : Ideal (ChartRing μ)).radical ≤ RingHom.ker p.toRingHom := by
    intro a ⟨n, hn⟩
    change p a = 0
    exact ((IsNilpotent.map (⟨n, Ideal.mem_bot.mp hn⟩ : IsNilpotent a) p.toRingHom)).eq_zero
  let B := twoLabelFibreBasis p hs hp
  let w := fun d : Fin 2 => (if g 0 = 0 then (1 : ℂ) else -1) * (t d : ℂ)
  have he (c : Cell μ) : orderedMonomialFibreAction μ t g (B c) =
      (w 0 ^ c.1.2 * w 1 ^ c.1.1) • B c := by
    simp only [B, twoLabelFibreBasis_apply, cellMono, map_mul, map_pow, rename_X,
      Ideal.Quotient.mkₐ_eq_mk, p, twoLabel_monomial_action_coordinate, w, smul_pow,
      smul_mul_smul_comm]
  rw [orderedMonomialFibreCharacter, LinearMap.trace_eq_matrix_trace ℂ B]
  apply Finset.sum_congr rfl
  intro c _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change B.repr (orderedMonomialFibreAction μ t g (B c)) c = _
  rw [he, map_smul, B.repr_self]
  by_cases h : g 0 = 0 <;> simp [w, h]

end
end UnionCorr.Isospectral
