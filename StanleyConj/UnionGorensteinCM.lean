import StanleyConj.UnionKernelUnion
import StacksFrontier.RingTheory.Depth.AlgebraMap
import StacksFrontier.RingTheory.Depth.Dimension

/-!
# Cohen–Macaulayness from the length of the ordered resolution

We use the local depth estimate already proved for the ordered complex.
A lower bound for heights of all support primes gives the opposite bound
on dimension, including at nonclosed points.
-/

open CategoryTheory HomologicalComplex IsLocalRing RingTheory.Sequence
namespace UnionCorr.Isospectral
noncomputable section

variable {R : Type} [CommRing R]

/-- If the primes in a module's support have height at least `c` in
an ambient local ring of dimension `d`, the support has dimension at
most `d - c`. This uses only the height and coheight inequality. -/
theorem supportDim_le_of_height [IsLocalRing R] (M : Type) [AddCommGroup M] [Module R M]
    {d c : ℕ} (hd : (d : WithBot ℕ∞) = ringKrullDim R)
    (hh : ∀ q ∈ Module.support R M, (c : ℕ∞) ≤ q.asIdeal.height) :
    Module.supportDim R M ≤ (↑(d - c) : WithBot ℕ∞) := by
  rw [Module.supportDim, Order.krullDim_eq_iSup_coheight]
  apply iSup_le
  intro q
  have ht : (c : ℕ∞) + Order.coheight q ≤ d := by
    have h := hh q.val q.property
    rw [PrimeSpectrum.height_eq_orderHeight] at h
    have hw := Order.coheight_le_coheight_apply_of_strictMono
      (fun x : Module.support R M => x.val) (fun _ _ h => h) q
    refine (add_le_add h hw).trans ?_
    rw [ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty] at hd
    have hle := le_iSup (fun x : PrimeSpectrum R => Order.height x + Order.coheight x) q.val
    exact hle.trans_eq (WithBot.coe_eq_coe.mp (show (↑(d : ℕ∞) : WithBot ℕ∞) = _ from hd)).symm
  have hc : Order.coheight q ≤ (↑(d - c) : ℕ∞) := by
    apply (ENat.add_le_add_iff_left (ENat.natCast_ne_top c)).mp
    exact ht.trans (by exact_mod_cast (show d ≤ c + (d - c) by omega))
  exact WithBot.coe_le_coe.mpr hc

/-- A nonzero quotient of a regular local ring resolved in degrees
`0,…,c` by finite projective modules is Cohen–Macaulay of codimension `c`
if each prime on its support has height at least `c`. Depth in the
conclusion is computed over the quotient ring itself. -/
theorem quotient_cm_of_resolution [IsRegularLocalRing R]
    (J : Ideal R) [IsLocalRing (R ⧸ J)]
    (P : ProjectiveResolution (ModuleCat.of R (R ⧸ J))) (c : ℕ)
    (hfin : ∀ i, Module.Finite R (P.complex.X i))
    (hb : ∀ i, c < i → Limits.IsZero (P.complex.X i))
    (hh : ∀ q ∈ Module.support R (R ⧸ J), (c : ℕ∞) ≤ q.asIdeal.height) :
    Module.IsMaximalCohenMacaulay (R ⧸ J) (R ⧸ J) ∧
      ringKrullDim (R ⧸ J) + c = ringKrullDim R := by
  obtain ⟨rs,hm,hr,hd⟩ := exists_regularParameters R
  let q : PrimeSpectrum R := closedPoint R
  have hq : q ∈ Module.support R (R ⧸ J) := by
    rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
    exact le_maximalIdeal (Ideal.Quotient.nontrivial_iff.mp inferInstance)
  have hc : c ≤ rs.length := by
    have h := (WithBot.coe_le_coe.mpr (hh q hq)).trans
      ((show (q.asIdeal.height : WithBot ℕ∞) ≤ ringKrullDim R by
        rw [PrimeSpectrum.height_eq_orderHeight]
        exact Order.height_le_krullDim q).trans_eq hd.symm)
    exact_mod_cast h
  have hf (i : ℕ) (hi : 0 < i) : IsFiniteLength R (P.complex.homology i) := by
    have : Subsingleton (P.complex.homology i) := ModuleCat.isZero_iff_subsingleton.mp
      ((P.complex.exactAt_iff_isZero_homology i).mp (by cases i with
        | zero => omega
        | succ n => exact P.complex_exactAt_succ n))
    exact .of_subsingleton
  have hflat (i : ℕ) (_ : i ≤ c) : Module.Flat R (P.complex.X i) := by
    let := P.projective i
    let := ModuleCat.projective_of_module_projective (P.complex.X i)
    infer_instance
  let e : P.complex.homology 0 ≃ₗ[R] (R ⧸ J) :=
    (isoOfQuasiIsoAt P.π 0 ≪≫ singleObjHomologySelfIso _ _ _).toLinearEquiv
  obtain ⟨s,hs,hm',hr'⟩ := (kernel_acyclicity_of_flat_terms P.complex c rs hm hr hc hb hf
    (fun i _ => hfin i) hflat).2 e.toEquiv.nontrivial
  have hlow := Module.le_depth_of_isRegular (maximalIdeal R) hm' ((e.isRegular_congr s).mp hr')
  have hsurj : Function.Surjective (algebraMap R (R ⧸ J)) := Ideal.Quotient.mk_surjective
  rw [hs, Module.depth_eq_depth_map_algebraMap hsurj,
      map_maximalIdeal_of_surjective _ hsurj] at hlow
  have hup := supportDim_le_of_height _ hd hh
  rw [Module.supportDim_quotient_eq_ringKrullDim] at hup
  have hdq := Module.depth_le_ringKrullDim (R ⧸ J)
  have hl : (↑(rs.length - c) : WithBot ℕ∞) ≤
      (Module.depth (R ⧸ J) (maximalIdeal (R ⧸ J)) (R ⧸ J) : WithBot ℕ∞) := WithBot.coe_le_coe.mpr hlow
  refine ⟨le_antisymm hdq (hup.trans hl), ?_⟩
  rw [le_antisymm hup (hl.trans hdq), ← Nat.cast_add, Nat.sub_add_cancel hc, hd]

end
end UnionCorr.Isospectral
