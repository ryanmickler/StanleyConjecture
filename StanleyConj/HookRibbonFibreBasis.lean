import StanleyConj.HookRibbonSection

/-!
# Simultaneous normal form for a circular complex

Codex, `bdd_hook_germ.md` at `52e4bc7`, §4, uses independent changes of
basis on the two spaces of a circular complex. We construct them by
splitting each kernel along the opposite image and lifting a basis of the
range. Both spaces are then identified with the product of the two images
and a common space of dimension `p - r - s`.
-/

noncomputable section

namespace SymFun.HookRibbon.Fibre

open Module LinearMap

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
variable {p n : ℕ}

/-- A subspace of the kernel splits off from it, with a prescribed dimension
for the complementary summand. The equivalence restricts to the inclusion. -/
theorem split_kernel (S T : Submodule ℂ E) (h : T ≤ S)
    (hd : finrank ℂ T + n = finrank ℂ S) :
    ∃ e : (T × (Fin n → ℂ)) ≃ₗ[ℂ] S, ∀ y : T, (e (y, 0) : E) = y := by
  let i := Submodule.inclusion h
  let j := LinearEquiv.ofInjective i (Submodule.inclusion_injective h)
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (range i)
  let k := (range i).prodEquivOfIsCompl Q hQ
  have hdim := k.finrank_eq
  rw [finrank_prod, ← j.finrank_eq, ← hd] at hdim
  let l : (Fin n → ℂ) ≃ₗ[ℂ] Q :=
    LinearEquiv.ofFinrankEq _ _ (by simpa using (Nat.add_left_cancel hdim).symm)
  refine ⟨(j.prodCongr l).trans k, fun y => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, map_zero]
  change ((i y + (0 : Q).val : S) : E) = y
  rw [Submodule.coe_zero, add_zero]
  rfl

/-- For `T ≤ ker f`, choose three blocks lifting the range, including `T`
unchanged, and filling the rest of the kernel. -/
theorem split_map (f : E →ₗ[ℂ] E) (T : Submodule ℂ E) (h : T ≤ ker f)
    (hd : finrank ℂ (range f) + finrank ℂ T + n = finrank ℂ E) :
    ∃ e : (range f × T × (Fin n → ℂ)) ≃ₗ[ℂ] E,
      (∀ x, f (e x) = x.1.val) ∧ (∀ y : T, e (0, y, 0) = y) := by
  have hr := f.finrank_range_add_finrank_ker
  obtain ⟨k, hk⟩ := split_kernel (ker f) T h (n := n) (by omega)
  obtain ⟨l, hl⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have hlift (x : range f) : f (l x) = x := by
    exact congrArg Subtype.val (DFunLike.congr_fun hl x)
  let L := l.coprod ((ker f).subtype.comp k.toLinearMap)
  have happ (x : range f × T × (Fin n → ℂ)) : f (L x) = x.1.val := by
    change f (l x.1 + (k x.2 : E)) = _
    rw [map_add, hlift, map_coe_ker, add_zero]
  have hinj : Function.Injective L := by
    intro x y hxy
    have hx : x.1 = y.1 := Subtype.ext ((happ x).symm.trans ((congrArg f hxy).trans (happ y)))
    change l x.1 + (k x.2 : E) = l y.1 + (k y.2 : E) at hxy
    rw [hx] at hxy
    exact Prod.ext hx (k.injective (Subtype.ext (add_left_cancel hxy)))
  have hdim : finrank ℂ (range f × T × (Fin n → ℂ)) = finrank ℂ E := by
    simpa [finrank_prod, Nat.add_assoc] using hd
  refine ⟨LinearEquiv.ofBijective L ⟨hinj,
    (injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩, happ, fun y => ?_⟩
  change l 0 + (k (y, 0) : E) = _
  rw [map_zero, zero_add, hk]

/-- In independent coordinates on the domain and codomain, the two arrows
of a circular complex are the first and second coordinate projections
followed by their inclusions. The third block has dimension `n`. -/
theorem simultaneous_blocks (f g : E →ₗ[ℂ] E) (hfg : f.comp g = 0) (hgf : g.comp f = 0)
    (hd : finrank ℂ (range f) + finrank ℂ (range g) + n = finrank ℂ E) :
    ∃ e d : (range f × range g × (Fin n → ℂ)) ≃ₗ[ℂ] E,
      (∀ x, f (d x) = e (x.1, 0, 0)) ∧ (∀ x, g (e x) = d (0, x.2.1, 0)) := by
  obtain ⟨d, hdf, hdg⟩ := split_map f (range g) (range_le_ker_iff.mpr hfg) hd
  obtain ⟨e, heg, hef⟩ := split_map g (range f) (range_le_ker_iff.mpr hgf)
    (n := n) (by rw [Nat.add_comm (finrank ℂ (range g))]; exact hd)
  let swap : (range f × range g × (Fin n → ℂ)) ≃ₗ[ℂ] (range g × range f × (Fin n → ℂ)) :=
    (LinearEquiv.prodAssoc ℂ _ _ _).symm ≪≫ₗ
      ((LinearEquiv.prodComm ℂ _ _).prodCongr (LinearEquiv.refl ℂ _)) ≪≫ₗ
      LinearEquiv.prodAssoc ℂ _ _ _
  refine ⟨swap.trans e, d, fun x => ?_, fun x => ?_⟩
  · exact (hdf x).trans (hef x.1).symm
  · exact (heg (swap x)).trans (hdg x.2.1).symm

end SymFun.HookRibbon.Fibre
