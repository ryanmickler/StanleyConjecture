import StanleyConj.MacdonaldFlowFrameWindow
import StanleyConj.GenConeCoords
import StanleyConj.UnionTangentCoordsChange

/-!
# Selecting homogeneous coordinates for a transverse section

In the common slice argument of §4 of
`notes/geometric_symmetries/component_twists/equivariant_polytope_sum.md` (19 December 2026),
a plane-equivariant comparison may mix the free frame variables with
the union variables. Select target coordinates complementary to the union
variables on the source. Cutting by these target coordinates preserves
every diagonal grading of the target ideal.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr UnionCorr.StairTC UnionCorr.ConeCoords UnionCorr.WtCoords

namespace MacdonaldFlow.Component

variable {σ τ κ S : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  [Fintype S] [DecidableEq S]

omit [Fintype σ] [DecidableEq σ] [DecidableEq τ] in
/-- Extend independent vectors by a subset of a prescribed spanning family.
This generalizes `WtCoords.exists_basis_extend` to arbitrary supplements. -/
theorem extend_from_span (u : κ → σ → ℂ) (v : τ → σ → ℂ)
    (hu : LinearIndependent ℂ u)
    (hv : ⊤ ≤ Submodule.span ℂ (Set.range (Sum.elim u v))) :
    ∃ (W : Finset τ) (b : Module.Basis (κ ⊕ W) ℂ (σ → ℂ)),
      (∀ k, b (Sum.inl k) = u k) ∧ ∀ j : W, b (Sum.inr j) = v j := by
  classical
  let f : κ ⊕ τ → σ → ℂ := Sum.elim u v
  have hs : LinearIndepOn ℂ f (Set.range Sum.inl) := by
    rw [linearIndepOn_range_iff Sum.inl_injective]
    exact hu
  obtain ⟨B, -, hsB, hspan, hB⟩ := exists_linearIndepOn_extension hs (Set.subset_univ _)
  let W : Finset τ := Finset.univ.filter fun v => Sum.inr v ∈ B
  let g : κ ⊕ W → κ ⊕ τ := Sum.elim Sum.inl fun v => Sum.inr (v : τ)
  have hg : Function.Injective g := by
    rintro (a | ⟨a, ha⟩) (c | ⟨c, hc⟩) h
    · simp only [g, Sum.elim_inl, Sum.inl.injEq] at h
      rw [h]
    · simp [g] at h
    · simp [g] at h
    · simp only [g, Sum.elim_inr, Sum.inr.injEq] at h
      subst h
      rfl
  have hrange : Set.range g = B := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rcases y with y | ⟨v, hv⟩
      · exact hsB ⟨y, rfl⟩
      · exact (Finset.mem_filter.mp hv).2
    · intro hx
      rcases x with y | v
      · exact ⟨Sum.inl y, rfl⟩
      · exact ⟨Sum.inr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩, rfl⟩
  have hli : LinearIndependent ℂ (f ∘ g) := by
    rw [← linearIndepOn_range_iff hg, hrange]
    exact hB
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range (f ∘ g)) := by
    rw [Set.range_comp, hrange]
    exact hv.trans (Submodule.span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      exact hspan ⟨i, Set.mem_univ _, rfl⟩))
  refine ⟨W, Module.Basis.mk hli hsp, fun k => ?_, fun v => ?_⟩
  · rw [Module.Basis.mk_apply]; rfl
  · rw [Module.Basis.mk_apply]; rfl

variable {w : σ → Weight} {v : τ → Weight} {I : Ideal (MvPolynomial σ ℂ)}
  {J : Ideal (MvPolynomial τ ℂ)}

/-- Pullbacks of coordinates supplement any independent family containing
the linear equations in its span. -/
theorem pivot_basis (P : GrMaps w v I J) (hw : ∀ i, w i .deg = 1)
    (hv : ∀ j, v j .deg = 1) (u : κ → σ → ℂ) (hu : LinearIndependent ℂ u)
    (hi : ∀ f ∈ I, f.IsHomogeneous 1 → coeffVec f ∈ Submodule.span ℂ (Set.range u)) :
    ∃ (T : Finset τ) (b : Module.Basis (κ ⊕ T) ℂ (σ → ℂ)),
      (∀ i, b (.inl i) = u i) ∧ ∀ j : T, b (.inr j) = coeffVec (P.bwd (X j.val)) := by
  apply extend_from_span u (fun j => coeffVec (P.bwd (X j))) hu
  let V := Submodule.span ℂ (Set.range (Sum.elim u (fun j => coeffVec (P.bwd (X j)))))
  have aux (i : σ) : Pi.single i 1 ∈ V := by
    have hf : (P.fwd (X i)).IsHomogeneous 1 := P.symm.bwd_X_isHomogeneous hv hw i
    have hg := isHomogeneous_one_of_isWeightedHomogeneous hw
      (isWeightedHomogeneous_algHom P.bwd P.bwd_hom (P.fwd_hom i)) (hw i)
    have h := hi _ (P.bwd_fwd (X i)) (hg.sub (isHomogeneous_X _ _))
    have he : coeffVecₗ (P.bwd (P.fwd (X i)) - X i) ∈ V :=
      (Submodule.span_mono (by rintro _ ⟨j,rfl⟩; exact ⟨Sum.inl j,rfl⟩) :
        Submodule.span ℂ (Set.range u) ≤ V) h
    rw [map_sub] at he
    have hp : coeffVecₗ (P.bwd (P.fwd (X i))) ∈ V := by
      rw [LinCone.eq_sum_of_isHomogeneous_one hf]
      simp only [map_sum, ← smul_eq_C_mul, map_smul]
      apply Submodule.sum_mem
      intro j _
      exact V.smul_mem _ (Submodule.subset_span ⟨Sum.inr j,rfl⟩)
    have hx : coeffVecₗ (X i) = Pi.single i 1 := by
      rw [← linForm_single i]
      exact funext (coeff_linForm _)
    rw [← hx]
    exact (V.sub_mem_iff_right hp).mp he
  intro x _
  have hx : x = ∑ i, x i • Pi.single i (1 : ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  exact V.sum_mem fun i _ => V.smul_mem _ (aux i)

omit [Fintype τ] [DecidableEq τ] in
/-- A coordinate section of a homogeneous ideal is homogeneous. -/
theorem section_homogeneous {G : Type} (z : τ → G →₀ ℤ) (hj : IsHomogeneousIdeal z J)
    (T : Finset τ) : IsHomogeneousIdeal z (J ⊔ Ideal.span (Set.range fun j : T => X j.val)) := by
  have hh := isHomogeneousIdeal_span z (Set.range fun j : T => X j.val)
    (by rintro _ ⟨j,rfl⟩; exact ⟨_, isWeightedHomogeneous_X _ _ _⟩)
  intro f hf γ
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hf
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_, hj _ hx γ, _, hh _ hy γ, rfl⟩

variable {p : S → Weight}

omit [Fintype τ] [DecidableEq τ] [Fintype σ] [DecidableEq σ] [Fintype S] [DecidableEq S] in
/-- If a coordinate section admits a graded retraction fixing the original
variables, it presents the unstabilized source. -/
theorem cut_maps (P : GrMaps (Sum.elim w p) v (I.map (rename Sum.inl)) J)
    (T : Finset τ) (r : MvPolynomial (σ ⊕ S) ℂ →ₐ[ℂ] MvPolynomial σ ℂ)
    (hr : ∀ i, IsWeightedHomogeneous w (r (X i)) (Sum.elim w p i))
    (fix : r.comp (rename Sum.inl) = AlgHom.id ℂ _)
    (kill : ∀ j : T, r (P.bwd (X j.val)) = 0)
    (gen : ∀ (R : Type) [CommRing R] [Algebra ℂ R]
      (a b : MvPolynomial (σ ⊕ S) ℂ →ₐ[ℂ] R),
      (∀ i, a (X (.inl i)) = b (X (.inl i))) →
      (∀ j : T, a (P.bwd (X j.val)) = b (P.bwd (X j.val))) → a = b) :
    Nonempty (GrMaps w v I (J ⊔ Ideal.span (Set.range fun j : T => X j.val))) := by
  let K := J ⊔ Ideal.span (Set.range fun j : T => X j.val)
  let F := P.fwd.comp (rename (Sum.inl : σ → σ ⊕ S))
  have hrI : I.map (rename (Sum.inl : σ → σ ⊕ S)) ≤ I.comap r := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_mapₐ, fix]
    exact le_of_eq (Ideal.map_id _)
  have hB : K ≤ I.comap (r.comp P.bwd) := by
    apply sup_le
    · exact fun f hf => hrI (P.bwd_mem f hf)
    · rw [Ideal.span_le]
      rintro _ ⟨j,rfl⟩
      simp [kill j]
  refine ⟨⟨F, r.comp P.bwd, ?_, ?_, ?_, fun f hf => hB hf, ?_, ?_⟩⟩
  · intro i
    simp only [F, AlgHom.comp_apply, rename_X]
    exact P.fwd_hom (.inl i)
  · exact fun j => isWeightedHomogeneous_algHom _ hr (P.bwd_hom j)
  · exact fun f hf => (le_sup_left : J ≤ K) (P.fwd_mem _ (Ideal.mem_map_of_mem _ hf))
  · intro f
    have e := Ideal.mem_comap.mp (hrI (P.bwd_fwd (rename Sum.inl f)))
    rw [map_sub, ← AlgHom.comp_apply r (rename Sum.inl), fix] at e
    exact e
  · intro f
    let q := Ideal.Quotient.mkₐ ℂ K
    have e : (q.comp F).comp r = q.comp P.fwd := by
      apply gen
      · intro i
        have hi := AlgHom.congr_fun fix (X i)
        simp only [AlgHom.comp_apply, rename_X, AlgHom.id_apply] at hi
        simp [hi, F]
      · intro j
        have h1 : q (P.fwd (P.bwd (X j.val))) = q (X j.val) :=
          Ideal.Quotient.eq.mpr ((le_sup_left : J ≤ K) (P.fwd_bwd _))
        have h2 : q (X j.val) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
          ((le_sup_right : Ideal.span (Set.range fun k : T => X k.val) ≤ K)
            (Ideal.subset_span ⟨j,rfl⟩))
        simp only [AlgHom.comp_apply, kill j, map_zero, h1, h2]
    apply Ideal.Quotient.eq.mp
    change ((q.comp F).comp r) (P.bwd f) = q f
    rw [e]
    exact Ideal.Quotient.eq.mpr ((le_sup_left : J ≤ K) (P.fwd_bwd f))

/-- The selected coordinates pair with independent translation directions
by the identity matrix. -/
def FreeSection (J : Ideal (MvPolynomial τ ℂ)) (T : Finset τ) : Prop :=
  ∃ u : T → τ → ℂ, (∀ t, u t ∈ Lineality.lineality J) ∧
    ∀ t s : T, u t s.val = if t = s then 1 else 0

/-- Cancel all free variables on the source by a coordinate section on
the target. The target coordinates need not have distinct weights.
Properness excludes a nonzero constant in the extended ideal. -/
theorem cancel_frame (P : GrMaps (Sum.elim w p) v (I.map (rename Sum.inl)) J)
    (hw : ∀ i, w i .deg = 1) (hp : ∀ i, p i .deg = 1)
    (hv : ∀ i, v i .deg = 1) (hi : I ≠ ⊤) :
    ∃ T : Finset τ, univ.val.map (fun j : T => v j.val) = univ.val.map p ∧
      FreeSection J T ∧ Nonempty (GrMaps w v I (J ⊔ Ideal.span (Set.range fun j : T => X j.val))) := by
  classical
  let u : σ → σ ⊕ S → ℂ := fun i => Pi.single (.inl i) 1
  have hu : LinearIndependent ℂ u :=
    (Pi.linearIndependent_single_one (σ ⊕ S) ℂ).comp Sum.inl Sum.inl_injective
  have hd : ∀ i, Sum.elim w p i .deg = 1 := by rintro (i|i); exact hw i; exact hp i
  obtain ⟨T,b,hb,hb'⟩ := pivot_basis P hd hv u hu (by
    intro f hf h1
    have hz (s : S) : coeffVec f (.inr s) = 0 := by
      have h := pderiv_inr_mem_map_inl I s hf
      rw [pderiv_of_isHomogeneous_one h1] at h
      have hc := evalFree0_mem h
      change evalFree0 (C (coeffVec f (.inr s))) ∈ I at hc
      rw [show evalFree0 (C (coeffVec f (.inr s))) = C (coeffVec f (.inr s)) from
        AlgHom.commutes _ _] at hc
      by_contra hn
      exact hi (Ideal.eq_top_of_isUnit_mem _ hc ((isUnit_iff_ne_zero.mpr hn).map C))
    have he : coeffVec f = ∑ i, coeffVec f (.inl i) • u i := by
      funext i
      cases i <;> simp [Finset.sum_apply, u, Pi.single_apply, hz]
    rw [he]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i,rfl⟩))
  let θ := basisAlgEquiv b
  have hx (i : σ) : θ (X (.inl i)) = X (.inl i) := by
    rw [show θ = basisAlgEquiv b from rfl, basisAlgEquiv_X, hb, linForm_single]
  have hy (j : T) : θ (X (.inr j)) = P.bwd (X j.val) := by
    rw [show θ = basisAlgEquiv b from rfl, basisAlgEquiv_X, hb',
      linForm_coeffVec (P.bwd_X_isHomogeneous hd hv _)]
  have wt : ∀ k, b k ∈ WGA.wtPiece (Sum.elim w p) (Sum.elim w (fun j : T => v j.val) k) := by
    rintro (i|j)
    · rw [hb]
      intro x h
      exact Pi.single_eq_of_ne (by rintro rfl; exact h rfl) _
    · rw [hb']
      exact coeffVec_mem_wtPiece (P.bwd_hom _)
  have free : FreeSection J T := by
    let H := θ.symm.toAlgHom.comp P.bwd
    have fix : θ.symm.toAlgHom.comp (rename (Sum.inl : σ → σ ⊕ S)) =
        rename (Sum.inl : σ → σ ⊕ T) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, rename_X, AlgEquiv.coe_toAlgHom]
      rw [← hx, θ.symm_apply_apply]
    have hJ : J = (I.map (rename Sum.inl)).comap H := by
      ext f
      rw [Ideal.mem_comap]
      constructor
      · intro hf
        have e := Ideal.mem_map_of_mem θ.symm.toAlgHom (P.bwd_mem f hf)
        rw [Ideal.map_mapₐ, fix] at e
        exact e
      · intro hf
        have e := Ideal.mem_map_of_mem θ.toAlgHom hf
        have hx' : θ.toAlgHom.comp (rename (Sum.inl : σ → σ ⊕ T)) =
            rename (Sum.inl : σ → σ ⊕ S) := by
          apply MvPolynomial.algHom_ext
          intro i
          simp [hx]
        rw [Ideal.map_mapₐ, hx'] at e
        simp only [H, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, θ.apply_symm_apply] at e
        exact (J.sub_mem_iff_right (P.fwd_mem _ e)).mp (P.fwd_bwd _)
    have hlin (j : τ) : (H (X j)).IsHomogeneous 1 := by
      apply isHomogeneous_one_of_isWeightedHomogeneous
        (w := Sum.elim w (fun t : T => v t.val)) _ _ (hv j)
      · rintro (i|t); exact hw i; exact hv _
      · exact isWeightedHomogeneous_algHom θ.symm.toAlgHom
          (basisAlgEquiv_symm_hom b wt) (P.bwd_hom j)
    refine ⟨fun t j => coeffVec (H (X j)) (.inr t), ?_, ?_⟩
    · intro t f hf
      rw [hJ, Ideal.mem_comap] at hf ⊢
      have hp := pderiv_inr_mem_map_inl I t hf
      have eq : pderiv (.inr t) (H f) =
          H (Lineality.dirDeriv (fun j => coeffVec (H (X j)) (.inr t)) f) := by
        have hh : H f = aeval (R := ℂ) (H ∘ X) f := AlgHom.congr_fun (MvPolynomial.aeval_unique H) f
        rw [hh, pderiv_aeval, Lineality.dirDeriv, map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Function.comp_apply, pderiv_of_isHomogeneous_one (hlin j), map_smul, smul_eq_C_mul, mul_comm]
        exact congrArg (C (coeffVec (H (X j)) (.inr t)) * ·)
          (AlgHom.congr_fun (MvPolynomial.aeval_unique H).symm _)
      rwa [← eq]
    · intro t s
      simp only [H, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      rw [← hy, θ.symm_apply_apply, ← linForm_single (Sum.inr s : σ ⊕ T)]
      simp [coeffVec, coeff_linForm, Pi.single_apply]
  have hwts := map_weights_eq b wt
  rw [TSProof.univ_val_map_sumElim, TSProof.univ_val_map_sumElim] at hwts
  refine ⟨T, add_left_cancel hwts, free, cut_maps P T (evalFree0.comp θ.symm.toAlgHom) ?_ ?_ ?_ ?_⟩
  · exact fun i => isWeightedHomogeneous_evalFree0 (basisAlgEquiv_symm_hom b wt i)
  · apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, rename_X, AlgEquiv.coe_toAlgHom]
    rw [← hx i, θ.symm_apply_apply]
    simp [evalFree0]
  · intro j
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    rw [← hy, θ.symm_apply_apply]
    simp [evalFree0]
  · intro R _ _ a c ha hc
    have he : a.comp θ.toAlgHom = c.comp θ.toAlgHom := by
      apply MvPolynomial.algHom_ext
      rintro (i|j) <;> simp [hx, hy, ha, hc]
    apply DFunLike.ext; intro f
    obtain ⟨x,rfl⟩ := θ.surjective f
    exact AlgHom.congr_fun he x

end MacdonaldFlow.Component
