import StanleyConj.LagrangianMultidegree
import StanleyConj.LagrangianUnion
import StanleyConj.StanleySumDefs
import StanleyConj.UnionMacEquivariantCone

/-!
# Darboux coordinates on the tangent space of a triple

Let `V_T` be the tangent space of `H_{|μ|} × H_{|ν|} × H_{|λ|}` at the fixed point of the triple
`T = (μ, ν; λ)`, with the symplectic form `sympT = ω_μ + ω_ν - ω_λ`. For each box `b` of the three
partitions, with arm `a` and leg `l`, the torus has the weights `U_b = (a + 1) ε₁ - l ε₂` and
`-L_b = -a ε₁ + (l + 1) ε₂` on `V_T`, and `U_b - L_b = ε₁ + ε₂` is the weight of `sympT`.

We construct a basis `x_b`, `y_b` of `V_T` in which `x_b` has weight `U_b`, `y_b` has weight `-L_b`,
and `sympT(x_b, x_{b'}) = sympT(y_b, y_{b'}) = 0`, `sympT(x_b, y_{b'}) = δ_{b b'}`
(`exists_darboux_basis`). The corresponding coordinates present the coordinate ring of `V_T` as a
polynomial ring in the variables of `Box ⊕ Box` (`exists_darboux_presentation`).

**The proof.** The horizontal weight of `U_b` is at least `1` and that of `-L_b` is at most `0`,
while that of `sympT` is `1`. So the weight vectors of weights `U_b` span an isotropic subspace, and
so do those of weights `-L_b`. We choose a basis `x_b` of the first subspace and take for `y_b` the
dual basis in the second one (`exists_dual_family`).
-/

open MvPolynomial Geo

namespace UnionCorr.Lagrangian

noncomputable section

open WGA StanleySmooth StanleySum

/-! ## Dual families of weight vectors -/

/-- Two families of weights with the same multiset of values differ by a bijection of the index
sets. -/
theorem exists_equiv_of_map_univ_eq {α β γ : Type*} [Fintype α] [Fintype β] (f : α → γ) (g : β → γ)
    (h : (Finset.univ : Finset α).val.map f = (Finset.univ : Finset β).val.map g) :
    ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  classical
  have hcard : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := by
    intro c
    have h1 := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at h1
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_def, Finset.card_def,
      Finset.filter_val, Finset.filter_val]
    simpa only [eq_comm] using h1
  let e : ∀ c, {a // f a = c} ≃ {b // g b = c} := fun c => Fintype.equivOfCardEq (hcard c)
  exact ⟨Equiv.ofFiberEquiv e, fun a => Equiv.ofFiberEquiv_map e a⟩

section Dual

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Dual families.** Let `ω` be a bilinear form of weight `δ`, nondegenerate on a homogeneous
subspace `V`, and let `x_k` be linearly independent vectors of `V` of weights `u_k`. There are
vectors `y_k` in `V` of weights `δ - u_k` with `ω(x_k, y_{k'}) = δ_{k k'}`. -/
theorem exists_dual_family (wt : ι → TBasis →₀ ℤ) (V : Submodule ℂ (ι → ℂ)) (hV : IsWtHom wt V)
    (ω : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) →ₗ[ℂ] ℂ) (δ : TBasis →₀ ℤ)
    (hω : ∀ z z' γ γ', z ∈ wtPiece wt γ → z' ∈ wtPiece wt γ' → γ + γ' ≠ δ → ω z z' = 0)
    (hnd : ∀ z ∈ V, (∀ z' ∈ V, ω z z' = 0) → z = 0) (x : κ → ι → ℂ) (u : κ → TBasis →₀ ℤ)
    (hxV : ∀ k, x k ∈ V) (hxw : ∀ k, x k ∈ wtPiece wt (u k)) (hli : LinearIndependent ℂ x) :
    ∃ y : κ → ι → ℂ, (∀ k, y k ∈ V) ∧ (∀ k, y k ∈ wtPiece wt (δ - u k)) ∧
      ∀ k k', ω (x k) (y k') = if k = k' then 1 else 0 := by
  classical
  -- The map `z ↦ (ω(x_k, z))_k` from `V` is surjective.
  let Θ : V →ₗ[ℂ] (κ → ℂ) := LinearMap.pi fun k => ω (x k) ∘ₗ V.subtype
  have hΘ : LinearMap.range Θ = ⊤ := by
    by_contra hne
    obtain ⟨F, hF0, hF⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have hFsum : ∀ w : κ → ℂ, F w = ∑ k, w k * F (Pi.single k 1) := by
      intro w
      conv_lhs => rw [pi_eq_sum_univ' w]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
    have h0 : ∑ k, F (Pi.single k 1) • x k = 0 := by
      refine hnd _ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hxV k)) fun z hz => ?_
      have h1 : F (Θ ⟨z, hz⟩) = 0 := hF ⟨_, rfl⟩
      rw [hFsum] at h1
      rw [map_sum, LinearMap.sum_apply, ← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
      rfl
    have h2 := Fintype.linearIndependent_iff.1 hli _ h0
    apply hF0
    ext k
    simpa using h2 k
  have hsurj := LinearMap.range_eq_top.1 hΘ
  choose y' hy' using fun k : κ => hsurj (Pi.single k 1)
  have hy'ω : ∀ k k', ω (x k) (y' k' : ι → ℂ) = if k = k' then 1 else 0 := by
    intro k k'
    have h1 := congrFun (hy' k') k
    rw [Pi.single_apply] at h1
    exact h1
  -- Only the component of weight `δ - γ` pairs with a vector of weight `γ`.
  have hproj : ∀ z γ, z ∈ wtPiece wt γ → ∀ z', ω z (wtProj wt (δ - γ) z') = ω z z' := by
    intro z γ hz z'
    rw [← sub_eq_zero, ← map_sub, pi_eq_sum_univ' (wtProj wt (δ - γ) z' - z'), map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    by_cases hi : wt i = δ - γ
    · have h1 : (wtProj wt (δ - γ) z' - z') i = 0 := by
        change (if wt i = δ - γ then z' i else 0) - z' i = 0
        rw [ite_eq_left hi, sub_self]
      rw [h1, zero_mul]
    · rw [hω z (Pi.single i 1) γ (wt i) hz (fun j hj => Pi.single_eq_of_ne
        (fun h : j = i => hj (congrArg _ h)) _) fun h => hi (eq_sub_of_add_eq' h), mul_zero]
  refine ⟨fun k => wtProj wt (δ - u k) (y' k), fun k => hV _ _ (y' k).2, fun k i hi => ?_,
    fun k k' => ?_⟩
  · change (if wt i = δ - u k then (y' k : ι → ℂ) i else 0) = 0
    exact ite_eq_right hi
  · change ω (x k) (wtProj wt (δ - u k') (y' k')) = _
    by_cases hu : u k = u k'
    · rw [← hu, hproj _ _ (hxw k), hy'ω]
    · have hkk' : k ≠ k' := fun h => hu (congrArg u h)
      rw [ite_eq_right hkk']
      refine hω _ _ (u k) (δ - u k') (hxw k) (fun i hi => ?_) fun h => hu ?_
      · change (if wt i = δ - u k' then (y' k' : ι → ℂ) i else 0) = 0
        exact ite_eq_right hi
      · have h1 : u k + (δ - u k') = δ + (u k - u k') := by abel
        rw [h1, add_eq_left, sub_eq_zero] at h
        exact h

end Dual

/-! ## One chart -/

/-- `WGA.symp ρ` as a bilinear map. -/
def sympB (ρ : YoungDiagram) : (ChartVar ρ → ℂ) →ₗ[ℂ] (ChartVar ρ → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (WGA.symp ρ) (symp_add_left ρ) (symp_smul_left ρ) (symp_add_right ρ)
    (symp_smul_right ρ)

/-- **Darboux basis for one chart.** The tangent space of the Hilbert scheme at `I_ρ` has vectors
`x_c` of weight `U_c` and `y_c` of weight `-L_c`, for the boxes `c` of `ρ`, with
`ω(x_c, y_{c'}) = δ_{c c'}`. -/
theorem exists_darboux_chart (ρ : YoungDiagram) :
    ∃ x y : ρ.cells → ChartVar ρ → ℂ,
      (∀ c, x c ∈ tanSpace ρ ∧
        x c ∈ wtPiece (chartWt ρ) (wt2 ((ρ.arm c : ℤ) + 1) (-(ρ.leg c : ℤ)))) ∧
      (∀ c, y c ∈ tanSpace ρ ∧
        y c ∈ wtPiece (chartWt ρ) (wt2 (-(ρ.arm c : ℤ)) ((ρ.leg c : ℤ) + 1))) ∧
      ∀ c c', WGA.symp ρ (x c) (y c') = if c = c' then 1 else 0 := by
  classical
  obtain ⟨hdim, hnd, hhom, -⟩ := tangentChart ρ
  obtain ⟨b, L, hbV, hbw, -, hli, -, hchar⟩ :=
    Cor44.exists_wtBasis (chartWt ρ) (tanSpace ρ) hhom _ hdim
  have hL : (Finset.univ : Finset (Fin (2 * ρ.size))).val.map L = tangentWts ρ := by
    apply TSProof.multiset_eq_of_sum_ex
    rw [TSProof.tangentWts_char, ← coordChar_tanSpace, ← hchar, Multiset.map_map]
    rfl
  let u : ρ.cells → TBasis →₀ ℤ := fun c => wt2 ((ρ.arm c : ℤ) + 1) (-(ρ.leg c : ℤ))
  let u' : ρ.cells → TBasis →₀ ℤ := fun c => wt2 (-(ρ.arm c : ℤ)) ((ρ.leg c : ℤ) + 1)
  have hU : (Finset.univ : Finset (ρ.cells ⊕ ρ.cells)).val.map (Sum.elim u u') = tangentWts ρ := by
    have hatt : ∀ f : ℕ × ℕ → TBasis →₀ ℤ,
        (Finset.univ : Finset ρ.cells).val.map (fun c : ρ.cells => f (c : ℕ × ℕ)) =
          ρ.cells.val.map f := by
      intro f
      rw [Finset.univ_eq_attach, Finset.attach_val]
      exact Multiset.attach_map_val' ρ.cells.val f
    rw [TSProof.univ_val_map_sumElim, tangentWts]
    have h1 : ∀ c : ℕ × ℕ, ({wt2 ((ρ.arm c : ℤ) + 1) (-(ρ.leg c : ℤ)),
        wt2 (-(ρ.arm c : ℤ)) ((ρ.leg c : ℤ) + 1)} : Multiset (TBasis →₀ ℤ)) =
        {wt2 ((ρ.arm c : ℤ) + 1) (-(ρ.leg c : ℤ))} +
          {wt2 (-(ρ.arm c : ℤ)) ((ρ.leg c : ℤ) + 1)} := fun c => by
      rw [Multiset.singleton_add]
      rfl
    simp only [h1]
    rw [Multiset.bind_add, Multiset.bind_singleton, Multiset.bind_singleton,
      ← hatt fun c => wt2 ((ρ.arm c : ℤ) + 1) (-(ρ.leg c : ℤ)),
      ← hatt fun c => wt2 (-(ρ.arm c : ℤ)) ((ρ.leg c : ℤ) + 1)]
  obtain ⟨e, he⟩ := exists_equiv_of_map_univ_eq (Sum.elim u u') L (hU.trans hL.symm)
  have hbli : LinearIndependent ℂ b := Fintype.linearIndependent_iff.2 fun c hc k =>
    congrFun (hli c hc) k
  obtain ⟨y, hyV, hyw, hxy⟩ := exists_dual_family (chartWt ρ) (tanSpace ρ) hhom (sympB ρ) (wt2 1 1)
    (fun z z' γ γ' hz hz' h => symp_eq_zero_of_wt hz hz' h) (fun z hz h => hnd z hz h)
    (fun c => b (e (Sum.inl c))) u (fun c => hbV _)
    (fun c => by
      have h1 := hbw (e (Sum.inl c))
      rw [he] at h1
      exact h1)
    (hbli.comp _ (e.injective.comp Sum.inl_injective))
  refine ⟨fun c => b (e (Sum.inl c)), y, fun c => ⟨hbV _, ?_⟩, fun c => ⟨hyV c, ?_⟩, hxy⟩
  · have h1 := hbw (e (Sum.inl c))
    rw [he] at h1
    exact h1
  · have h1 : wt2 1 1 - u c = wt2 (-(ρ.arm c : ℤ)) ((ρ.leg c : ℤ) + 1) := by
      ext i
      cases i <;> simp [u, wt2, add_comm]
    rw [← h1]
    exact hyw c

/-! ## Three charts -/

variable {μ ν lam : YoungDiagram}

/-- `-L_b = -a ε₁ + (l + 1) ε₂` for a box `b` with arm `a` and leg `l`. -/
theorem neg_boxL (b : Box μ ν lam) :
    -boxL b = wt2 (-((boxAL b).1 : ℤ)) (((boxAL b).2 : ℤ) + 1) := by
  ext i
  cases i <;> simp [boxL, wt2, add_comm]

variable (μ ν lam) in
/-- **Darboux basis for a triple.** The tangent space `V_T` has vectors `x_b` of weight `U_b` and
`y_b` of weight `-L_b`, for the boxes `b` of the three partitions, with
`sympT(x_b, y_{b'}) = δ_{b b'}`. -/
theorem exists_darboux_family :
    ∃ x y : Box μ ν lam → TVar μ ν lam → ℂ,
      (∀ b, x b ∈ vT μ ν lam ∧ x b ∈ wtPiece (wT μ ν lam) (boxU b)) ∧
      (∀ b, y b ∈ vT μ ν lam ∧ y b ∈ wtPiece (wT μ ν lam) (-boxL b)) ∧
      ∀ b b', sympT μ ν lam (x b) (y b') = if b = b' then 1 else 0 := by
  classical
  obtain ⟨x₁, y₁, hx₁, hy₁, h₁⟩ := exists_darboux_chart μ
  obtain ⟨x₂, y₂, hx₂, hy₂, h₂⟩ := exists_darboux_chart ν
  obtain ⟨x₃, y₃, hx₃, hy₃, h₃⟩ := exists_darboux_chart lam
  have z₁ := (tanSpace μ).zero_mem
  have z₂ := (tanSpace ν).zero_mem
  have z₃ := (tanSpace lam).zero_mem
  refine ⟨Sum.elim (fun c => Sum.elim (x₁ c) (Sum.elim 0 0))
      (Sum.elim (fun c => Sum.elim 0 (Sum.elim (x₂ c) 0)) fun c => Sum.elim 0 (Sum.elim 0 (x₃ c))),
    Sum.elim (fun c => Sum.elim (y₁ c) (Sum.elim 0 0))
      (Sum.elim (fun c => Sum.elim 0 (Sum.elim (y₂ c) 0)) fun c =>
        Sum.elim 0 (Sum.elim 0 (-y₃ c))), ?_, ?_, ?_⟩
  · rintro (c | c | c)
    · refine ⟨⟨(hx₁ c).1, z₂, z₃⟩, ?_⟩
      rintro (i | i | i) hi
      · exact (hx₁ c).2 i hi
      · rfl
      · rfl
    · refine ⟨⟨z₁, (hx₂ c).1, z₃⟩, ?_⟩
      rintro (i | i | i) hi
      · rfl
      · exact (hx₂ c).2 i hi
      · rfl
    · refine ⟨⟨z₁, z₂, (hx₃ c).1⟩, ?_⟩
      rintro (i | i | i) hi
      · rfl
      · rfl
      · exact (hx₃ c).2 i hi
  · intro b
    rw [neg_boxL]
    rcases b with c | c | c
    · refine ⟨⟨(hy₁ c).1, z₂, z₃⟩, ?_⟩
      rintro (i | i | i) hi
      · exact (hy₁ c).2 i hi
      · rfl
      · rfl
    · refine ⟨⟨z₁, (hy₂ c).1, z₃⟩, ?_⟩
      rintro (i | i | i) hi
      · rfl
      · exact (hy₂ c).2 i hi
      · rfl
    · refine ⟨⟨z₁, z₂, (tanSpace lam).neg_mem (hy₃ c).1⟩, ?_⟩
      rintro (i | i | i) hi
      · rfl
      · rfl
      · change -(y₃ c i) = 0
        rw [(hy₃ c).2 i hi, neg_zero]
  · have hzl : ∀ (ρ : YoungDiagram) z, WGA.symp ρ 0 z = 0 := fun ρ z => by
      rw [symp_antisymm, symp_zero_right, neg_zero]
    have hneg : ∀ z z', WGA.symp lam z (-z') = -WGA.symp lam z z' := fun z z' => by
      rw [← neg_one_smul ℂ z', symp_smul_right, neg_one_mul]
    rintro (c | c | c) (c' | c' | c')
    · change WGA.symp μ (x₁ c) (y₁ c') + WGA.symp ν 0 0 - WGA.symp lam 0 0 = _
      rw [h₁, hzl, hzl, add_zero, sub_zero]
      simp only [Sum.inl.injEq]
    · change WGA.symp μ (x₁ c) 0 + WGA.symp ν 0 (y₂ c') - WGA.symp lam 0 0 = _
      simp [hzl, symp_zero_right]
    · change WGA.symp μ (x₁ c) 0 + WGA.symp ν 0 0 - WGA.symp lam 0 (-y₃ c') = _
      simp [hzl, symp_zero_right]
    · change WGA.symp μ 0 (y₁ c') + WGA.symp ν (x₂ c) 0 - WGA.symp lam 0 0 = _
      simp [hzl, symp_zero_right]
    · change WGA.symp μ 0 0 + WGA.symp ν (x₂ c) (y₂ c') - WGA.symp lam 0 0 = _
      rw [h₂, hzl, hzl, zero_add, sub_zero]
      simp only [Sum.inr.injEq, Sum.inl.injEq]
    · change WGA.symp μ 0 0 + WGA.symp ν (x₂ c) 0 - WGA.symp lam 0 (-y₃ c') = _
      simp [hzl, symp_zero_right]
    · change WGA.symp μ 0 (y₁ c') + WGA.symp ν 0 0 - WGA.symp lam (x₃ c) 0 = _
      simp [hzl, symp_zero_right]
    · change WGA.symp μ 0 0 + WGA.symp ν 0 (y₂ c') - WGA.symp lam (x₃ c) 0 = _
      simp [hzl, symp_zero_right]
    · change WGA.symp μ 0 0 + WGA.symp ν 0 0 - WGA.symp lam (x₃ c) (-y₃ c') = _
      rw [hneg, h₃, hzl, hzl, add_zero, zero_sub, neg_neg]
      simp only [Sum.inr.injEq]

/-- **Darboux basis for a triple.** There is a family `f` of vectors of `V_T`, indexed by two copies
of the set of boxes, with the matrix `sympT(f_u, f_w)` equal to `darbouxForm`, in which
`f (inl b)` has weight `U_b` and `f (inr b)` has weight `-L_b`. It is a basis of `V_T`: the
coefficients of a vector `z` of `V_T` are `sympT(z, y_b)` and `sympT(x_b, z)`. -/
theorem exists_darboux_basis (μ ν lam : YoungDiagram) :
    ∃ x y : Box μ ν lam → TVar μ ν lam → ℂ,
      (∀ b, x b ∈ vT μ ν lam ∧ x b ∈ wtPiece (wT μ ν lam) (boxU b)) ∧
      (∀ b, y b ∈ vT μ ν lam ∧ y b ∈ wtPiece (wT μ ν lam) (-boxL b)) ∧
      (∀ u w, sympT μ ν lam (Sum.elim x y u) (Sum.elim x y w) = darbouxForm u w) ∧
      ∀ z ∈ vT μ ν lam,
        z = ∑ b, sympT μ ν lam z (y b) • x b + ∑ b, sympT μ ν lam (x b) z • y b := by
  classical
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_darboux_family μ ν lam
  have hxx : ∀ b b', sympT μ ν lam (x b) (x b') = 0 := by
    intro b b'
    refine sympT_eq_zero_of_wt (hx b).2 (hx b').2 fun h => ?_
    have h1 := congrArg (fun γ : TBasis →₀ ℤ => γ TBasis.e1) h
    simp only [Finsupp.add_apply, boxU, wt2_e1] at h1
    omega
  have hyy : ∀ b b', sympT μ ν lam (y b) (y b') = 0 := by
    intro b b'
    refine sympT_eq_zero_of_wt (hy b).2 (hy b').2 fun h => ?_
    have h1 := congrArg (fun γ : TBasis →₀ ℤ => γ TBasis.e1) h
    simp only [Finsupp.add_apply, neg_boxL, wt2_e1] at h1
    omega
  have hyx : ∀ b b', sympT μ ν lam (y b) (x b') = if b = b' then -1 else 0 := by
    intro b b'
    rw [sympT_antisymm, hxy]
    by_cases h : b = b'
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), neg_zero]
  refine ⟨x, y, hx, hy, ?_, ?_⟩
  · rintro (b | b) (b' | b')
    · exact hxx b b'
    · exact hxy b b'
    · exact hyx b b'
    · exact hyy b b'
  · -- The pairings with the family give an injective map, since the dimensions agree.
    let Θ : vT μ ν lam →ₗ[ℂ] (Box μ ν lam ⊕ Box μ ν lam → ℂ) :=
      LinearMap.pi (Sum.elim (fun b => (sympL μ ν lam).flip (y b)) fun b => sympL μ ν lam (x b)) ∘ₗ
        (vT μ ν lam).subtype
    have hΘl : ∀ z b, Θ z (Sum.inl b) = sympT μ ν lam z (y b) := fun z b => rfl
    have hΘr : ∀ z b, Θ z (Sum.inr b) = sympT μ ν lam (x b) z := fun z b => rfl
    let comb : (Box μ ν lam ⊕ Box μ ν lam → ℂ) → vT μ ν lam := fun t =>
      ⟨∑ b, t (Sum.inl b) • x b + ∑ b, t (Sum.inr b) • y b,
        (vT μ ν lam).add_mem (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hx b).1)
          (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hy b).1)⟩
    have hcomb : ∀ t, Θ (comb t) = t := by
      intro t
      funext u
      rcases u with b | b
      · rw [hΘl, ← sympL_apply]
        change sympL μ ν lam (∑ b, t (Sum.inl b) • x b + ∑ b, t (Sum.inr b) • y b) (y b) = _
        simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
          LinearMap.smul_apply, sympL_apply, hxy, hyy, smul_eq_mul, mul_zero, mul_ite, mul_one,
          Finset.sum_const_zero, add_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      · rw [hΘr, ← sympL_apply]
        change sympL μ ν lam (x b) (∑ b, t (Sum.inl b) • x b + ∑ b, t (Sum.inr b) • y b) = _
        simp only [map_add, map_sum, map_smul, sympL_apply, hxy, hxx, smul_eq_mul, mul_zero,
          mul_ite, mul_one, Finset.sum_const_zero, zero_add, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]
    have hdim : Module.finrank ℂ (vT μ ν lam) =
        Module.finrank ℂ (Box μ ν lam ⊕ Box μ ν lam → ℂ) := by
      rw [finrank_vT, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_sum,
        Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
      change 2 * μ.cells.card + 2 * ν.cells.card + 2 * lam.cells.card = _
      ring
    have hinj : Function.Injective Θ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 fun t => ⟨comb t, hcomb t⟩
    intro z hz
    have h1 : (⟨z, hz⟩ : vT μ ν lam) = comb (Θ ⟨z, hz⟩) := hinj (hcomb _).symm
    exact congrArg Subtype.val h1

/-! ## The presentation of the coordinate ring -/

/-- The weights `U_b + σ` of the coordinates `x_b` and `-L_b + σ` of the coordinates `y_b`, where
`σ` is the total degree. -/
def darbouxWeight (μ ν lam : YoungDiagram) : Box μ ν lam ⊕ Box μ ν lam → TBasis →₀ ℤ :=
  Sum.elim (fun b => addDeg (boxU b)) fun b => addDeg (-boxL b)

/-- The tangent cone ideal of the chart vanishes on `V_T`. -/
theorem eval_eq_zero_of_mem_tangentConeIdeal_chartIdealT {f : MvPolynomial (TVar μ ν lam) ℂ}
    (hf : f ∈ tangentConeIdeal (chartIdealT μ ν lam)) {z : TVar μ ν lam → ℂ}
    (hz : z ∈ vT μ ν lam) : eval z f = 0 := by
  have h1 : ∀ (ρ : YoungDiagram) (i : ChartVar ρ → TVar μ ν lam), z ∘ i ∈ tanSpace ρ →
      ∀ g ∈ tangentConeIdeal (chartIdeal ρ), eval z (rename i g) = 0 := by
    intro ρ i hi g hg
    rw [eval_rename]
    rw [initialChart ρ] at hg
    exact TSProof.linIdeal_vanish _ g hg _ hi
  have hle : tangentConeIdeal (chartIdealT μ ν lam) ≤ RingHom.ker (eval z) := by
    rw [TSProof.tangentConeIdeal_chartIdealT, Ideal.map_sup, sup_le_iff, sup_le_iff]
    refine ⟨Ideal.map_le_iff_le_comap.2 fun g hg => ?_, ?_, ?_⟩
    · exact h1 μ Sum.inl hz.1 g hg
    · rw [← TSProof.map_rename_comp]
      exact Ideal.map_le_iff_le_comap.2 fun g hg => h1 ν (Sum.inr ∘ Sum.inl) hz.2.1 g hg
    · rw [← TSProof.map_rename_comp]
      exact Ideal.map_le_iff_le_comap.2 fun g hg => h1 lam (Sum.inr ∘ Sum.inr) hz.2.2 g hg
  exact hle hf

/-- A linear form that vanishes on `V_T` lies in the tangent cone ideal of the chart. -/
theorem lp_mem_tangentConeIdeal_chartIdealT (φ : (TVar μ ν lam → ℂ) →ₗ[ℂ] ℂ)
    (hφ : ∀ z ∈ vT μ ν lam, φ z = 0) :
    Cor44.lp φ ∈ tangentConeIdeal (chartIdealT μ ν lam) := by
  classical
  -- The restriction of `φ` to one of the three factors.
  have h1 : ∀ (ρ : YoungDiagram) (i : ChartVar ρ → TVar μ ν lam) (hi : Function.Injective i),
      (∀ x ∈ tanSpace ρ, Function.extend i x 0 ∈ vT μ ν lam) →
        ∑ v, C (φ (Pi.single (i v) 1)) * X (i v) ∈
          (tangentConeIdeal (chartIdeal ρ)).map (rename i) := by
    intro ρ i hi hiV
    let ψ : (ChartVar ρ → ℂ) →ₗ[ℂ] ℂ := φ ∘ₗ Function.ExtendByZero.linearMap ℂ i
    have h2 : ∀ v, ψ (Pi.single v 1) = φ (Pi.single (i v) 1) := by
      intro v
      change φ (Function.extend i (Pi.single v 1) 0) = _
      congr 1
      funext j
      by_cases hj : ∃ v', i v' = j
      · obtain ⟨v', rfl⟩ := hj
        rw [hi.extend_apply, Pi.single_apply, Pi.single_apply]
        simp only [hi.eq_iff]
      · rw [Function.extend_apply' _ _ _ hj, Pi.single_eq_of_ne fun h => hj ⟨v, h.symm⟩]
        rfl
    have h3 : ∑ v, C (φ (Pi.single (i v) 1)) * X (i v) = rename i (Cor44.lp ψ) := by
      rw [Cor44.lp, map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_mul, rename_C, rename_X, h2]
    rw [h3]
    refine Ideal.mem_map_of_mem _ ?_
    rw [initialChart ρ]
    refine Ideal.subset_span ⟨Cor44.lp_isHomogeneous ψ, fun x hx => ?_⟩
    rw [Cor44.eval_lp]
    exact hφ _ (hiV x hx)
  have hl : ∀ x : ChartVar μ → ℂ, Function.extend (Sum.inl : _ → TVar μ ν lam) x 0 =
      Sum.elim x 0 := by
    intro x
    funext j
    rcases j with j | j
    · exact Sum.inl_injective.extend_apply _ _ _
    · exact Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; simp at ha)
  have hm : ∀ x : ChartVar ν → ℂ,
      Function.extend (Sum.inr ∘ Sum.inl : ChartVar ν → TVar μ ν lam) x 0 =
        Sum.elim (0 : ChartVar μ → ℂ) (Sum.elim x (0 : ChartVar lam → ℂ)) := by
    intro x
    funext j
    rcases j with j | j | j
    · exact Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; simp at ha)
    · exact (Sum.inr_injective.comp Sum.inl_injective).extend_apply _ _ _
    · exact Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; simp at ha)
  have hr : ∀ x : ChartVar lam → ℂ,
      Function.extend (Sum.inr ∘ Sum.inr : ChartVar lam → TVar μ ν lam) x 0 =
        Sum.elim (0 : ChartVar μ → ℂ) (Sum.elim (0 : ChartVar ν → ℂ) x) := by
    intro x
    funext j
    rcases j with j | j | j
    · exact Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; simp at ha)
    · exact Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; simp at ha)
    · exact (Sum.inr_injective.comp Sum.inr_injective).extend_apply _ _ _
  rw [TSProof.tangentConeIdeal_chartIdealT, Ideal.map_sup, ← TSProof.map_rename_comp,
    ← TSProof.map_rename_comp, Cor44.lp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  refine Ideal.add_mem _ (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right (Ideal.add_mem _
    (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right ?_)))
  · exact h1 μ Sum.inl Sum.inl_injective fun x hx => by
      rw [hl]
      exact ⟨hx, (tanSpace ν).zero_mem, (tanSpace lam).zero_mem⟩
  · exact h1 ν (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) fun x hx => by
      rw [hm]
      exact ⟨(tanSpace μ).zero_mem, hx, (tanSpace lam).zero_mem⟩
  · exact h1 lam (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective) fun x hx => by
      rw [hr]
      exact ⟨(tanSpace μ).zero_mem, (tanSpace ν).zero_mem, hx⟩

/-- **Darboux coordinates on `V_T`.** The coordinate ring of `V_T` is presented as the polynomial
ring in the variables `x_b`, `y_b` of weights `U_b + σ`, `-L_b + σ`, for the boxes `b` of the three
partitions, by a linear substitution `X_i ↦ Σ_u R_{iu} X_u`. In these coordinates the matrix of
`sympT` is `darbouxForm`. -/
theorem exists_darboux_presentation (μ ν lam : YoungDiagram) :
    ∃ (Φ : MvPolynomial (TVar μ ν lam) ℂ →ₐ[ℂ] MvPolynomial (Box μ ν lam ⊕ Box μ ν lam) ℂ)
      (Ψ : MvPolynomial (Box μ ν lam ⊕ Box μ ν lam) ℂ →ₐ[ℂ] MvPolynomial (TVar μ ν lam) ℂ)
      (R : TVar μ ν lam → Box μ ν lam ⊕ Box μ ν lam → ℂ),
      TSProof.IsPres (wT' μ ν lam) (darbouxWeight μ ν lam) (tangentConeIdeal (chartIdealT μ ν lam))
        Φ Ψ ∧ (∀ i, Φ (X i) = ∑ u, C (R i u) * X u) ∧
          ∀ u w, ∑ a, ∑ b, R a u * chartForm μ ν lam a b * R b w = darbouxForm u w := by
  classical
  obtain ⟨x, y, hx, hy, hform, hspan⟩ := exists_darboux_basis μ ν lam
  let R : TVar μ ν lam → Box μ ν lam ⊕ Box μ ν lam → ℂ := fun i u => Sum.elim x y u i
  let Φ : MvPolynomial (TVar μ ν lam) ℂ →ₐ[ℂ] MvPolynomial (Box μ ν lam ⊕ Box μ ν lam) ℂ :=
    aeval fun i => ∑ u, C (R i u) * X u
  let ℓ : Box μ ν lam ⊕ Box μ ν lam → (TVar μ ν lam → ℂ) →ₗ[ℂ] ℂ :=
    Sum.elim (fun b => (sympL μ ν lam).flip (y b)) fun b => sympL μ ν lam (x b)
  let Ψ : MvPolynomial (Box μ ν lam ⊕ Box μ ν lam) ℂ →ₐ[ℂ] MvPolynomial (TVar μ ν lam) ℂ :=
    aeval fun u => Cor44.lp (ℓ u)
  -- The point of `V_T` with coordinates `t`.
  let B : (Box μ ν lam ⊕ Box μ ν lam → ℂ) → TVar μ ν lam → ℂ := fun t => ∑ u, t u • Sum.elim x y u
  have hBV : ∀ t, B t ∈ vT μ ν lam := fun t => Submodule.sum_mem _ fun u _ =>
    Submodule.smul_mem _ _ (by rcases u with b | b; exacts [(hx b).1, (hy b).1])
  have hΦX : ∀ i, Φ (X i) = ∑ u, C (R i u) * X u := fun i => aeval_X _ i
  have hΦev : ∀ t f, eval t (Φ f) = eval (B t) f := by
    intro t f
    have h : (eval t).comp (Φ : MvPolynomial (TVar μ ν lam) ℂ →+* _) = eval (B t) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change eval t (Φ (C r)) = _
        rw [algHom_C, algebraMap_eq, eval_C, eval_C]
      · intro i
        change eval t (Φ (X i)) = _
        rw [hΦX, map_sum, eval_X]
        change _ = (∑ u, t u • Sum.elim x y u) i
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [map_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, mul_comm]
    exact RingHom.congr_fun h f
  have hℓB : ∀ t u, ℓ u (B t) = t u := by
    intro t u
    rcases u with b | b
    · change sympL μ ν lam (∑ u, t u • Sum.elim x y u) (y b) = _
      rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single (Sum.inl b)]
      · rw [map_smul, LinearMap.smul_apply, sympL_apply, smul_eq_mul]
        change _ * sympT μ ν lam (Sum.elim x y (Sum.inl b)) (Sum.elim x y (Sum.inr b)) = _
        rw [hform, darbouxForm, ite_eq_left rfl, mul_one]
      · intro u _ hu
        rw [map_smul, LinearMap.smul_apply, sympL_apply, smul_eq_mul]
        change _ * sympT μ ν lam (Sum.elim x y u) (Sum.elim x y (Sum.inr b)) = _
        rw [hform]
        rcases u with b' | b'
        · rw [darbouxForm, ite_eq_right fun h => hu (congrArg _ h), mul_zero]
        · rw [darbouxForm, mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    · change sympL μ ν lam (x b) (∑ u, t u • Sum.elim x y u) = _
      rw [map_sum, Finset.sum_eq_single (Sum.inr b)]
      · rw [map_smul, sympL_apply, smul_eq_mul]
        change _ * sympT μ ν lam (Sum.elim x y (Sum.inl b)) (Sum.elim x y (Sum.inr b)) = _
        rw [hform, darbouxForm, ite_eq_left rfl, mul_one]
      · intro u _ hu
        rw [map_smul, sympL_apply, smul_eq_mul]
        change _ * sympT μ ν lam (Sum.elim x y (Sum.inl b)) (Sum.elim x y u) = _
        rw [hform]
        rcases u with b' | b'
        · rw [darbouxForm, mul_zero]
        · rw [darbouxForm, ite_eq_right fun h => hu (congrArg _ h.symm), mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
  refine ⟨Φ, Ψ, R, ⟨?_, ?_, ?_, ?_⟩, hΦX, ?_⟩
  · -- The substitution preserves the weights.
    intro i
    rw [hΦX]
    refine IsWeightedHomogeneous.sum _ _ _ fun u _ => ?_
    by_cases h0 : R i u = 0
    · rw [h0, C_0, zero_mul]
      exact isWeightedHomogeneous_zero _ _ _
    · have hw : wT' μ ν lam i = darbouxWeight μ ν lam u := by
        rcases u with b | b
        · have h1 : wT μ ν lam i = boxU b := by
            by_contra hne
            exact h0 ((hx b).2 i hne)
          change wT μ ν lam i + _ = _
          rw [h1]
          rfl
        · have h1 : wT μ ν lam i = -boxL b := by
            by_contra hne
            exact h0 ((hy b).2 i hne)
          change wT μ ν lam i + _ = _
          rw [h1]
          rfl
      have h := (isWeightedHomogeneous_C (darbouxWeight μ ν lam) (R i u)).mul
        (isWeightedHomogeneous_X ℂ (darbouxWeight μ ν lam) u)
      rw [zero_add] at h
      rw [hw]
      exact h
  · intro f hf
    apply MvPolynomial.funext
    intro t
    rw [hΦev, map_zero]
    exact eval_eq_zero_of_mem_tangentConeIdeal_chartIdealT hf (hBV t)
  · intro u
    apply MvPolynomial.funext
    intro t
    rw [hΦev, eval_X]
    change eval (B t) (aeval _ (X u)) = _
    rw [aeval_X, Cor44.eval_lp, hℓB]
  · -- `X_i - Ψ(Φ(X_i))` is a linear form that vanishes on `V_T`.
    intro i
    have h1 : X i - Ψ (Φ (X i)) = Cor44.lp (LinearMap.proj i - ∑ u, R i u • ℓ u) := by
      apply MvPolynomial.funext
      intro z
      rw [hΦX, map_sum, map_sub, eval_X, map_sum, Cor44.eval_lp, LinearMap.sub_apply,
        LinearMap.sum_apply]
      refine congrArg (z i - ·) (Finset.sum_congr rfl fun u _ => ?_)
      rw [map_mul, algHom_C, algebraMap_eq, map_mul, eval_C]
      change _ * eval z (aeval _ (X u)) = _
      rw [aeval_X, Cor44.eval_lp]
      rfl
    rw [h1]
    refine lp_mem_tangentConeIdeal_chartIdealT _ fun z hz => ?_
    rw [LinearMap.sub_apply, LinearMap.sum_apply, Fintype.sum_sum_type]
    have h2 := congrFun (hspan z hz) i
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply] at h2
    change z i - _ = 0
    rw [sub_eq_zero]
    refine h2.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ => ?_)
      (Finset.sum_congr rfl fun b _ => ?_))
    · exact mul_comm _ _
    · exact mul_comm _ _
  · intro u w
    rw [← hform, sympT_eq_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    change Sum.elim x y u a * _ * Sum.elim x y w b = _
    ring

end

end UnionCorr.Lagrangian
