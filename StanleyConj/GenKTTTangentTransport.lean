import StanleyConj.GenKTTRankTransport
import StanleyConj.GenKTTCollisionPath
import StanleyConj.HoneycombLimit

/-!
# Tangent transport along the vertical collision

Section 2 of `notes/geometric_ktt/horn_separation.md`, (2)–(3). Let `z` be a horizontally fixed
point where the union tangent space has the same dimension as at the monomial point. We construct a
linear isomorphism from the tangent space at `z` to the tangent space at the monomial point
(`tangent_transport`). It commutes with horizontal scaling. It takes a suitable basis at `z` to the
parts of lowest vertical weight of the basis vectors.

These parts are limits. Vertical scaling moves a tangent vector at `z` along the collision path, and
after multiplication by a power of the parameter it has a limit at parameter zero, which is its part
of lowest vertical weight. The statements below grade the coordinates by the **negative** of the
vertical weight, so that this is the part of highest degree.
-/

open Module MvPolynomial

noncomputable section
namespace UnionCorr.KTT

open WGA StanleySmooth StanleySmooth.Horn StanleySmooth.Horn.Flow

variable {μ ν lam : YoungDiagram} {z : TVar μ ν lam → ℂ}

/-- If `v` is tangent to the union at `p`, then its image under vertical scaling by `t` is tangent
to the union at the image of `p`. The union ideal is the vanishing ideal of `unionSet`, which
vertical scaling preserves. -/
private theorem tan_vertical_scale {T : Triple} {p v : T.V → ℂ}
    (hv : v ∈ T.tangentAt p) (t : ℂˣ) :
    scale (fun i => t ^ T.vertical i) v ∈
      T.tangentAt (scale (fun i => t ^ T.vertical i) p) := by
  let c := fun i => t ^ T.vertical i
  apply mem_tanAt.mpr
  intro f hf
  have hs : aeval (substScale c) f ∈ unionIdeal T.1 T.2.1 T.2.2 := by
    apply mem_vanishingIdeal_iff.mpr
    intro q hq
    rw [aeval_eq_eval, eval_scale]
    exact mem_vanishingIdeal_iff.mp hf _ (T.vertical_mapsTo t hq)
  have he := congrArg (eval p) (along_scale c (C ∘ v) f)
  rw [eval_along, eval_scale, eval_along] at he
  have e₁ : eval p ∘ (C ∘ v) = v := by ext; simp
  have e₂ : eval (scale c p) ∘ conjugate c (C ∘ v) = scale c v := by
    ext i
    simp [conjugate, scale]
  rw [e₁, e₂, mem_tanAt.mp hv _ hs] at he
  exact he.symm

/-- Let `v` be tangent to the union at a horizontally fixed point `z`. Give each coordinate the
negative of its vertical weight as degree. If `v` vanishes in all degrees greater than `d`, then its
part of degree `d` is tangent to the union at the monomial point. This part is the value at
parameter zero of a polynomial family of tangent vectors along the collision path, with exponent `d`
plus the vertical weight at each coordinate. No hypothesis on the tangent dimension or on the
support of the triple is needed. -/
theorem vertical_leading_tangent (hz : XFixedTriple z)
    (v : TVar μ ν lam → ℂ) (hv : v ∈ tanAt (unionIdeal μ ν lam) z)
    (d : ℤ) (hd : ∀ i, d < -(wT μ ν lam i .e2) → v i = 0) :
    degreePart (fun i => -(wT μ ν lam i .e2)) d v ∈ tanAt (unionIdeal μ ν lam) 0 := by
  let T : Triple := (μ, ν, lam)
  let P (i : T.V) := Polynomial.X ^ (T.vertical i).toNat * Polynomial.C (z i)
  let V (i : T.V) := Polynomial.X ^ (d + T.vertical i).toNat * Polynomial.C (v i)
  have hp (a : ℂ) : (fun i => (P i).eval a) = T.collision z a := by
    funext i
    simp only [P, Triple.collision, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
  change ∀ i, d < -T.vertical i → v i = 0 at hd
  have he (u : ℂˣ) : (fun i => (V i).eval (u : ℂ)) =
      (↑(u ^ d) : ℂ) • scale (fun i => u ^ T.vertical i) v := by
    funext i
    simp only [V, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Pi.smul_apply, smul_eq_mul, scale]
    by_cases hi : d < -T.vertical i
    · simp [hd i hi]
    · have heq : u ^ (d + T.vertical i).toNat = u ^ d * u ^ T.vertical i := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add]
      rw [← mul_assoc, ← Units.val_mul, ← Units.val_pow_eq_pow_val, heq]
  have he0 : (fun i => (V i).eval 0) = degreePart (fun i => -T.vertical i) d v := by
    funext i
    rw [degreePart_apply]
    by_cases hi : -T.vertical i = d
    · simp [V, ← hi]
    · by_cases hl : d < -T.vertical i
      · simp [V, hd i hl]
      · simp [V, hi, zero_pow (show (d + T.vertical i).toNat ≠ 0 by omega)]
  have h := Honeycomb.tan_specialize (J := unionIdeal μ ν lam) P V (by
    intro a ha
    let u := Units.mk0 a ha
    change (fun i => (V i).eval (u : ℂ)) ∈ tanAt _ (fun i => (P i).eval (u : ℂ))
    rw [hp, collision_scale (T := T) hz, he]
    exact Submodule.smul_mem _ _ (tan_vertical_scale (T := T) hv u))
  rw [he0, hp, collision_zero (T := T) hz] at h
  exact h

/-- Horizontal scaling preserves the union tangent space at a horizontally fixed point. -/
theorem xScale_mem_tanAt (hz : XFixedTriple z) (a : ℂˣ)
    {v : TVar μ ν lam → ℂ} (hv : v ∈ tanAt (unionIdeal μ ν lam) z) :
    scale (xScale μ ν lam a) v ∈ tanAt (unionIdeal μ ν lam) z := by
  have he : scale (xScale μ ν lam a) z = z := by
    funext i
    by_cases hi : wT μ ν lam i .e1 = 0
    · simp [scale, xScale, hi]
    · simp [scale, hz i hi]
  have h := Honeycomb.tan_scale (T := ⟨μ, ν, lam⟩) hv a
  rw [he] at h
  exact h

section Horizontal

variable {σ : Type} [Fintype σ] {W W₀ W₁ : Submodule ℂ (σ → ℂ)}

/-- A subspace preserved by horizontal doubling is closed under projection
to each horizontal degree. Eliminate the other eigenvalues one at a time,
normalizing each factor to be the identity on degree `d`. -/
private theorem degreePart_mem_of_doubling (h : σ → ℤ)
    (hs : ∀ x ∈ W, scale (fun i => two ^ h i) x ∈ W)
    (d : ℤ) (x : σ → ℂ) (hx : x ∈ W) : degreePart h d x ∈ W := by
  classical
  let a (k : ℤ) : ℂ := ↑(two ^ k)
  have elim (s : Finset ℤ) : ∃ y ∈ W, (∀ i, h i = d → y i = x i) ∧
      ∀ i, h i ∈ s → h i ≠ d → y i = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x, hx, fun _ _ => rfl, fun _ hi => (Finset.notMem_empty _ hi).elim⟩
    | @insert k s _ ih =>
      obtain ⟨y, hy, hd, hz⟩ := ih
      by_cases hk : k = d
      · refine ⟨y, hy, hd, fun i hi hi' => hz i ?_ hi'⟩
        exact (Finset.mem_insert.mp hi).resolve_left (fun h => hi' (h.trans hk))
      have hne : a d - a k ≠ 0 := by
        intro he
        apply (two_ne_one (d - k)).mpr (sub_ne_zero.mpr (Ne.symm hk))
        have hu : two ^ d = two ^ k := Units.ext (sub_eq_zero.mp he)
        rw [zpow_sub, hu, mul_inv_cancel]
      let u := scale (fun i => two ^ h i) y
      have hu (i : σ) : u i = a (h i) * y i := rfl
      refine ⟨(a d - a k)⁻¹ • (u - a k • y),
        W.smul_mem _ (W.sub_mem (hs _ hy) (W.smul_mem _ hy)), ?_, ?_⟩
      · intro i hi
        simp only [Pi.smul_apply, Pi.sub_apply, hu, smul_eq_mul, hi, hd i hi]
        rw [← sub_mul, inv_mul_cancel_left₀ hne]
      · intro i hi hi'
        simp only [Pi.smul_apply, Pi.sub_apply, hu, smul_eq_mul]
        rcases Finset.mem_insert.mp hi with hki | hsi
        · rw [hki, sub_self, mul_zero]
        · rw [hz i hsi hi', mul_zero, mul_zero, sub_self, mul_zero]
  obtain ⟨y, hy, hd, hz⟩ := elim (Finset.univ.image h)
  have he : degreePart h d x = y := by
    funext i
    rw [degreePart_apply]
    split
    next hi => exact (hd i hi).symm
    next hi => exact (hz i (Finset.mem_image_of_mem h (Finset.mem_univ i)) hi).symm
  exact he.symm ▸ hy

/-- Take the horizontal degree-preserving part of a triangular equivalence.
At coordinate `i` only the input of horizontal weight `h i` contributes. This
preserves leading parts for `g`, so the resulting map is again bijective. -/
private theorem horizontal_transport (g h : σ → ℤ)
    (h₁ : ∀ x ∈ W₁, scale (fun i => two ^ h i) x ∈ W₁)
    (h₀ : ∀ x ∈ W₀, scale (fun i => two ^ h i) x ∈ W₀)
    (e : W₁ ≃ₗ[ℂ] W₀) (he : ∀ x : W₁, SameLeadingPart g x (e x)) :
    ∃ f : W₁ ≃ₗ[ℂ] W₀, (∀ x : W₁, SameLeadingPart g x (f x)) ∧
      ∀ (a : ℂˣ) (x y : W₁), y.val = scale (fun i => a ^ h i) x →
        (f y).val = scale (fun i => a ^ h i) (f x) := by
  let P (k : ℤ) : W₁ →ₗ[ℂ] W₁ :=
    ((degreePart h k).comp W₁.subtype).codRestrict W₁
      (fun x => degreePart_mem_of_doubling h h₁ k _ x.property)
  let Q (k : ℤ) : W₀ →ₗ[ℂ] W₀ :=
    ((degreePart h k).comp W₀.subtype).codRestrict W₀
      (fun x => degreePart_mem_of_doubling h h₀ k _ x.property)
  let F : W₁ →ₗ[ℂ] W₀ :=
    ∑ k ∈ Finset.univ.image h, Q k ∘ₗ e.toLinearMap ∘ₗ P k
  have coord (x : W₁) (i : σ) : (F x).val i = (e (P (h i) x)).val i := by
    unfold F
    rw [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply,
      Finset.sum_eq_single_of_mem (h i) (Finset.mem_image_of_mem h (Finset.mem_univ i))]
    · exact ite_eq_left rfl
    · intro k _ hk
      change degreePart h k (e (P k x)) i = 0
      rw [degreePart_apply, ite_eq_right (Ne.symm hk)]
  have hF (x : W₁) : SameLeadingPart g x (F x) := by
    intro d hx i hi
    have hcut (j : σ) (hj : d < g j) : (P (h i) x).val j = 0 := by
      change degreePart h (h i) x j = 0
      simp [degreePart_apply, hx j hj]
    rw [coord, he _ d hcut i hi]
    change degreePart h (h i) x i = x.val i
    rw [degreePart_apply, ite_eq_left rfl]
  have hinj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hzero := (hF x).symm
    rw [hx] at hzero
    exact Subtype.ext (funext fun i => hzero (g i) (fun _ _ => rfl) i le_rfl)
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.finrank_eq).mp hinj
  refine ⟨LinearEquiv.ofBijective F ⟨hinj, hsurj⟩, hF, fun a x y hy => ?_⟩
  funext i
  have hP : P (h i) y = (↑(a ^ h i) : ℂ) • P (h i) x := by
    apply Subtype.ext
    funext j
    change degreePart h (h i) y j = (↑(a ^ h i) : ℂ) * degreePart h (h i) x j
    by_cases hj : h j = h i <;> simp [degreePart_apply, hy, scale, hj]
  change (F y).val i = (↑(a ^ h i) : ℂ) * (F x).val i
  rw [coord, coord, hP, map_smul]
  rfl

end Horizontal

/-- **Transport of the tangent space to the monomial point.** Let `z` be horizontally fixed, and
suppose that the union tangent spaces at `z` and at the monomial point have the same dimension. Then
there is a linear isomorphism `e` from the tangent space at `z` to the tangent space at the monomial
point with the following properties. The degree of a coordinate is the negative of its vertical
weight.

* The vectors `x` and `e x` have the same part of highest degree (`SameLeadingPart`).
* The map `e` commutes with every horizontal scaling.
* There are a basis `b₁` at `z`, a basis `b₀` at the monomial point and degrees `δ` such that `e`
  takes `b₁ j` to `b₀ j`, the vector `b₁ j` vanishes in degrees greater than `δ j`, and `b₀ j` is
  its part of degree `δ j`. -/
theorem tangent_transport (hz : XFixedTriple z)
    (hr : finrank ℂ (tanAt (unionIdeal μ ν lam) 0) =
      finrank ℂ (tanAt (unionIdeal μ ν lam) z)) :
    ∃ e : tanAt (unionIdeal μ ν lam) z ≃ₗ[ℂ] tanAt (unionIdeal μ ν lam) 0,
      (∀ x : tanAt (unionIdeal μ ν lam) z,
        SameLeadingPart (fun i => -(wT μ ν lam i .e2)) x (e x)) ∧
      (∀ (a : ℂˣ) (x : tanAt (unionIdeal μ ν lam) z),
        (e ⟨scale (xScale μ ν lam a) x, xScale_mem_tanAt hz a x.property⟩).val =
          scale (xScale μ ν lam a) (e x)) ∧
      ∃ (b₁ : Basis (Fin (finrank ℂ (tanAt (unionIdeal μ ν lam) 0))) ℂ
          (tanAt (unionIdeal μ ν lam) z))
        (b₀ : Basis (Fin (finrank ℂ (tanAt (unionIdeal μ ν lam) 0))) ℂ
          (tanAt (unionIdeal μ ν lam) 0))
        (δ : Fin (finrank ℂ (tanAt (unionIdeal μ ν lam) 0)) → ℤ),
        ∀ j, e (b₁ j) = b₀ j ∧
          (∀ i, δ j < -(wT μ ν lam i .e2) → (b₁ j).val i = 0) ∧
          (b₀ j).val = degreePart (fun i => -(wT μ ν lam i .e2)) (δ j) (b₁ j) := by
  let g := fun i => -(wT μ ν lam i .e2)
  let h := fun i => wT μ ν lam i .e1
  obtain ⟨e, he, b₁, b₀, δ, hb⟩ := rank_transport g hr (vertical_leading_tangent hz)
  have h0 : XFixedTriple (0 : TVar μ ν lam → ℂ) := fun _ _ => rfl
  obtain ⟨f, hf, heq⟩ := horizontal_transport g h
    (fun _ hx => xScale_mem_tanAt hz two hx) (fun _ hx => xScale_mem_tanAt h0 two hx) e he
  refine ⟨f, hf, fun a x => heq a x _ rfl, b₀.map f.symm, b₀, δ, fun j => ?_⟩
  rw [Basis.map_apply, LinearEquiv.apply_symm_apply]
  have hpure (i : TVar μ ν lam) (hi : g i ≠ δ j) : (b₀ j).val i = 0 := by
    rw [(hb j).2.2, degreePart_apply, ite_eq_right hi]
  have hs := hf (f.symm (b₀ j))
  rw [LinearEquiv.apply_symm_apply] at hs
  have hagree := hs.symm (δ j) (fun i hi => hpure i hi.ne')
  refine ⟨rfl, fun i hi => (hagree i hi.le).trans (hpure i hi.ne'), ?_⟩
  funext i
  rw [degreePart_apply]
  split
  next hi => exact (hagree i hi.ge).symm
  next hi => exact hpure i hi

end UnionCorr.KTT

end
