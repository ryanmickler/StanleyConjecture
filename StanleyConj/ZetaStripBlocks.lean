import StanleyConj.ZetaStripQuadrics

/-!
# Linear symmetries after the changes of matrix bases

The scalar test in §3 of `notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e, 12 December 2026)
determines the entire endomorphism of the B block. In the normalized
coordinates the mixed part of the product equation tests Q on every
invertible matrix. This avoids an argument about the components of the
reduced cone.
-/

open Geo MvPolynomial Matrix
open scoped Matrix
namespace UnionCorr.StripCone
noncomputable section
open MonSymm
variable {n : ℕ}
local notation "PolyY" => MvPolynomial (YCoord n) ℂ
local notation "I" => tangentConeIdeal (Yideal n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "T" => (Polynomial.X : Polynomial ℂ)
local notation "K" => (Polynomial.C : ℂ →+* Polynomial ℂ)

/-- If a homogeneous tangent equation has linear and quadratic terms in
the high coordinates A and b, its linear term vanishes on the graph. -/
theorem linear_term_zero (hn : 4 ≤ n) {d : ℕ} {f : PolyY} (hf : f ∈ I)
    (hd : f.IsHomogeneous d) {a b u v : ℂ} {A B : Mat} (hz : point a A B b ∈ Yset n)
    (he : ∀ r : ℂ, aeval (point a (r • A) B (r*b)) f = r*u + r^2*v) : u = 0 := by
  let z := point a A B b
  have hx (r : Polynomial ℂ) : aeval (highScale r z) f = r * K u + r^2 * K v := by
    apply Polynomial.funext
    intro t
    have h : (Polynomial.aeval t).comp (aeval (R := ℂ) (highScale r z)) =
        aeval (R := ℂ) (point a (r.eval t • A) B (r.eval t * b)) := by
      ext m
      rcases m with _ | (_ | _ | _) <;>
        simp [Polynomial.coe_aeval_eq_eval, highScale, z, point]
    have hh := AlgHom.congr_fun h f
    rw [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, he] at hh
    rw [hh]
    simp
  have h := arc_difference (highScale_arc hn hz 1 (by norm_num))
    (highScale_arc hn hz (-1) (by norm_num)) (p := T ^ (n-3)) (by
      intro i
      by_cases hi : High i
      · rw [highScale_high hi, highScale_high hi]
        exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      · simp only [highScale_low hi, sub_self, dvd_zero]) hf hd
  change _ ∣ aeval (highScale _ z) f - aeval (highScale _ z) f at h
  rw [hx, hx, map_neg, map_one, mul_one, mul_neg_one, neg_sq, add_sub_add_right_eq_sub,
    neg_mul, sub_neg_eq_add, ← mul_add, mul_comm (T ^ 2),
    mul_dvd_mul_iff_left (pow_ne_zero _ Polynomial.X_ne_zero)] at h
  have hc := Polynomial.X_pow_dvd_iff.mp h 0 (by decide)
  rw [Polynomial.coeff_zero_eq_eval_zero] at hc
  simpa using hc

/-- A block form after removing changes of bases and simultaneous transpose.
The endomorphisms Q and R are initially unrestricted. -/
def HasBlocks (F : GL (YCoord n) ℂ) (v w : ℂ) (Q R : Mat →ₗ[ℂ] Mat)
    (l : Mat →ₗ[ℂ] ℂ) (N : Mat) : Prop :=
  ∀ a A B b, F.val *ᵥ point a A B b =
    point (v*a + l A) A (Q B + (R A + b • N)) (w*b)

/-- Evaluating the transformed product equation computes the corresponding
matrix entry at the image of the point. -/
theorem eval_product (F : GL (YCoord n) ℂ) (z : YCoord n → ℂ)
    {a b : ℂ} {A B : Mat} (h : F.val *ᵥ z = point a A B b) (i k : Fin n) :
    aeval z (linSubst F (productEquation i k)) =
      (A * B) i k + (if i = k then a*b else 0) := by
  have h' : (aeval (R := ℂ) z).comp (linSubst F) = aeval (R := ℂ) (point a A B b) := by
    ext m
    rw [AlgHom.comp_apply, aeval_X, ← h]
    simp [mulVec, dotProduct]
  rw [← AlgHom.comp_apply, h']
  by_cases he : i = k <;> simp [productEquation, he, point, Matrix.mul_apply]

/-- The pullback of a product equation by a linear symmetry is still a
homogeneous quadratic equation of the tangent cone. -/
theorem product_pullback {F : GL (YCoord n) ℂ} (hF : F ∈ linSymm I) (i k : Fin n) :
    linSubst F (productEquation i k) ∈ I ∧
      (linSubst F (productEquation i k)).IsHomogeneous 2 := by
  refine ⟨(show (I).map (linSubst F) ≤ I from hF)
    (Ideal.mem_map_of_mem _ (productEquation_mem i k)), ?_⟩
  exact (productEquation_degree i k).aeval _ (fun j => by
    simpa only [linSubst_X] using linSubst_X_isHomogeneous F j)


/-- The mixed product equation on the graph already determines Q after
left multiplication by the adjugate. -/
theorem HasBlocks.adjugate_mul_Q {F : GL (YCoord n) ℂ} {v w : ℂ}
    {Q R : Mat →ₗ[ℂ] Mat} {l : Mat →ₗ[ℂ] ℂ} {N : Mat}
    (hn : 4 ≤ n) (hF : F ∈ linSymm I)
    (h : HasBlocks F v w Q R l N) (B : Mat) :
    B.adjugate * Q B = (v*w*B.det) • (1 : Mat) := by
  have hz : point (-B.det) B.adjugate B 1 ∈ Yset n := by
    have hB : matBY (point (-B.det) B.adjugate B 1) = B := rfl
    refine ⟨one_ne_zero, fun i j => ?_, ?_⟩ <;> rw [hB] <;> simp [point]
  apply Matrix.ext
  intro i k
  apply sub_eq_zero.mp
  obtain ⟨hf, hd⟩ := product_pullback hF i k
  apply linear_term_zero hn hf hd hz
    (v := (B.adjugate * (R B.adjugate + N)) i k + if i = k then l B.adjugate * w else 0)
  intro r
  rw [eval_product _ _ (h _ _ _ _), map_smul, map_smul, mul_one, ← smul_add, mul_add,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split <;> ring

/-- With A normalized to the identity action, any linear symmetry in block
form acts on B by the product of its pivot scalars, modulo the shears.
This conclusion uses the scheme equations and allows arbitrary Q at the outset. -/
theorem HasBlocks.Q_eq {F : GL (YCoord n) ℂ} {v w : ℂ}
    {Q R : Mat →ₗ[ℂ] Mat} {l : Mat →ₗ[ℂ] ℂ} {N : Mat}
    (hn : 4 ≤ n) (hF : F ∈ linSymm I)
    (h : HasBlocks F v w Q R l N) (B : Mat) : Q B = (v*w) • B := by
  have hi (M : Mat) (hm : M.det ≠ 0) : Q M = (v*w) • M := by
    have he := congrArg (fun D => M * D) (h.adjugate_mul_Q hn hF M)
    rw [← mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, one_mul, Matrix.mul_smul,
      mul_one, mul_comm (v*w), mul_smul] at he
    exact smul_right_injective _ hm he
  obtain ⟨t, ht⟩ : ∃ t : ℂ, B.charpoly.eval t ≠ 0 := by
    by_contra! h0
    exact B.charpoly_monic.ne_zero (Polynomial.funext fun t => by simp [h0])
  rw [Matrix.eval_charpoly, show Matrix.scalar (Fin n) t = t • (1 : Mat) by
    rw [Matrix.smul_one_eq_diagonal]; rfl] at ht
  have he := hi _ ht
  rw [map_sub, map_smul, hi 1 (by simp), smul_sub, smul_comm t] at he
  exact sub_right_injective he

/-- When B is singular, the specialization with b of order n−2 gives
the cone point (0, adj(B), B, 0). -/
theorem singular_component (hn : 4 ≤ n) (B : Mat) (hB : B.det = 0)
    {d : ℕ} {f : PolyY} (hf : f ∈ I) (hd : f.IsHomogeneous d) :
    aeval (point 0 B.adjugate B 0) f = 0 := by
  let x : YCoord n → Polynomial ℂ
    | .c .Bp => T ^ (n-3)
    | m => K (point 0 B.adjugate B 0 m)
  have hx : GraphArc 1 x := by
    intro t ht
    let z := fun i => t ^ 1 * (x i).eval t
    have hz : matBY z = t • B := by ext j i; simp [z, matBY, x, point]
    have hb : z (.c .Bp) = t * t ^ (n-3) := by simp [z, x]
    have hb' : z (.c .Bp) ≠ 0 := by rw [hb]; exact mul_ne_zero ht (pow_ne_zero _ ht)
    change z ∈ Yset n
    refine ⟨hb', fun i j => ?_, ?_⟩
    · rw [hz, eq_div_iff hb', hb, adjugate_smul, Fintype.card_fin, Matrix.smul_apply,
        smul_eq_mul, show n-1 = 2+(n-3) by omega, pow_add]
      simp [z, x, point]
      ring
    · rw [hz, det_smul, hB]
      simp [z, x, point]
  have he : (fun i => (x i).eval 0) = point 0 B.adjugate B 0 := by
    funext m
    rcases m with _ | (_ | _ | _) <;> simp [x, point, zero_pow (show n-3 ≠ 0 by omega)]
  rw [← he]
  exact hx.specialize (by decide) hf hd

/-- A complex point satisfies the homogeneous equations of the cone. -/
def ConePoint (z : YCoord n → ℂ) : Prop :=
  ∀ ⦃d : ℕ⦄ ⦃f : PolyY⦄, f ∈ I → f.IsHomogeneous d → aeval z f = 0

/-- Linear symmetries preserve the complex points of the cone. -/
theorem ConePoint.map {z : YCoord n → ℂ} (hz : ConePoint z)
    {F : GL (YCoord n) ℂ} (hF : F ∈ linSymm I) : ConePoint (F.val *ᵥ z) := by
  intro d f hf hd
  have h : (aeval (R := ℂ) z).comp (linSubst F) = aeval (R := ℂ) (F.val *ᵥ z) := by
    ext m
    simp [mulVec, dotProduct]
  rw [← h, AlgHom.comp_apply]
  exact hz ((show (I).map (linSubst F) ≤ I from hF) (Ideal.mem_map_of_mem _ hf))
    (hd.aeval _ (fun j => by simpa only [linSubst_X] using linSubst_X_isHomogeneous F j))

/-- Simultaneous transposition preserves the cone. -/
theorem ConePoint.transpose {a b : ℂ} {A B : Mat} (hz : ConePoint (point a A B b)) :
    ConePoint (point a Aᵀ Bᵀ b) := by
  intro d f hf hd
  have hm := tangentConeIdeal_map_le _ (fun j => by
    rw [Zeta.Group.trHomY, rename_X]; exact isHomogeneous_X ℂ _) _ _ (Zeta.Group.Yideal_map_trHomY (n := n))
  have ht := hz (hm (Ideal.mem_map_of_mem _ hf)) (hd.rename_isHomogeneous)
  have he : Zeta.Group.trY (point a A B b) = point a Aᵀ Bᵀ b := by
    funext m
    rcases m with _ | (_ | _ | _) <;> rfl
  simpa [Zeta.Group.eval_trHomY, he] using ht

/-- At b = 0 the matrix product AB must vanish. -/
theorem ConePoint.mul_zero {a : ℂ} {A B : Mat} (hz : ConePoint (point a A B 0)) :
    A * B = 0 := by
  ext i k
  have h := hz (productEquation_mem i k) (productEquation_degree i k)
  simpa [productEquation, point, Matrix.mul_apply, apply_ite] using h

/-- Both orders of multiplication by the shear vanish on singular adjugates.
The scalar part of the B block drops out by the adjugate identity. -/
theorem HasBlocks.annihilate {F : GL (YCoord n) ℂ} {v w : ℂ}
    {Q R : Mat →ₗ[ℂ] Mat} {l : Mat →ₗ[ℂ] ℂ} {N : Mat}
    (hn : 4 ≤ n) (hF : F ∈ linSymm I) (h : HasBlocks F v w Q R l N)
    (B : Mat) (hB : B.det = 0) :
    B.adjugate * R B.adjugate = 0 ∧ R B.adjugate * B.adjugate = 0 := by
  have hz : ConePoint (point 0 B.adjugate B 0) := fun _ _ => singular_component hn B hB
  have hw := hz.map hF
  rw [h, h.Q_eq hn hF, mul_zero, mul_zero, zero_smul, add_zero, zero_add] at hw
  have h1 := hw.mul_zero
  have h2 := congrArg Matrix.transpose hw.transpose.mul_zero
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h2
  constructor
  · simpa [mul_add, Matrix.mul_smul, Matrix.adjugate_mul, hB] using h1
  · simpa [add_mul, Matrix.smul_mul, Matrix.mul_adjugate, hB] using h2

end
end UnionCorr.StripCone
