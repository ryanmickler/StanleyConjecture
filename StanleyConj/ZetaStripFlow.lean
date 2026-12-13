import StanleyConj.ZetaStripPoisson
import StanleyConj.GenTCMaps

/-!
# Hamiltonian derivations of the tangent ideal

The bracket on the graph descends to lowest ordinary terms. We only
need the case where the Hamiltonian is quadratic, as in §2 of
`notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e, 12 December 2026).
-/

open Geo Matrix MvPolynomial
open scoped Matrix
namespace UnionCorr.StripCone
noncomputable section
open MonSymm
variable {n : ℕ}
local notation "I" => tangentConeIdeal (Yideal n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "GLY" => GL (YCoord n) ℂ
local notation "PolyY" => MvPolynomial (YCoord n) ℂ
local notation "T" => (Polynomial.X : Polynomial ℂ)
local notation "K" => (Polynomial.C : ℂ →+* Polynomial ℂ)
local notation "Pair" => Option (Fin n × Fin n)

open StairTC

/-- Differentiation lowers the order at the origin by at most one. -/
theorem partial_degree {d : ℕ} {f : PolyY} (hf : f ∈ degGe (d+1)) (i : YCoord n) :
    pderiv i f ∈ degGe d := by
  rw [mem_degGe_iff_coeff] at hf ⊢
  intro m hm
  rw [coeff_pderiv, hf _ (by simp [hm]), zero_mul]

/-- A homogeneous element in the tangent ideal can be lifted to a graph
equation differing by a term of strictly higher degree. -/
theorem graph_lift {d : ℕ} {f : PolyY} (hd : f.IsHomogeneous d) (hf : f ∈ I) :
    ∃ g ∈ Yideal n, f - g ∈ degGe (d+1) := by
  obtain ⟨g, hg, r, hr, he⟩ := Submodule.mem_sup.mp ((mem_sup_degGe_succ_iff _ hd).mpr hf)
  exact ⟨g, hg, by rwa [← he, add_sub_cancel_left]⟩

/-- Every ordinary component of a tangent equation is again in the ideal. -/
theorem component_mem {f : PolyY} (hf : f ∈ I) (d : ℕ) :
    homogeneousComponent d f ∈ I := by
  obtain ⟨g, hg, hd, he⟩ := (mem_tangentConeIdeal_iff _ _).mp hf d
  rw [← he]
  exact FreeAux.homogeneousComponent_mem_tangentConeIdeal _ hg hd

/-- Replacing a quadric and a homogeneous equation by lifts does not
change the degree-d part of any summand of their bracket. -/
private theorem bracket_term {d : ℕ} {f g p q : PolyY}
    (hd : f.IsHomogeneous 2) (hk : g.IsHomogeneous (d+1))
    (hp : f - p ∈ degGe 3) (hq : g - q ∈ degGe (d+1+1)) (i j : YCoord n) :
    pderiv i f * pderiv j g - pderiv i p * pderiv j q ∈ degGe (d+1+1) := by
  have he : q ∈ degGe (d+1) := by
    have h := (degGe (d+1)).sub_mem (mem_degGe_of_isHomogeneous hk)
      (degGe_mono (Nat.le_succ _) hq)
    rwa [sub_sub_cancel] at h
  have ha := partial_degree (d := 2) hp i
  have hb := partial_degree hq j
  rw [map_sub] at ha hb
  rw [Nat.add_comm d 1]
  exact mul_sub_mul_mem_degGe (a := 1) (b := d)
    (mem_degGe_of_isHomogeneous hd.pderiv) (partial_degree he _) ha hb

/-- A homogeneous quadratic Hamiltonian in the tangent ideal acts on each
homogeneous tangent equation by a derivation of degree zero. -/
theorem bracket_homogeneous (hn : 4 ≤ n) {f g : PolyY} {d : ℕ}
    (hf : f ∈ I) (hd : f.IsHomogeneous 2) (hg : g ∈ I) (hk : g.IsHomogeneous d) :
    bracket f g ∈ I := by
  cases d with
  | zero =>
    have he : homogeneousComponent 0 g = g := by rw [homogeneousComponent_of_mem hk, if_pos rfl]
    rw [← he, homogeneousComponent_zero]
    simp [bracket]
  | succ d =>
    have hb : (bracket f g).IsHomogeneous (d+1) := by
      unfold bracket
      apply IsHomogeneous.sum
      intro i _
      rw [Nat.add_comm d 1]
      exact (hd.pderiv.mul hk.pderiv).sub (hd.pderiv.mul hk.pderiv)
    obtain ⟨p, hp, hp'⟩ := graph_lift hd hf
    obtain ⟨q, hq, hq'⟩ := graph_lift hk hg
    refine (mem_sup_degGe_succ_iff _ hb).mp (Submodule.mem_sup.mpr
      ⟨_, bracket_graph hn hp hq, bracket f g - bracket p q, ?_, by abel⟩)
    unfold bracket
    rw [← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [sub_sub_sub_comm]
    exact (degGe _).sub_mem (bracket_term hd hk hp' hq' _ _) (bracket_term hd hk hp' hq' _ _)

/-- Every quadric of the scheme tangent ideal generates a derivation
preserving the entire ideal. -/
theorem bracket_mem (hn : 4 ≤ n) {f g : PolyY} (hf : f ∈ I) (hd : f.IsHomogeneous 2)
    (hg : g ∈ I) : bracket f g ∈ I := by
  have he := (I).sum_mem (t := Finset.range (g.totalDegree+1))
    (f := fun d => bracket f (homogeneousComponent d g))
    (fun d _ => bracket_homogeneous hn hf hd (component_mem hg d) (homogeneousComponent_mem _ _))
  simp only [bracket] at he ⊢
  rw [Finset.sum_comm] at he
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum, sum_homogeneousComponent] at he
  simpa only [Finset.sum_sub_distrib] using he

/-- The derivation whose coordinate velocities are c. -/
def velocity (c : YCoord n → PolyY) (f : PolyY) : PolyY :=
  ∑ m, pderiv m f * c m

/-- The affine line in the coordinate ring in direction c. -/
def line (c : YCoord n → PolyY) (m : YCoord n) : Polynomial PolyY :=
  Polynomial.C (X m) + Polynomial.X * Polynomial.C (c m)

/-- A shear has constant velocity on every line in its own direction. -/
def Stationary (c : YCoord n → PolyY) : Prop :=
  ∀ m, aeval (line c) (c m) = Polynomial.C (c m)

/-- Substituting the shear line into the derivation gives ordinary
differentiation with respect to its parameter. -/
theorem velocity_line {c : YCoord n → PolyY} (hc : Stationary c) (f : PolyY) :
    Polynomial.derivative (aeval (line c) f) = aeval (line c) (velocity c f) := by
  rw [derivative_substitution, velocity, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [map_mul, hc]
  simp [line]

/-- Evaluation of a substituted polynomial at a scalar in the coordinate ring. -/
theorem eval_line (c : YCoord n → PolyY) (f : PolyY) (r : PolyY) :
    (aeval (line c) f).eval r = aeval (fun m => X m + r * c m) f := by
  let ev : Polynomial PolyY →ₐ[ℂ] PolyY := {
    Polynomial.evalRingHom r with
    commutes' := fun t => by simp [Polynomial.algebraMap_apply] }
  have he : ev.comp (aeval (R := ℂ) (line c)) = aeval (R := ℂ) (fun m => X m + r * c m) := by
    ext m : 1
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    change (line c m).eval r = _
    simp only [line, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  exact AlgHom.congr_fun he f

/-- In characteristic zero, if the derivation preserves the ideal, all
coefficients of the substituted equation belong to the ideal. -/
theorem line_coeff {c : YCoord n → PolyY} (hc : Stationary c)
    (hv : ∀ f ∈ I, velocity c f ∈ I) (k : ℕ) {f : PolyY} (hf : f ∈ I) :
    (aeval (line c) f).coeff k ∈ I := by
  induction k generalizing f with
  | zero =>
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_line]
    simpa [aeval_X_left] using hf
  | succ k ih =>
    have h := ih (hv f hf)
    rw [← velocity_line hc, Polynomial.coeff_derivative] at h
    have h' := (I).mul_mem_right (C (((k : ℂ)+1)⁻¹)) h
    have hk : (k : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h1 : (k : PolyY)+1 = C ((k:ℂ)+1) := by simp
    rwa [mul_assoc, h1, ← map_mul, mul_inv_cancel₀ hk, map_one, mul_one] at h'

/-- A derivation preserving the tangent ideal whose velocity is constant
along its lines integrates to a shear preserving the full scheme. -/
theorem shear_mem {c : YCoord n → PolyY} (hc : Stationary c)
    (hv : ∀ f ∈ I, velocity c f ∈ I) {f : PolyY} (hf : f ∈ I) :
    aeval (fun m => X m + c m) f ∈ I := by
  have he := eval_line c f 1
  simp only [one_mul] at he
  rw [← he, Polynomial.eval_eq_sum, Polynomial.sum]
  exact (I).sum_mem fun k _ => Ideal.mul_mem_right _ _ (line_coeff hc hv k hf)

end
end UnionCorr.StripCone
