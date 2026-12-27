import StanleyConj.HookRibbonInitialOrbitArcs

/-!
# Primality of the orbit ideal

Codex, `prefix_count.md` §4 at 6ea539c (unpublished). Use the same
parameter for the two independent polynomial families. The labels need
not form a compatible pair.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo MvPolynomial

variable {p : ℕ} {L R : List (ℕ × ℕ)} {x y : NCoord p → ℂ}

/-- Two points of the paired orbit belong to one polynomial family
which is in the orbit outside a finite set of parameter values. -/
theorem orbitPair_arc (hx : x ∈ orbitPair p L R) (hy : y ∈ orbitPair p L R) :
    OrbitArc (orbitPair p L R) x y := by
  obtain ⟨x₁,hx₁,x₂,hx₂,rfl⟩ := hx
  obtain ⟨y₁,hy₁,y₂,hy₂,rfl⟩ := hy
  obtain ⟨V,P,hP,hv₀,hv₁,hv⟩ := matchingOrbit_arc hx₁ hy₁
  obtain ⟨W,Q,hQ,hw₀,hw₁,hw⟩ := matchingOrbit_arc hx₂ hy₂
  refine ⟨fun c => if sitePos (coordSite c) then V c else W c,
    P*Q,mul_ne_zero hP hQ,?_,?_,?_⟩
  · intro c
    cases h : sitePos (coordSite c) <;> simp [h,linePair,hv₀,hw₀]
  · intro c
    cases h : sitePos (coordSite c) <;> simp [h,linePair,hv₁,hw₁]
  intro z hz
  rw [Polynomial.eval_mul,mul_ne_zero_iff] at hz
  refine ⟨_,hv z hz.1,_,hw z hz.2,?_⟩
  funext c
  cases h : sitePos (coordSite c) <;> simp [linePair,h]

/-- The vanishing ideal of a nonempty family joined by such arcs is
prime. A nonvanishing value of each of two polynomials at opposite
ends prevents their product from vanishing on the family. -/
theorem isPrime_of_orbitArc {E : Type} {Y : Set (E → ℂ)} (h : Y.Nonempty)
    (ha : ∀ x ∈ Y, ∀ y ∈ Y, OrbitArc Y x y) :
    (vanishingIdeal ℂ Y).IsPrime := by
  constructor
  · intro he
    obtain ⟨x,hx⟩ := h
    have ho : (1 : MvPolynomial E ℂ) ∈ vanishingIdeal ℂ Y := by rw [he]; trivial
    exact one_ne_zero (by simpa using mem_vanishingIdeal_iff.mp ho _ hx : (1 : ℂ) = 0)
  intro f g hfg
  by_contra! hn
  obtain ⟨hf,hg⟩ := hn
  rw [mem_vanishingIdeal_iff] at hf hg
  push Not at hf hg
  obtain ⟨x,hx,hf⟩ := hf
  obtain ⟨y,hy,hg⟩ := hg
  obtain ⟨W,Q,hQ,hx',hy',hw⟩ := ha x hx y hy
  have he (z : ℂ) (r : MvPolynomial E ℂ) :
      (aeval W r).eval z = aeval (fun c => (W c).eval z) r := by
    rw [← Polynomial.coe_aeval_eq_eval,comp_aeval_apply]
  have hz : Q * aeval W (f*g) = 0 := by
    apply Polynomial.funext
    intro z
    rw [Polynomial.eval_mul,Polynomial.eval_zero,he]
    by_cases hq : Q.eval z = 0
    · rw [hq,zero_mul]
    rw [mem_vanishingIdeal_iff.mp hfg _ (hw z hq),mul_zero]
  rw [_root_.map_mul] at hz
  rcases (mul_eq_zero.mp hz).resolve_left hQ |> mul_eq_zero.mp with h|h
  · exact hf (by rw [← funext hx',← he,h,Polynomial.eval_zero])
  · exact hg (by rw [← funext hy',← he,h,Polynomial.eval_zero])

/-- **The orbit ideal is prime for every pair of lists.** -/
theorem orbitIdeal_isPrime (p : ℕ) (L R : List (ℕ × ℕ)) : (orbitIdeal p L R).IsPrime :=
  isPrime_of_orbitArc ⟨_,signedMatching_mem_orbitPair p L R⟩ fun _ hx _ hy => orbitPair_arc hx hy

end SymFun.HookRibbon.Circular
