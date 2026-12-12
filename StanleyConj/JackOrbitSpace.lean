import StanleyConj.JackOrbitLimit
import StanleyConj.JackTableauSpecialization

/-!
# Orbit spaces in the Jack limit

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), Lemma 2.3, p. 4, Corollary
3.3, p. 6, and Theorem 4.10, p. 11, motivate the permutation and restriction arguments. We
work with degree-`d` coefficient functions obtained by taking the Jack limit in the
interpolation spaces of F. Knop, *Symmetric and Non-Symmetric Quantum Capelli Polynomials*,
[arXiv:q-alg/9603028v1](https://arxiv.org/abs/q-alg/9603028v1), Corollaries 2.6 and 3.2 and
Theorem 3.9, pp. 4–7.
-/

noncomputable section
open scoped Classical
open KnopInterp KnopTopPart JackLimit MvPolynomial Finset
namespace SymFun.KnopSahi
variable {n m : ℕ}

/-- `Orbital a f` means that one polynomial in Knop's interpolation space for `a` has regular
coefficients in degree `|a|` with residues `f b` for all `|b| = |a|`. Values of `f` in other
degrees are unrestricted. -/
def Orbital (a : Fin n → ℕ) (f : (Fin n → ℕ) → K) : Prop :=
  ∃ g ∈ orbitSpace macQ macT a, ∀ b, size b = size a →
    IsInt (ι (coeff (mono b) g)) ∧ res (ι (coeff (mono b) g)) = f b

/-- Every variable permutation of a top component with an interpolation lift admits a lift in
the same orbit space. For adjacent swaps we use Knop's Corollary 3.2, p. 5, and
`Reduces.heckeBar_top`. -/
theorem permute_top {a : Fin (n+1) → ℕ} (p : Equiv.Perm (Fin (n+1)))
    {f : MvPolynomial (Fin (n+1)) K}
    (hf : ∃ g ∈ orbitSpace macQ macT a, Reduces (homogeneousComponent (size a) g) f) :
    ∃ g ∈ orbitSpace macQ macT a, Reduces (homogeneousComponent (size a) g) (rename p f) := by
  have hp : p ∈ Submonoid.closure (Set.range (stepSwap (n := n))) := by
    rw [show Submonoid.closure _ = ⊤ from Equiv.Perm.mclosure_swap_castSucc_succ n]
    trivial
  induction hp using Submonoid.closure_induction generalizing f with
  | mem s hs =>
    obtain ⟨i,rfl⟩ := hs
    obtain ⟨g,hg,hr⟩ := hf
    exact ⟨_,heckeBar_mem_orbitSpace generic_macQ_macT i hg,hr.heckeBar_top i⟩
  | one => simpa using hf
  | mul p q _ _ ih jh =>
    simpa only [rename_rename, Equiv.Perm.coe_mul] using ih (jh hf)

/-- Renaming the variables by p pulls back an exponent vector b to b ∘ p. -/
theorem coeff_rename_perm {R : Type} [CommRing R] (p : Equiv.Perm (Fin n))
    (f : MvPolynomial (Fin n) R) (b : Fin n → ℕ) :
    coeff (mono b) (rename p f) = coeff (mono (b ∘ p)) f := by
  rw [← coeff_rename_mapDomain p p.injective f, mapDomain_mono,
    show (b ∘ p) ∘ p.symm = b from funext fun i => by simp]

/-- If `b` is a rearrangement of `a`, the degree-`|a|` coefficients of every variable
permutation of `nonsymF b` lie in the limiting orbit space of `a`. -/
theorem orbital_nonsymF {a b : Fin (n+1) → ℕ} (h : InOrbit a b) (p : Equiv.Perm (Fin (n+1))) :
    Orbital a (fun c => coeff (mono (c ∘ p)) (nonsymF b)) := by
  obtain ⟨g,hd,hg,hr⟩ := nonsymF_interpolates b
  rw [size_eq_of_inOrbit h] at hd hg hr
  have ho : g ∈ orbitSpace macQ macT a :=
    ⟨hd,fun c hc hn => hg c hc (fun e => hn (e.symm ▸ h))⟩
  obtain ⟨u,hu,v,hv,hv'⟩ := permute_top p ⟨g,ho,hr⟩
  refine ⟨u,hu,fun c hc => ?_⟩
  have he := congrArg (coeff (mono c)) hv
  rw [coeff_map, coeff_homogeneousComponent, if_pos (by rw [Finsupp.degree_eq_sum]; exact hc)] at he
  dsimp only
  rw [← he, ← coeff_rename_perm, ← hv', coeff_map]
  exact ⟨isInt_iff_mem.mpr (coeff (mono c) v).prop,rfl⟩

/-- The coefficient of any monomial in a symmetric function depends only
on the orbit of the exponent vector. -/
theorem coeff_orbit {R : Type} [Field R] (f : SymFun R) {a b : Fin n → ℕ} (h : InOrbit a b) :
    coeff (mono b) (toPoly n f) = coeff (mono a) (toPoly n f) := by
  obtain ⟨p,rfl⟩ := h
  rw [← coeff_rename_perm, toPoly_isSymmetric]

/-- For `IsJackP jackAlpha P` and `|λ| = n + 1`, the coefficients of `P_λ` in `n + 1`
variables belong to the limiting orbit space of the padded partition.

Knop's Theorem 3.9, p. 7, identifies the top component of the symmetric interpolation
polynomial. We take its monic Jack limit using I. G. Macdonald, [*Symmetric Functions and Hall
Polynomials*](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf), 2nd ed. (1995), VI
(10.13)–(10.14), p. 379. -/
theorem orbital_jackP {P : YoungDiagram → SymFun K} (hP : IsJackP jackAlpha P)
    {lam : YoungDiagram} (hl : lam.size = n+1) :
    Orbital (ydFun (n+1) lam) (fun b => coeff (mono b) (toPoly (n+1) (P lam))) := by
  obtain ⟨Q,hQ⟩ := macdonald1995_vi_eq_4_7_existence
  rw [jackP_unique hP (isJackP_limit hQ)]
  refine ⟨_,P_mem_orbitSpace generic_macQ_macT _,fun b hb => ?_⟩
  have hd : Finsupp.degree (mono b) = lam.size := by
    rw [Finsupp.degree_eq_sum]
    exact hb.trans (size_ydFun (lam.length_le_size.trans hl.le))
  have he := congrArg (coeff (mono b))
    (knop_q_alg_9603028v1_thm_3_9_top_part_sym_interp hQ hl)
  rw [coeff_homogeneousComponent, if_pos hd] at he
  dsimp only
  rw [he, coeff_orbit _ (inOrbit_sortC b), coeff_orbit (resSym (Q lam)) (inOrbit_sortC b)]
  have h := monCoeff_resSym (int_macP hQ lam) (n+1) (ydOfFun (sortC b) (antitone_sortC b))
  unfold monCoeff at h
  rw [show expVec (ydOfFun (sortC b) (antitone_sortC b)) (n+1) = mono (sortC b)
    from congrArg mono (ydFun_ydOfFun (antitone_sortC b))] at h
  exact h

/-- Appending zero to two compositions preserves their orbit relation. -/
theorem orbit_snoc {a b : Fin n → ℕ} (h : InOrbit a b) :
    InOrbit (Fin.snoc a 0) (Fin.snoc b 0) := by
  obtain ⟨p,rfl⟩ := h
  refine ⟨permSnoc p, funext fun i => ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- If a partition and a composition with an appended zero are in the same
orbit, deleting the last zero preserves the orbit relation. -/
theorem orbit_unsnoc {a b : Fin n → ℕ} (ha : Antitone a)
    (h : InOrbit (Fin.snoc a 0) (Fin.snoc b 0)) : InOrbit a b := by
  have he := eq_of_inOrbit_of_antitone (antitone_snoc_zero ha)
    (antitone_snoc_zero (antitone_sortC b)) (h.trans (orbit_snoc (inOrbit_sortC b).symm))
  have he' : a = sortC b := funext fun i => by
    simpa using congrFun he.symm i.castSucc
  rw [he']
  exact inOrbit_sortC b

/-- If `a` is weakly decreasing, restricting an orbital coefficient function for `(a,0)` to
exponents ending in zero gives one for `a`. This extends the specialization in Knop–Sahi
Corollary 3.3, p. 6, to the limiting space by setting the last variable to `t⁻ⁿ` before taking
top degree. -/
theorem Orbital.drop {a : Fin n → ℕ} (ha : Antitone a) {f : (Fin (n+1) → ℕ) → K}
    (hf : Orbital (Fin.snoc a 0) f) : Orbital a (fun b => f (Fin.snoc b 0)) := by
  obtain ⟨g,hg,hr⟩ := hf
  have hd := hg.1
  rw [size_snoc_zero] at hd
  refine ⟨restr (cst macT n) g, ⟨(totalDegree_restr_le _ _).trans hd,?_⟩,?_⟩
  · intro b hb hn
    rw [eval_restr, cst, ← bar_snoc_zero]
    exact hg.2 _ (by rw [size_snoc_zero, size_snoc_zero]; exact hb)
      (fun h => hn (orbit_unsnoc ha h))
  · intro b hb
    rw [coeff_restr _ _ (hd.trans hb.ge)]
    exact hr _ (by rw [size_snoc_zero, size_snoc_zero]; exact hb)

/-- Extend a composition to `m` entries by trailing zeros, truncating it if `m` is smaller. -/
def padTo (m : ℕ) (b : Fin n → ℕ) (i : Fin m) : ℕ :=
  if h : i.val < n then b ⟨i.val,h⟩ else 0

/-- If `ℓ(λ) ≤ n ≤ m`, restriction from `m` to `n` variables preserves the limiting orbit
space indexed by `λ`. On coefficient functions this pads each exponent with zeros. -/
theorem Orbital.restrict {lam : YoungDiagram} (hl : lam.length ≤ n) (h : n ≤ m)
    {f : (Fin m → ℕ) → K} (hf : Orbital (ydFun m lam) f) :
    Orbital (ydFun n lam) (fun b => f (padTo m b)) := by
  induction h with
  | refl =>
    simpa [show (padTo n : (Fin n → ℕ) → Fin n → ℕ) = id by
      funext b i; simp [padTo]] using hf
  | @step k h ih =>
    have he : ydFun (k+1) lam = Fin.snoc (ydFun k lam) 0 := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        exact YoungDiagram.rowLen_eq_zero_of_length_le (hl.trans h)
      · rw [Fin.snoc_castSucc]; rfl
    rw [he] at hf
    have hp (b : Fin n → ℕ) : padTo (k+1) b = Fin.snoc (padTo k b) 0 := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [padTo, Nat.not_lt.mpr h]
      · rw [Fin.snoc_castSucc]; rfl
    simp_rw [hp]
    exact ih (hf.drop (antitone_ydFun k lam))

end SymFun.KnopSahi
