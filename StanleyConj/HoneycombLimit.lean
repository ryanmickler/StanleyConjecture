import StanleyConj.HoneycombFormula

/-!
# Specialization of row coefficients at a collision

For the geometric inclusion in §3 of `notes/stanley_8_5/canonical_diagram/interval_rule.md`
(6d4d077), it suffices to construct a filtered tangent at a single
separated point. We prove the specialization using polynomial curves.
The leading coefficient of a tangent is tangent at the monomial point.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram


open WGA KTT Horn Horn.Flow MvPolynomial
variable {T : Triple} {n : ℕ} {σ : Type} [Fintype σ]

/-- A tangent vector transports by abscissa scaling to the scaled point. -/
theorem tan_scale {p v : Vectors T} (hv : v ∈ tanAt (unionIdeal T.μ T.ν T.lam) p)
    (t : ℂˣ) :
    scale (xScale T.μ T.ν T.lam t) v ∈
      tanAt (unionIdeal T.μ T.ν T.lam) (scale (xScale T.μ T.ν T.lam t) p) := by
  let c := xScale T.μ T.ν T.lam t
  apply mem_tanAt.mpr
  intro f hf
  have hs : aeval (substScale c) f ∈ unionIdeal T.μ T.ν T.lam := by
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    rw [aeval_eq_eval, eval_scale]
    exact mem_vanishingIdeal_iff.mp hf _ (mapsTo_xScale _ _ _ t hz)
  have he := congrArg (eval p) (along_scale c (C ∘ v) f)
  rw [eval_along, eval_scale, eval_along] at he
  have e₁ : eval p ∘ (C ∘ v) = v := by ext; simp
  have e₂ : eval (scale c p) ∘ conjugate c (C ∘ v) = scale c v := by
    ext i
    simp [conjugate, scale]
  rw [e₁,e₂,mem_tanAt.mp hv _ hs] at he
  exact he.symm

/-- Polynomial families of tangent vectors over a punctured line are
tangent at zero as well. No regularity assumption on the fiber is needed. -/
theorem tan_specialize {J : Ideal (MvPolynomial σ ℂ)}
    (p v : σ → Polynomial ℂ)
    (h : ∀ t : ℂ, t ≠ 0 →
      (fun i => (v i).eval t) ∈ tanAt J (fun i => (p i).eval t)) :
    (fun i => (v i).eval 0) ∈ tanAt J (fun i => (p i).eval 0) := by
  apply mem_tanAt.mpr
  intro f hf
  let g := ∑ i, (aeval p (pderiv i f)) * v i
  have he (t : ℂ) : g.eval t =
      derivAt (fun i => (p i).eval t) f (fun i => (v i).eval t) := by
    have heval : (Polynomial.evalRingHom t).comp (aeval p).toRingHom =
        eval (fun i => (p i).eval t) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; simp
    rw [derivAt_apply]
    change Polynomial.evalRingHom t (∑ i, aeval p (pderiv i f) * v i) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    exact congrArg (· * (v i).eval t) (RingHom.congr_fun heval (pderiv i f))
  have hg : g = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono _ (Set.finite_singleton (0:ℂ)).infinite_compl
    intro t ht
    change g.eval t = 0
    rw [he]
    exact mem_tanAt.mp (h t ht) f hf
  rw [← he,hg,Polynomial.eval_zero]

/-- The exponent of each chart coordinate for abscissa scaling. -/
def expX (T : Triple) (i : TVar T.μ T.ν T.lam) : ℤ := wT T.μ T.ν T.lam i .e1

/-- Keep the entries in abscissa weight k. -/
def leading (T : Triple) (k : ℤ) (v : Vectors T) : Vectors T :=
  fun i => if expX T i = k then v i else 0

/-- At a point supported in strictly positive abscissa weights, every
tangent with first weights at least k specializes to its weight k part
at the origin. We scale the velocities by the inverse kth power. -/
theorem leading_tangent {p v : Vectors T} {k : ℤ}
    (hp : ∀ i, expX T i ≤ 0 → p i = 0)
    (hv : v ∈ tanAt (unionIdeal T.μ T.ν T.lam) p)
    (hk : ∀ i, expX T i < k → v i = 0) :
    leading T k v ∈ tangent T := by
  let curve (m : ℤ) (x : Vectors T) (i : TVar T.μ T.ν T.lam) :=
    Polynomial.X ^ (expX T i - m).toNat * Polynomial.C (x i)
  have he (m : ℤ) (x : Vectors T) (hx : ∀ i, expX T i < m → x i = 0) (t : ℂˣ) :
      (fun i => (curve m x i).eval (t:ℂ)) =
        ((↑(t ^ (-m)) : ℂ) • scale (xScale T.μ T.ν T.lam t) x) := by
    funext i
    simp only [curve, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Pi.smul_apply, smul_eq_mul, scale, xScale]
    by_cases hi : expX T i < m
    · simp [hx i hi]
    · have hz : t ^ (expX T i - m).toNat = t ^ (-m) * t ^ expX T i := by
        rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),← zpow_add]
        congr 1
        omega
      rw [← mul_assoc, ← Units.val_mul, ← Units.val_pow_eq_pow_val, hz]
      rfl
  have he0 (m : ℤ) (x : Vectors T) (hx : ∀ i, expX T i < m → x i = 0) :
      (fun i => (curve m x i).eval 0) = leading T m x := by
    funext i
    by_cases hi : expX T i = m
    · simp [curve, leading, hi]
    · by_cases hl : expX T i < m
      · simp [curve,leading,hx i hl]
      · simp [curve,leading,hi,zero_pow (show (expX T i-m).toNat ≠ 0 by omega)]
  have hp' : ∀ i, expX T i < 0 → p i = 0 := fun i h => hp i h.le
  have h0 : leading T 0 p = 0 := by
    funext i
    unfold leading
    split
    · rename_i hi; exact hp i hi.le
    · rfl
  have h := tan_specialize (J := unionIdeal T.μ T.ν T.lam) (curve 0 p) (curve k v) (by
    intro t ht
    let u := Units.mk0 t ht
    change (fun i => (curve k v i).eval (u:ℂ)) ∈
      tanAt _ (fun i => (curve 0 p i).eval (u:ℂ))
    rw [he 0 p hp' u, he k v hk u]
    simp only [neg_zero, zpow_zero, Units.val_one, one_smul]
    exact Submodule.smul_mem _ _ (tan_scale hv u))
  rw [he0 _ _ hp', h0, he0 _ _ hk] at h
  exact h

/-- Projection to a lower weight does not change the observations
at that exact arm and leg. -/
theorem readRows_proj (T : Triple) (n a l : ℕ) (v : Vectors T) :
    readRows T n a l (wtProj (wT T.μ T.ν T.lam) (lowerWt a l) v) =
      readRows T n a l v := by
  funext ⟨s,i⟩
  fin_cases s
  · exact xRow_wtProj T.μ a l i (comp1 v)
  · exact xRow_wtProj T.ν a l i (comp2 v)
  · exact xRow_wtProj T.lam a l i (comp3 v)

/-- If the vector has no components below first weight a+1, the
projection to (a+1,−l) is tangent at zero. -/
theorem projected_tangent (hc : T.One) {p v : Vectors T}
    (hp : ∀ i, expX T i ≤ 0 → p i = 0)
    (hv : v ∈ tanAt (unionIdeal T.μ T.ν T.lam) p)
    (a l : ℕ) (hk : ∀ i, expX T i < (a:ℤ)+1 → v i = 0) :
    wtProj (wT T.μ T.ν T.lam) (lowerWt a l) v ∈ Piece T a l := by
  refine ⟨?_,wtProj_mem _ _ _⟩
  rw [span_tc_eq_tan hc]
  have he : wtProj (wT T.μ T.ν T.lam) (lowerWt a l) v =
      wtProj (wT T.μ T.ν T.lam) (lowerWt a l) (leading T ((a:ℤ)+1) v) := by
    funext i
    by_cases h : wT T.μ T.ν T.lam i = lowerWt a l
    · have he : expX T i = (a:ℤ)+1 := by rw [expX,h,lowerWt,wt2_e1]
      simp [wtProj,h,leading,he]
    · simp [wtProj,h]
  rw [he]
  exact (tangent_facts hc).2.1 _ _ (leading_tangent hp hv hk)

/-- A nonzero tangent at the monomial point with nonpositive second
weight has positive first weight. This follows from the ambient hooks. -/
theorem positive_first (hc : T.One) {v : Vectors T} (hv : v ∈ tangent T)
    {i : TVar T.μ T.ν T.lam} (hi : v i ≠ 0) (hy : wT T.μ T.ν T.lam i .e2 ≤ 0) :
    0 < expX T i := by
  let γ := wT T.μ T.ν T.lam i
  let z := wtProj (wT T.μ T.ν T.lam) γ v
  have hz : z ∈ vT T.μ T.ν T.lam ⊓ wtPiece (wT T.μ T.ν T.lam) γ :=
    ⟨tanAt_union_le_vT _ _ _ ((tangent_facts hc).2.1 γ v hv),wtProj_mem _ _ _⟩
  have hn : z ≠ 0 := fun he => hi (by simpa [z,wtProj,γ] using congrFun he i)
  have hm : γ ∈ vtWts T.μ T.ν T.lam := by
    by_contra h
    have hh := Multiset.count_eq_zero_of_notMem h
    rw [count_vtWts, Submodule.finrank_eq_zero] at hh
    rw [hh] at hz
    exact hn hz
  change γ .e2 ≤ 0 at hy
  change 0 < γ .e1
  rw [vtWts_eq_boxes,Multiset.mem_add] at hm
  rcases hm with hm | hm
  · obtain ⟨b,_,he⟩ := Multiset.mem_map.mp hm
    rw [← he,boxU,wt2_e1]
    omega
  · obtain ⟨b,_,he⟩ := Multiset.mem_map.mp hm
    rw [← he] at hy
    simp only [boxL,wt2_neg,wt2_e2] at hy
    omega

/-- At a fixed second weight, a bound on the degrees of the x border
entries implies the same bound on *all* first weights. A lowest nonzero
component would otherwise give a tangent at zero invisible on kept rows. -/
theorem bound_of_rows (hc : T.One) (fit : T.Fits n) {p v : Vectors T}
    (hp : ∀ i, expX T i ≤ 0 → p i = 0)
    (hv : v ∈ tanAt (unionIdeal T.μ T.ν T.lam) p)
    {a l : ℕ} (hy : ∀ i, v i ≠ 0 → wT T.μ T.ν T.lam i .e2 = -(l:ℤ))
    (hz : ∀ b < a, ∀ r, Kept T b l r → readRows T n b l v r = 0) :
    ∀ i, expX T i < (a:ℤ)+1 → v i = 0 := by
  classical
  intro i hi
  by_contra hn
  let S := Finset.univ.filter fun j => v j ≠ 0
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image (expX T)
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
  have hj' := (Finset.mem_filter.mp hj).2
  have hjl := hy j hj'
  have hl (r) (hr : expX T r < expX T j) : v r = 0 := by
    by_contra h
    exact hr.not_ge (hmin r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have hpos : 0 < expX T j := positive_first hc (leading_tangent hp hv hl)
    (i := j) (by simp [leading,hj']) (by omega)
  have hm := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  let b := (expX T j - 1).toNat
  have hb : expX T j = (b:ℤ)+1 := by unfold b; omega
  have hb' : b < a := by omega
  have he : wT T.μ T.ν T.lam j = lowerWt b l := by
    unfold expX at hb
    ext d
    cases d
    · exact hb.trans (wt2_e1 _ _).symm
    · exact hjl.trans (wt2_e2 _ _).symm
    · rcases j with j | j | j <;> simp [wT, chartWt, dirWt, cellWt, lowerWt, wt2] <;>
        split <;> simp
  let z : Piece T b l := ⟨_,projected_tangent hc hp hv b l (by rw [← hb]; exact hl)⟩
  have heq : rowDual T n b l z = 0 := by
    ext u
    change (∑ r, u.val r * readRows T n b l
      (wtProj (wT T.μ T.ν T.lam) (lowerWt b l) v) r) = 0
    rw [readRows_proj]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : Kept T b l r
    · rw [hz _ hb' r hr,mul_zero]
    · rw [u.property r hr,zero_mul]
  have h0 := (injective_iff_map_eq_zero _).mp (rowDual_injective fit b l) z heq
  have h' := congrFun (congrArg Subtype.val h0) j
  exact hj' (by simpa [z,wtProj,he] using h')

/-- At one separated point it suffices to realize the proposed
coefficients while killing the rows with smaller arms. This statement
has no limiting hypothesis and imposes no degree bound on the y matrix. -/
def FilteredRows (T : Triple) (a l : ℕ) (u : Rows ℂ n) : Prop :=
  ∃ p ∈ zeroLocus ℂ (unionIdeal T.μ T.ν T.lam),
    (∀ r, expX T r ≤ 0 → p r = 0) ∧
    ∃ v ∈ tanAt (unionIdeal T.μ T.ν T.lam) p,
      (∀ r, v r ≠ 0 → wT T.μ T.ν T.lam r .e2 = -(l:ℤ)) ∧
      (∀ b < a, ∀ r, Kept T b l r → readRows T n b l v r = 0) ∧
      (∀ r, Kept T a l r → readRows T n a l v r = u r)

/-- **Specialization at a collision.** A filtered vector at a single
point of the attracting locus gives a row vector of the indicated
weight on the monomial tangent. -/
theorem realized_of_filtered (hc : T.One) (fit : T.Fits n) {a l : ℕ} {u : Rows ℂ n}
    (h : FilteredRows T a l u) : Realized T l u (a+1) := by
  obtain ⟨p,-,hp,v,hv,hy,hb,hu⟩ := h
  have hk := bound_of_rows hc fit hp hv hy hb
  refine ⟨⟨_,projected_tangent hc hp hv a l hk⟩,?_⟩
  intro r hr
  change readRows T n a l (wtProj (wT T.μ T.ν T.lam) (lowerWt a l) v) r = u r
  rw [readRows_proj]
  exact hu r hr

end UnionCorr.StanleySmooth.Honeycomb
end
