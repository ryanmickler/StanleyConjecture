import StanleyConj.JackOrbitNormalization
import StanleyConj.MWPairFormProof

/-!
# The symmetric Jack tableau sum for a composition diagram

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), Theorems 4.10 and 5.1, pp. 11
and 13. We apply the orbit-space argument of Theorem 4.10 directly to the ordinary tableau
sum. Restricting `nonsymF` puts the sum in the correct space, and the squarefree coefficient
fixes its normalization. Stability then extends the identity to any finite alphabet.
`JackTailSpecialization` uses this result to deduce the full coefficient specialization.
-/

noncomputable section
open scoped Classical
open KnopInterp JackLimit MvPolynomial Finset
namespace SymFun.KnopSahi
variable {n m l d : ℕ} {a : Fin n → ℕ} {b : Fin m → ℕ}

/-- The weight without the basement is zero if two attacking cells have the same label.
Otherwise it is the product of twisted hooks over cells whose left neighbor has the same
label. -/
def ordinaryWeight (T : Box a → Fin m) : K :=
  if ∀ s t, Attacks s t → T s ≠ T t then
    ∏ s, if h : s.2.val = 0 then 1 else
      if T s = T ⟨s.1, ⟨s.2.val-1,by omega⟩⟩ then hook a s.1 s.2.val else 1
  else 0

/-- The sum of the content monomials of fillings of `a` by `m` labels, weighted by
`ordinaryWeight`. This is the ordinary tableau sum in Knop–Sahi Theorem 5.1, p. 13. -/
def ordinarySum (a : Fin n → ℕ) (m : ℕ) : MvPolynomial (Fin m) K :=
  ∑ T : Box a → Fin m, C (ordinaryWeight T) * ∏ s, X (T s)

/-- The content of a labeling of a finite set of cells. -/
private def profile {A : Type} [Fintype A] (T : A → Fin m) : Fin m →₀ ℕ :=
  ∑ s, Finsupp.single (T s) 1

/-- Reading a profile at i counts the cells labeled i. -/
private theorem profile_apply {A : Type} [Fintype A] (T : A → Fin m) (i : Fin m) :
    profile T i = #(univ.filter fun s => T s = i) := by
  simp [profile, Finsupp.finsetSum_apply, Finsupp.single_apply, eq_comm]

/-- The coefficient at b selects exactly the fillings of that content. -/
private theorem ordinary_coeff (a : Fin n → ℕ) (b : Fin m → ℕ) :
    coeff (mono b) (ordinarySum a m) =
      ∑ T : Box a → Fin m, if profile T = mono b then ordinaryWeight T else 0 := by
  rw [ordinarySum,coeff_sum]
  refine sum_congr rfl fun T _ => ?_
  have h : C (ordinaryWeight T) * ∏ s, X (T s) = monomial (profile T) (ordinaryWeight T) := by
    rw [profile,monomial_sum_index]; rfl
  rw [h, coeff_monomial]

/-- A cell bijection and a label injection identify the two content sums
when weights agree and the new labels have zero multiplicity. -/
private theorem sum_profile_eq_of_embedding {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (u : A ≃ B)
    (e : Fin m ↪ Fin l) {c : Fin l → ℕ} (he : ∀ i, c (e i) = b i)
    (hz : ∀ i, i ∉ Set.range e → c i = 0)
    (w : (A → Fin m) → K) (v : (B → Fin l) → K)
    (hw : ∀ T, v (e ∘ T ∘ u.symm) = w T) :
    (∑ T : A → Fin m, if profile T = mono b then w T else 0) =
      ∑ T : B → Fin l, if profile T = mono c then v T else 0 := by
  let f := fun T : A → Fin m => e ∘ T ∘ u.symm
  have hi : Function.Injective f := by
    intro T U h
    funext s
    simpa [f,e.injective.eq_iff] using congrFun h (u s)
  apply Fintype.sum_of_injective f hi
  · intro T ht
    split_ifs with h
    · exfalso
      have hs (s : B) : ∃ i, e i = T s := by
        by_contra hn
        have hz' := hz (T s) hn
        rw [← mono_apply c,← h,profile_apply] at hz'
        exact (notMem_empty s) ((card_eq_zero.mp hz') ▸ mem_filter.mpr ⟨mem_univ _,rfl⟩)
      choose U hU using hs
      exact ht ⟨U ∘ u,funext fun s => by simp [f,hU]⟩
    · rfl
  · intro T
    have hj (i : Fin m) : profile (f T) (e i) = profile T i := by
      rw [profile_apply, profile_apply]
      symm
      apply card_bij (fun s _ => u s)
      · intro s hs
        simpa [f,e.injective.eq_iff] using (mem_filter.mp hs).2
      · exact fun _ _ _ _ h => u.injective h
      · intro s hs
        exact ⟨_,mem_filter.mpr ⟨mem_univ _,e.injective (mem_filter.mp hs).2⟩,u.apply_symm_apply s⟩
    have hh : profile (f T) = mono c ↔ profile T = mono b := by
      constructor
      · intro h
        ext i
        rw [← hj,h,mono_apply,mono_apply,he]
      · intro h
        ext i
        by_cases hi : i ∈ Set.range e
        · obtain ⟨j,rfl⟩ := hi
          rw [hj,h,mono_apply,mono_apply,he]
        · rw [mono_apply,hz _ hi,profile_apply,card_eq_zero]
          exact eq_empty_iff_forall_notMem.mpr fun s hs => hi ⟨_,(mem_filter.mp hs).2⟩
    have hv : v (f T) = w T := hw T
    simp only [hh,hv]

/-- Label injections preserve attacks and critical cells. -/
private theorem ordinary_relabel (e : Fin m ↪ Fin l) (T : Box a → Fin m) :
    ordinaryWeight (e ∘ T) = ordinaryWeight T := by
  simp only [ordinaryWeight,Function.comp_apply,ne_eq,e.injective.eq_iff]

/-- Embedding the labels in a larger alphabet preserves a coefficient when the exponents on
the image are unchanged and every exponent outside the image is zero. -/
private theorem ordinary_embed (a : Fin n → ℕ) (e : Fin m ↪ Fin l) {c : Fin l → ℕ}
    (he : ∀ i, c (e i) = b i) (hz : ∀ i, i ∉ Set.range e → c i = 0) :
    coeff (mono b) (ordinarySum a m) = coeff (mono c) (ordinarySum a l) := by
  rw [ordinary_coeff,ordinary_coeff]
  refine sum_profile_eq_of_embedding (Equiv.refl (Box a)) e he hz (ordinaryWeight (a := a))
    (ordinaryWeight (a := a)) ?_
  intro T
  exact ordinary_relabel e T

/-- Permuting the entries of the exponent vector preserves its coefficient. -/
theorem ordinary_orbit (a : Fin n → ℕ) {b c : Fin m → ℕ} (h : InOrbit b c) :
    coeff (mono c) (ordinarySum a m) = coeff (mono b) (ordinarySum a m) := by
  obtain ⟨p,rfl⟩ := h
  exact ordinary_embed a p.toEmbedding (fun _ => rfl) fun i hi => (hi (p.surjective i)).elim

/-- For partition content `μ`, the corresponding coefficient agrees in any two alphabets of
size at least `ℓ(μ)`. Each exponent vector is padded with zeros. -/
private theorem ordinary_stable (a : Fin n → ℕ) (μ : YoungDiagram) (hm : μ.length ≤ m)
    (hl : μ.length ≤ l) :
    coeff (mono (ydFun m μ)) (ordinarySum a m) = coeff (mono (ydFun l μ)) (ordinarySum a l) := by
  have h (k : ℕ) (hk : μ.length ≤ k) :
      coeff (mono (ydFun μ.length μ)) (ordinarySum a μ.length) =
        coeff (mono (ydFun k μ)) (ordinarySum a k) := by
    refine ordinary_embed a (Fin.castLEEmb hk) (fun _ => rfl) fun i hi =>
      YoungDiagram.rowLen_eq_zero_of_length_le (le_of_not_gt fun h => hi ⟨⟨i.val,h⟩,rfl⟩)
  exact (h _ hm).symm.trans (h _ hl)

/-- At squarefree content the contributing labelings are all bijections and
each has weight one, independently of the order of the rows. -/
theorem ordinary_squarefree (ha : size a = d) :
    coeff (mono 1) (ordinarySum a d) = d.factorial := by
  have hc : Fintype.card (Box a) = d := by simpa [Box,Fintype.card_sigma,size] using ha
  have he : Fintype.card (Box a ≃ Fin d) = d.factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (hc.trans (Fintype.card_fin d).symm)),hc]
  rw [ordinary_coeff,← he, ← mul_one ((Fintype.card _ : ℕ) : K),← nsmul_eq_mul,← card_univ,← sum_const]
  symm
  apply Fintype.sum_of_injective (fun e : Box a ≃ Fin d => (e : Box a → Fin d))
    (fun _ _ h => Equiv.ext fun i => congrFun h i)
  · intro T ht
    split_ifs with h
    · exfalso
      have hi : Function.Injective T := by
        intro s t hst
        obtain ⟨u,hu⟩ := card_eq_one.mp (show #(univ.filter fun v => T v = T t) = 1 by
          rw [← profile_apply,h,mono_apply]; rfl)
        have h' (v : Box a) (hv : T v = T t) : v = u :=
          mem_singleton.mp (hu ▸ mem_filter.mpr ⟨mem_univ v,hv⟩)
        exact (h' s hst).trans (h' t rfl).symm
      exact ht ⟨Equiv.ofBijective T ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨hi,hc.trans (Fintype.card_fin d).symm⟩),rfl⟩
    · rfl
  · intro e
    have h : profile e = mono 1 := by
      ext i
      rw [profile_apply,mono_apply,Pi.one_apply,card_eq_one]
      exact ⟨e.symm i,by ext t; simp [Equiv.eq_symm_apply]⟩
    have hp : ∀ s t, Attacks s t → e s ≠ e t := by
      intro s t hatt he
      obtain rfl := e.injective he
      simp [Attacks] at hatt
    rw [if_pos h,ordinaryWeight,if_pos hp]
    symm
    refine prod_eq_one fun s _ => ?_
    split_ifs with h0 he
    · rfl
    · have h' := congrArg (fun v : Box a => v.2.val) (e.injective he)
      dsimp at h'
      omega
    · rfl

/-- The padded row at an original index retains its length. -/
private theorem pad_cast (h : n ≤ l) (a : Fin n → ℕ) (i : Fin n) :
    padTo l a (Fin.castLE h i) = a i := by simp [padTo]

/-- Appending empty rows respects the orbit of a partition. -/
private theorem orbit_pad {lam : YoungDiagram} (h : n ≤ l) (hlen : lam.length ≤ n)
    (ho : InOrbit (ydFun n lam) a) : InOrbit (ydFun l lam) (padTo l a) := by
  induction h with
  | refl =>
    simpa [show padTo n a = a from funext fun i => by simp [padTo]]
  | @step k hk ih =>
    have he : padTo (k+1) a = Fin.snoc (padTo k a) 0 := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [padTo,Nat.not_lt.mpr hk]
      · rw [Fin.snoc_castSucc]; rfl
    have he' : ydFun (k+1) lam = Fin.snoc (ydFun k lam) 0 := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        exact YoungDiagram.rowLen_eq_zero_of_length_le (hlen.trans hk)
      · rw [Fin.snoc_castSucc]; rfl
    rw [he,he']
    exact orbit_snoc ih

/-- Appending empty rows does not add cells. -/
private def padBoxes (a : Fin n → ℕ) (h : n ≤ l) : Box a ≃ Box (padTo l a) := by
  let f : Box a → Box (padTo l a) := fun s =>
    ⟨Fin.castLE h s.1,⟨s.2.val, by rw [pad_cast]; exact s.2.isLt⟩⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨i,j⟩ ⟨k,t⟩ he
    have hik : i = k := Fin.ext (congrArg (fun s => s.1.val) he)
    subst k
    exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun s => s.2.val) he))
  · rintro ⟨i,j⟩
    have hj := j.isLt
    simp only [padTo] at hj
    split_ifs at hj with hi
    · exact ⟨⟨⟨i.val,hi⟩,⟨j.val,hj⟩⟩,rfl⟩
    · omega

/-- Later empty rows never contribute to the twisted leg. -/
private theorem hook_pad (h : n ≤ l) (a : Fin n → ℕ) (i : Fin n) (j : ℕ) :
    hook (padTo l a) (Fin.castLE h i) j = hook a i j := by
  rw [hook,hook,pad_cast]
  congr 3
  symm
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro k hk
    have hn : ¬ k.val < n := fun h' => hk ⟨⟨k.val,h'⟩,rfl⟩
    have he : ¬ k < Fin.castLE h i := by rw [Fin.lt_def]; dsimp; omega
    simp [legTerm,he,padTo,hn]
  · intro k
    simp only [legTerm,pad_cast,Fin.lt_def,Fin.val_castLE]

/-- When labels lie beyond all the original rows, the basement conditions
are automatic. The remaining factors are precisely the ordinary weights. -/
private theorem weight_pad (h : n ≤ l) (e : Fin m ↪ Fin l) (he : ∀ i, n ≤ (e i).val)
    (T : Box a → Fin m) :
    coeff0 (e ∘ T ∘ (padBoxes a h).symm) = ordinaryWeight T := by
  let u := padBoxes a h
  let U := e ∘ T ∘ u.symm
  have ht (s : Box a) : U (u s) = e (T s) := by simp [U]
  have hr (s : Box a) : (u s).1 = Fin.castLE h s.1 := rfl
  have hj (s : Box a) : (u s).2.val = s.2.val := rfl
  have ha (s t : Box a) : Attacks (u s) (u t) ↔ Attacks s t := by
    simp only [Attacks,hr,hj,Fin.lt_def,Fin.val_castLE]
  have hp : Proper U ↔ ∀ s t, Attacks s t → T s ≠ T t := by
    simp only [Proper,← u.forall_congr_right,ha,ht,ne_eq,e.injective.eq_iff]
  change coeff0 U = _
  simp only [coeff0,hp,ordinaryWeight]
  congr 1
  rw [← Equiv.prod_comp u]
  refine prod_congr rfl fun s _ => ?_
  have hlt : (u s).1 < U (u s) := by
    rw [hr,ht]
    exact s.1.isLt.trans_le (he _)
  rw [factor,if_neg (fun h => hlt.not_ge h.2.le),leftLabel]
  by_cases hz : s.2.val = 0
  · rw [if_pos ((hj s).trans hz),if_neg hlt.ne',dif_pos hz]
  · rw [if_neg (show (u s).2.val ≠ 0 from hz),dif_neg hz]
    let t : Box a := ⟨s.1,⟨s.2.val-1,by omega⟩⟩
    change (if U (u s) = U (u t) then hook (padTo l a) (Fin.castLE h s.1) s.2.val else 1) = _
    simp only [ht,e.injective.eq_iff,hook_pad]
    rfl

/-- Pad `a` from `n` to `N + 1` rows and embed the labels among indices `≥ n`. Transport the
exponent vector along this embedding and set its other entries to zero. The ordinary
coefficient then equals the coefficient of `nonsymF` on the padded shape because the
first-column comparisons are automatic. -/
theorem coeff_ordinarySum_eq_coeff_nonsymF {N : ℕ} (h : n ≤ N+1) (a : Fin n → ℕ)
    {b : Fin d → ℕ} {c : Fin (N+1) → ℕ} (e : Fin d ↪ Fin (N+1))
    (hi : ∀ i, n ≤ (e i).val) (he : ∀ i, c (e i) = b i)
    (hz : ∀ i, i ∉ Set.range e → c i = 0) :
    coeff (mono b) (ordinarySum a d) = coeff (mono c) (nonsymF (padTo (N+1) a)) := by
  rw [ordinary_coeff,knop_sahi1996_thm_5_1_nonsymmetric,coeff_tableauF]
  exact sum_profile_eq_of_embedding (padBoxes a h) e he hz (ordinaryWeight (a := a)) coeff0
    (weight_pad h e hi)

/-- The ordinary sum on d labels is the specialization of the nonsymmetric
sum to the final d variables in reverse order. This implements the first
paragraph of Knop–Sahi's proof of Theorem 5.1 for arbitrary compositions. -/
theorem ordinary_as_tail {N : ℕ} (h : n+d ≤ N+1) (a : Fin n → ℕ) (b : Fin d → ℕ) :
    coeff (mono b) (ordinarySum a d) =
      coeff (mono (padTo (N+1) b ∘ Fin.revPerm)) (nonsymF (padTo (N+1) a)) := by
  let e := (Fin.castLEEmb (show d ≤ N+1 by omega)).trans Fin.revPerm.toEmbedding
  have he (i : Fin d) : (padTo (N+1) b ∘ Fin.revPerm) (e i) = b i := by
    simp [e,padTo]
  have hz (i : Fin (N+1)) (hi : i ∉ Set.range e) :
      (padTo (N+1) b ∘ Fin.revPerm) i = 0 := by
    unfold Function.comp padTo
    split_ifs with h0
    · exact (hi ⟨⟨i.rev.val,h0⟩,Fin.rev_rev i⟩).elim
    · rfl
  have hi (i : Fin d) : n ≤ (e i).val := by
    simp [e,Fin.val_rev]
    omega
  exact coeff_ordinarySum_eq_coeff_nonsymF (by omega) a e hi he hz

/-- If `a` rearranges the padded rows of a partition `λ` of size `d`, the ordinary tableau sum
in `d` variables belongs to the limiting orbit space of `λ`. This follows by restricting a
permutation of `nonsymF` on the padded shape. -/
theorem orbital_ordinary {lam : YoungDiagram} (hl : lam.size = d)
    (hlen : lam.length ≤ n) (ho : InOrbit (ydFun n lam) a) :
    Orbital (ydFun d lam) (fun b => coeff (mono b) (ordinarySum a d)) := by
  -- Reverse the variables so that restriction to the first d retains the final d labels.
  have hp := orbital_nonsymF (orbit_pad (show n ≤ n+d+1 by omega) hlen ho) Fin.revPerm
  have hr := hp.restrict (lam.length_le_size.trans hl.le) (by omega)
  simp_rw [ordinary_as_tail (show n+d ≤ n+d+1 by omega) a]
  exact hr

variable {P : YoungDiagram → SymFun K} {lam : YoungDiagram}

/-- Suppose `a` rearranges the padded rows of `λ` and `|λ| = d`. For a Jack family, every
degree-`d` coefficient of the ordinary sum in `d` variables agrees with that of `J_λ`. As in
the proof of Knop–Sahi Theorem 4.10, p. 11, symmetry makes the sum a multiple of `P_λ` and the
squarefree coefficient fixes that multiple. -/
theorem ordinary_degree_coeff (hP : IsJackP jackAlpha P) (hl : lam.size = d)
    (hlen : lam.length ≤ n) (ho : InOrbit (ydFun n lam) a)
    (b : Fin d → ℕ) (hb : size b = d) :
    coeff (mono b) (ordinarySum a d) = coeff (mono b) (toPoly d (jackJ jackAlpha P lam)) := by
  have ha := (size_eq_of_inOrbit ho).trans ((size_ydFun hlen).trans hl)
  cases d with
  | zero =>
    rw [show b = 1 from Subsingleton.elim _ _,ordinary_squarefree ha]
    have h := knop_sahi1996_cor_4_9_squarefree hP lam
    rw [hl,monCoeff,show expVec (YoungDiagram.rect 1 0) 0 = mono 1 by ext i; exact i.elim0] at h
    exact h.symm
  | succ d =>
    let f := fun c : Fin (d+1) → ℕ => coeff (mono c) (ordinarySum a (d+1))
    let c := f (ydFun (d+1) lam)
    have hc (i : ↥(orbitFin (ydFun (d+1) lam))) : f i.val = c :=
      ordinary_orbit a (mem_orbitFin.mp i.prop)
    have he := @orbital_symmetric d P lam hP hl f (orbital_ordinary hl hlen ho) c hc
    -- The squarefree exponent is fixed by all permutations and determines the scalar c.
    have hs := he (b := 1) (by simp [size])
    have hJ := squarefree_jackJ_of_pos hP hl
    have hF : f 1 = (d+1).factorial := ordinary_squarefree ha
    have hn : coeff (mono 1) (toPoly (d+1) (P lam)) ≠ 0 := fun h => by
      rw [h,mul_zero] at hJ
      exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d+1))) hJ.symm
    have hnorm : c = jackC jackAlpha lam := by
      apply mul_left_cancel₀ hn
      rw [← hs,hF,mul_comm,hJ]
    change f b = _
    rw [he hb,hnorm,jackJ,map_smul,coeff_smul,smul_eq_mul,mul_comm]

/-- Let `P` be a Jack family and let `a` permute the rows of `λ` padded to `n` parts. In every
alphabet of `m` variables, `J_λ` is the ordinary admissible tableau sum with the twisted hooks
of `a`.

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), Theorem 5.1, second identity,
p. 13, uses `m = n`. We prove the coefficient identity in `|λ|` variables and use stability to
allow arbitrary `m`. -/
theorem knop_sahi1996_thm_5_1_symmetric (hP : IsJackP jackAlpha P)
    (hlen : lam.length ≤ n) (ho : InOrbit (ydFun n lam) a) (m : ℕ) :
    toPoly m (jackJ jackAlpha P lam) = ordinarySum a m := by
  ext s
  let b := fun i => s i
  rw [show s = mono b from Finsupp.ext fun _ => rfl]
  by_cases h : size b = lam.size
  · let μ := ydOfFun (sortC b) (antitone_sortC b)
    have hm : μ.length ≤ m := length_ydOfFun_le (antitone_sortC b)
    have he : ydFun m μ = sortC b := ydFun_ydOfFun (antitone_sortC b)
    have hs : μ.size = lam.size := by rw [← size_ydFun hm,he,size_sortC,h]
    have hd := μ.length_le_size.trans hs.le
    have hu : InOrbit (ydFun m μ) b := he.symm ▸ inOrbit_sortC b
    rw [coeff_orbit _ hu, ordinary_orbit a hu, ordinary_stable a μ hm hd,
      ordinary_degree_coeff hP rfl hlen ho _ ((size_ydFun hd).trans hs)]
    exact coeff_toPoly_expVec_eq hm hd _
  · have hh := isHomogeneous_toPoly m (isHomogeneous_smul (hP.homogeneous lam) (jackC jackAlpha lam))
    rw [jackJ,hh.coeff_eq_zero (by rw [Finsupp.degree_eq_sum]; exact h),ordinary_coeff]
    symm
    refine sum_eq_zero fun T _ => if_neg fun he => h ?_
    have hd : Finsupp.degree (profile T) = size a := by
      simp [profile,map_sum,Finsupp.degree_single,Box,Fintype.card_sigma,size]
    rw [he,Finsupp.degree_eq_sum] at hd
    exact hd.trans ((size_eq_of_inOrbit ho).trans (size_ydFun hlen))

/-- For any composition `a` and any alphabet size `m`, the ordinary tableau sum for `a` equals
`J_{a⁺}` in `m` variables, where `a⁺` is obtained by sorting `a` in decreasing order. This
specializes the preceding result to the indexing convention of Knop–Sahi Theorem 5.1, p. 13.
-/
theorem knop_sahi1996_thm_5_1_sorted_shape (hP : IsJackP jackAlpha P) (a : Fin n → ℕ) (m : ℕ) :
    toPoly m (jackJ jackAlpha P (ydOfFun (sortC a) (antitone_sortC a))) = ordinarySum a m :=
  knop_sahi1996_thm_5_1_symmetric hP (length_ydOfFun_le _)
    (by rw [ydFun_ydOfFun]; exact inOrbit_sortC a) m

end SymFun.KnopSahi
