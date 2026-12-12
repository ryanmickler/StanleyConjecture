import StanleyConj.JackOrbitBasis

/-!
# The weakly increasing rearrangement and its orbit coefficients

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), Theorem 4.8, pp. 9–10, uses
the minimal rearrangement of the shape. We prove directly from the nonsymmetric formula of
Theorem 5.1 that only the row labeling contributes a monomial in its orbit. The diagonal
coefficient also determines the normalization of the interpolation limit for every
composition.
-/

noncomputable section
open scoped Classical
open KnopInterp JackLimit MvPolynomial Finset
namespace SymFun.KnopSahi
variable {n : ℕ} {a b : Fin n → ℕ}

/-- A column contains no repeated label in a proper filling. -/
theorem Proper.same_col {T : Box a → Fin n} (hp : Proper T) {s t : Box a}
    (he : T s = T t) (hc : s.2.val = t.2.val) : s = t := by
  rcases lt_trichotomy s.1 t.1 with h|h|h
  · exact (hp s t (.inl ⟨h,.inl hc⟩) he).elim
  · rcases s with ⟨i,j⟩
    rcases t with ⟨k,l⟩
    change i = k at h
    subst k
    exact congrArg (Sigma.mk i) (Fin.ext hc)
  · exact (hp t s (.inl ⟨h,.inl hc.symm⟩) he.symm).elim

/-- In the first k columns a label of multiplicity r occurs at most min(k,r)
times. When the content permutes the shape, equality holds for every label
because the sum of these bounds is the number of boxes in those columns. -/
private theorem full_columns {T : Box a → Fin n} (hp : Proper T) (ho : InOrbit a b)
    (he : content T = mono b) (k : ℕ) (i : Fin n) :
    #((univ.filter fun s : Box a => s.2.val < k).filter fun s => T s = i) = min k (b i) := by
  let S := univ.filter fun s : Box a => s.2.val < k
  have hle (j : Fin n) (_ : j ∈ univ) : #(S.filter fun s => T s = j) ≤ min k (b j) := by
    apply le_min
    · rw [← card_range k]
      exact card_le_card_of_injOn (fun s => s.2.val)
        (fun s hs => mem_range.mpr (mem_filter.mp (mem_filter.mp hs).1).2)
        (fun s hs t ht => hp.same_col ((mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm))
    · rw [← mono_apply b j, ← he, content_apply]
      exact card_le_card (filter_subset_filter _ (subset_univ _))
  refine (sum_eq_sum_iff_of_le hle).mp ?_ i (mem_univ i)
  rw [← card_eq_sum_card_fiberwise (s := S) (f := T) (t := univ) (fun _ _ => mem_univ _)]
  obtain ⟨p,rfl⟩ := ho
  rw [show (∑ j, min k ((a ∘ p) j)) = ∑ j, min k (a j) from Equiv.sum_comp p (fun j => min k (a j))]
  rw [card_eq_sum_card_fiberwise (s := S) (f := Sigma.fst) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun j _ => ?_
  rw [← card_range (min k (a j))]
  apply card_bij (fun s _ => s.2.val)
  · intro s hs
    have hj := (mem_filter.mp hs).2
    exact mem_range.mpr (lt_min (mem_filter.mp (mem_filter.mp hs).1).2 (hj ▸ s.2.isLt))
  · intro s hs t ht hst
    have ht' := (mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm
    rcases s with ⟨u,v⟩
    rcases t with ⟨x,y⟩
    change u = x at ht'
    subst x
    exact congrArg (Sigma.mk u) (Fin.ext hst)
  · intro l hl
    obtain ⟨hl,hj⟩ := lt_min_iff.mp (mem_range.mp hl)
    exact ⟨⟨j,⟨l,hj⟩⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hl⟩,rfl⟩,rfl⟩

/-- In a 0-admissible filling whose content permutes the shape, each label is at least its row
index. Its occurrences fill consecutive columns from the first and can move only upwards, so
the first-column bound persists. -/
private theorem orbit_basement {T : Box a → Fin n} (hp : Proper T) (hz : Basement T)
    (ho : InOrbit a b) (he : content T = mono b) (s : Box a) : s.1 ≤ T s := by
  induction s using WellFounded.induction (measure (fun s : Box a => s.2.val)).wf with
  | h s ih =>
    by_cases hs : s.2.val = 0
    · exact hz s hs
    let k := s.2.val
    let S := (univ.filter fun t : Box a => t.2.val < k).filter fun t => T t = T s
    have hc : S.card = min k (b (T s)) := full_columns hp ho he _ _
    have hlt : S.card < b (T s) := by
      rw [← mono_apply b, ← he, content_apply]
      exact card_lt_card ⟨filter_subset_filter _ (subset_univ _),fun h =>
        (lt_irrefl k) (mem_filter.mp (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ s,rfl⟩))).1).2⟩
    have hj : k-1 ∈ range k := mem_range.mpr (by unfold k; omega)
    obtain ⟨t,ht,htk⟩ := surjOn_of_injOn_of_card_le (s := S) (t := range k)
      (fun t => t.2.val) (fun t ht => mem_range.mpr (mem_filter.mp (mem_filter.mp ht).1).2)
      (fun t ht u hu => hp.same_col ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm))
      (by rw [card_range]; omega) hj
    have hts : T t = T s := (mem_filter.mp ht).2
    have htk' : t.2.val + 1 = s.2.val := by change t.2.val = s.2.val-1 at htk; omega
    have hu : s.1 ≤ t.1 := le_of_not_gt fun h => hp t s (.inl ⟨h,.inr htk'.symm⟩) hts
    rw [← hts]
    exact hu.trans (ih t (show t.2.val < s.2.val by omega))

/-- A nonzero term with content a rearrangement of `a` must label each cell by its row if `a`
is weakly increasing or if the content equals `a` itself. In either case the sum of labels is
at most the sum of row indices, and `orbit_basement` gives the reverse inequality cell by
cell. -/
theorem row_labeling (ha : Monotone a ∨ b = a) {T : Box a → Fin n} (hn : coeff0 T ≠ 0)
    (ho : InOrbit a b) (he : content T = mono b) : T = Sigma.fst := by
  obtain ⟨hp,hz⟩ := (coeff0_ne_iff T).mp hn
  have hl (s : Box a) (_ : s ∈ univ) : s.1.val ≤ (T s).val := orbit_basement hp hz ho he s
  suffices h : ∑ s : Box a, (T s).val ≤ ∑ s : Box a, s.1.val from
    funext fun s => Fin.ext ((sum_eq_sum_iff_of_le hl).mp
      (le_antisymm (sum_le_sum hl) h) s (mem_univ _)).symm
  rw [← sum_fiberwise univ T, Fintype.sum_sigma (fun s : Box a => s.1.val)]
  have hc (j : Fin n) : ∑ s : Box a with T s = j, (T s).val = j.val * b j := by
    rw [sum_congr rfl (g := fun _ => j.val) (fun s hs => congrArg Fin.val (mem_filter.mp hs).2),
      sum_const, ← content_apply, he, mono_apply, smul_eq_mul, mul_comm]
  simp only [hc, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  simp_rw [mul_comm (a _)]
  rcases ha with ha|rfl
  · obtain ⟨p,rfl⟩ := ho
    exact ((show Monotone (Fin.val : Fin n → ℕ) from fun _ _ h => h).monovary ha).sum_mul_comp_perm_le_sum_mul
  · exact le_rfl

/-- The row labeling has the original composition as its content. -/
theorem content_rows (a : Fin n → ℕ) : content (a := a) Sigma.fst = mono a := by
  ext i
  rw [content_apply, mono_apply, ← Fintype.card_fin (a i)]
  symm
  rw [← card_univ]
  apply card_bij (fun j _ => (⟨i,j⟩ : Box a))
  · intro j _
    simp
  · exact fun j _ k _ h => Fin.ext (congrArg (fun s : Box a => s.2.val) h)
  · rintro ⟨k,l⟩ hs
    have he : k = i := (mem_filter.mp hs).2
    subst k
    exact ⟨l,mem_univ _,rfl⟩

/-- The product of all twisted hooks in the composition diagram. -/
def hookProduct (a : Fin n → ℕ) : K := ∏ s : Box a, hook a s.1 s.2.val

/-- Each twisted hook is nonzero, as is their product. -/
theorem hookProduct_ne_zero (a : Fin n → ℕ) : hookProduct a ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => hook_ne_zero _ _ _

/-- Reading the nonsymmetric formula at a fixed content gives a sum over
labelings, with inadmissible terms assigned zero weight. -/
theorem coeff_tableauF (a b : Fin n → ℕ) :
    coeff (mono b) (tableauF a) =
      ∑ T : Box a → Fin n, if content T = mono b then coeff0 T else 0 := by
  rw [tableauF, coeff_sum]
  refine sum_congr rfl fun T _ => ?_
  have h : C (coeff0 T) * ∏ s, X (T s) = monomial (content T) (coeff0 T) := by
    rw [content, monomial_sum_index]; rfl
  rw [h, coeff_monomial]

/-- For any composition the coefficient of its own monomial in `nonsymF` is the twisted hook
product. If the composition is weakly increasing, every other monomial in its orbit has
coefficient zero. -/
private theorem coeff_orbit_row {a b : Fin (n+1) → ℕ} (ha : Monotone a ∨ b = a) (ho : InOrbit a b) :
    coeff (mono b) (nonsymF a) = if b = a then hookProduct a else 0 := by
  rw [knop_sahi1996_thm_5_1_nonsymmetric, coeff_tableauF, sum_eq_single Sigma.fst]
  · have hp : Proper (a := a) Sigma.fst := by
      intro s t h
      rcases h with h | h
      · exact h.1.ne
      · exact h.1.ne'
    simp only [content_rows, mono_injective.eq_iff, eq_comm (a := a), coeff0, if_pos hp]
    congr 1
    apply prod_congr rfl
    intro s _
    simp [factor, leftLabel]
  · intro T _ hT
    split_ifs with h
    · exact by_contra fun hn => hT (row_labeling ha hn ho h)
    · rfl
  · simp

/-- Knop–Sahi, proof of Theorem 4.8. For the minimal (increasing) shape the
coefficient matrix on its own orbit is diagonal with entry the hook product. -/
theorem coeff_minimal {a b : Fin (n+1) → ℕ} (ha : Monotone a) (ho : InOrbit a b) :
    coeff (mono b) (nonsymF a) = if b = a then hookProduct a else 0 :=
  coeff_orbit_row (.inl ha) ho

/-- For every composition, the coefficient of its own monomial in F is the
product of twisted hooks, as in Knop–Sahi §4, p. 8. -/
theorem coeff_nonsymF_self (a : Fin (n+1) → ℕ) :
    coeff (mono a) (nonsymF a) = hookProduct a := by
  simpa using coeff_orbit_row (a := a) (b := a) (.inr rfl) ⟨1,rfl⟩

/-- For every composition `a` in a nonempty alphabet, the degree-`|a|` component of Knop's
monic interpolation polynomial has regular Jack limit `nonsymF a / hookProduct a`.

F. Knop, *Symmetric and Non-Symmetric Quantum Capelli Polynomials*,
[arXiv:q-alg/9603028v1](https://arxiv.org/abs/q-alg/9603028v1), Theorems 2.4(a) and 3.9, pp. 4
and 7, specifies the interpolation polynomial and identifies its top component. Here
`coeff_nonsymF_self` fixes the scalar of the lift and identifies its residue with the
recursively defined family. -/
theorem nonsymF_monic_limit (a : Fin (n+1) → ℕ) :
    Reduces (homogeneousComponent (size a) (E macQ macT a))
      ((hookProduct a)⁻¹ • nonsymF a) := by
  obtain ⟨g,hd,hg,hr⟩ := nonsymF_interpolates a
  let c := eval (bar macQ macT a) g / eval (bar macQ macT a) (E macQ macT a)
  have he : g = c • E macQ macT a := eq_smul_E generic_macQ_macT hd hg
  -- Read the scalar at the monomial of a, where Knop's interpolation polynomial is monic.
  have hc : IsInt (ι c) ∧ res (ι c) = hookProduct a := by
    obtain ⟨p,hp,hp'⟩ := hr
    have hv := congrArg (coeff (mono a)) hp
    rw [coeff_map,coeff_homogeneousComponent,if_pos (by rw [Finsupp.degree_eq_sum]; rfl),he,
      coeff_smul,coeff_E_self generic_macQ_macT,smul_eq_mul,mul_one] at hv
    have hu := congrArg (coeff (mono a)) hp'
    rw [coeff_map,coeff_nonsymF_self] at hu
    rw [← hv]
    exact ⟨isInt_iff_mem.mpr (coeff (mono a) p).prop,hu⟩
  have hcn : c ≠ 0 := fun h =>
    hookProduct_ne_zero a (hc.2.symm.trans (by rw [h,map_zero,isInt_zero_res.2]))
  have hi := hc.1.inv (hc.2.symm ▸ hookProduct_ne_zero a)
  rw [← map_inv₀,hc.2] at hi
  have hu := hr.smul hi
  rw [he,map_smul,inv_smul_smul₀ hcn] at hu
  exact hu

/-- If `a` is weakly increasing in the orbit of `r`, variable permutations of `nonsymF a`
isolate the individual orbit coefficients. Their linear combination with coefficients `f(i)`
recovers `hookProduct a` times any orbital `f` in degree `|r|`. -/
theorem orbit_expansion {a : Fin (n+1) → ℕ} (ha : Monotone a)
    {r : Fin (n+1) → ℕ} (hor : InOrbit r a) :
    ∃ p : ↥(orbitFin r) → Equiv.Perm (Fin (n+1)),
    ∀ f, Orbital r f → ∀ b, size b = size r →
      f b * hookProduct a = ∑ i : ↥(orbitFin r), coeff (mono (b ∘ p i)) (nonsymF a) * f i.val := by
  have hu (i : ↥(orbitFin r)) : InOrbit i.val a := (mem_orbitFin.mp i.prop).symm.trans hor
  choose p hp using hu
  refine ⟨p,fun f hf b hb =>
    orbital_expand_of_diagonal (fun j c => coeff (mono (c ∘ p j)) (nonsymF a))
    (fun j => orbital_nonsymF hor (p j)) (hookProduct_ne_zero a) ?_ hf hb⟩
  intro i j
  have hij : i.val ∘ p j = a ↔ i = j := by
    rw [hp j]
    exact ⟨fun he => Subtype.ext (funext fun k => by
      obtain ⟨l,rfl⟩ := (p j).surjective k
      exact congrFun he l),fun e => by rw [e]⟩
  simp only [coeff_minimal ha ((hor.symm.trans (mem_orbitFin.mp i.prop)).comp_perm (p j)), hij]

end SymFun.KnopSahi
