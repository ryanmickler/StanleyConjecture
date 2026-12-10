import StanleyConj.WGADefs

/-!
# The number of the cells of `B^∂`

`bdCells μ` (`WGADefs.lean`) is the set `B^∂` of the cells `c` of `μ` with `xyc ∉ B_μ`, that is
the cells `(r, c)` of `μ` with `(r + 1, c + 1) ∉ μ`. This file proves `|B^∂| = ℓ + μ_0 - 1` for
`μ ≠ ∅` (`card_bdCells`), with `ℓ = μ.colLen 0` the number of the rows and `μ_0 = μ.rowLen 0` the
number of the columns of `μ`. The statement is elementary and ours, and no source is used.
-/

namespace UnionCorr

namespace WGA

/-- A cell `(r, c)` lies in `B^∂` exactly when `(r, c) ∈ μ` and `(r + 1, c + 1) ∉ μ`. -/
theorem bdCount_mem {μ : YoungDiagram} {a : ℕ × ℕ} :
    a ∈ bdCells μ ↔ a ∈ μ ∧ (a.1 + 1, a.2 + 1) ∉ μ := by
  obtain ⟨r, c⟩ := a
  simp [bdCells, step]

/-- For a cell `(r, c)` of `μ` there is `k ≥ 0` with `(r + k, c + k) ∈ B^∂`. The argument `m`
bounds the number of the steps: `μ_0 ≤ c + m`. -/
theorem bdCount_diag (μ : YoungDiagram) :
    ∀ m r c : ℕ, μ.rowLen 0 ≤ c + m → (r, c) ∈ μ → ∃ k, (r + k, c + k) ∈ bdCells μ
  | 0, r, c, hm, h => by
    have h1 := YoungDiagram.mem_iff_lt_rowLen.mp h
    have h2 := μ.rowLen_anti 0 r (Nat.zero_le r)
    omega
  | m + 1, r, c, hm, h => by
    by_cases h' : (r + 1, c + 1) ∈ μ
    · obtain ⟨k, hk⟩ := bdCount_diag μ m (r + 1) (c + 1) (by omega) h'
      refine ⟨k + 1, ?_⟩
      rw [show r + (k + 1) = r + 1 + k by omega, show c + (k + 1) = c + 1 + k by omega]
      exact hk
    · exact ⟨0, bdCount_mem.mpr ⟨h, h'⟩⟩

/-- Every cell `(r, c)` of `B^∂` has `r < ℓ` and `c < μ_0`. -/
theorem bdCount_lt {μ : YoungDiagram} {a : ℕ × ℕ} (ha : a ∈ bdCells μ) :
    a.1 < μ.colLen 0 ∧ a.2 < μ.rowLen 0 := by
  have hm := (bdCount_mem.mp ha).1
  exact ⟨YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le _) hm),
    YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le _) le_rfl hm)⟩

/- Proof (source). window_germ_algebraic.tex, (2.1), lines 167–172: "For the third: the cells
$c$ with $xyc \notin B_\mu$ form the border strip of $\mu$ from the last cell of row $0$ to the
last cell of column $0$." The count of the cells of that strip is the following.

Let $\ell$ be the number of the rows and $\mu_0$ the number of the columns of $\mu \neq \emptyset$,
and $B^\partial = \{(r, c) \in \mu : (r+1, c+1) \notin \mu\}$. Every $(r, c) \in B^\partial$ has
$r < \ell$ and $c < \mu_0$, since $(r, 0), (0, c) \in \mu$. Put
$\phi(r, c) = c + (\ell - 1) - r$, so $\phi$ maps $B^\partial$ into
$\{0, 1, \dots, \ell + \mu_0 - 2\}$. We show that $\phi$ is a bijection onto this set, which gives
$|B^\partial| = \ell + \mu_0 - 1$.

Injective: let $(r, c), (r', c') \in B^\partial$ with $c - r = c' - r'$. If $r < r'$, then $c < c'$,
so $(r+1, c+1) \le (r', c')$ in both coordinates and $(r+1, c+1) \in \mu$ because $\mu$ is a lower
set, which contradicts $(r, c) \in B^\partial$. By symmetry $r = r'$, and then $c = c'$.

Surjective: let $0 \le n \le \ell + \mu_0 - 2$. Put $r_0 = \max(\ell - 1 - n, 0)$ and
$c_0 = \max(n - \ell + 1, 0)$, so that $\phi(r_0, c_0) = n$ and one of $r_0, c_0$ is $0$. If
$n \le \ell - 1$, then $(r_0, 0) \in \mu$ since $r_0 < \ell$. If $n > \ell - 1$, then
$(0, c_0) \in \mu$ since $c_0 < \mu_0$. The cells $(r_0 + k, c_0 + k)$ of $\mu$ have
$c_0 + k < \mu_0$, so there is a largest $k$ with $(r_0 + k, c_0 + k) \in \mu$. For it
$(r_0 + k + 1, c_0 + k + 1) \notin \mu$, so $(r_0 + k, c_0 + k) \in B^\partial$, and
$\phi(r_0 + k, c_0 + k) = \phi(r_0, c_0) = n$. -/

/-- **The number of the cells of `B^∂`** (`window_germ_algebraic.tex`, (2.1), lines 167–172): for
`μ ≠ ∅` (that is `(0, 0) ∈ μ`),
`|B^∂| = ℓ + μ_0 - 1`, with `ℓ` the number of the rows and `μ_0` the number of the columns
of `μ`. -/
theorem card_bdCells (μ : YoungDiagram) (h0 : (0, 0) ∈ μ.cells) :
    (bdCells μ).card + 1 = μ.colLen 0 + μ.rowLen 0 := by
  have hpos : 0 < μ.colLen 0 :=
    YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp h0)
  have key : (bdCells μ).card = (Finset.range (μ.rowLen 0 + μ.colLen 0 - 1)).card := by
    apply Finset.card_bij (fun a _ => a.2 + (μ.colLen 0 - 1) - a.1)
    · intro a ha
      have := bdCount_lt ha
      rw [Finset.mem_range]
      omega
    · intro a ha b hb hab
      have hA := bdCount_lt ha
      have hB := bdCount_lt hb
      have h1 : a.1 = b.1 := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · exact (bdCount_mem.mp ha).2
            (μ.up_left_mem (by omega) (by omega) (bdCount_mem.mp hb).1)
        · exact (bdCount_mem.mp hb).2
            (μ.up_left_mem (by omega) (by omega) (bdCount_mem.mp ha).1)
      exact Prod.ext h1 (by omega)
    · intro n hn
      rw [Finset.mem_range] at hn
      have hstart : ((μ.colLen 0 - 1) - n, n - (μ.colLen 0 - 1)) ∈ μ := by
        by_cases hn' : n ≤ μ.colLen 0 - 1
        · rw [show n - (μ.colLen 0 - 1) = 0 by omega, YoungDiagram.mem_iff_lt_colLen]
          omega
        · rw [show (μ.colLen 0 - 1) - n = 0 by omega, YoungDiagram.mem_iff_lt_rowLen]
          omega
      obtain ⟨k, hk⟩ := bdCount_diag μ (μ.rowLen 0) _ _ (by omega) hstart
      refine ⟨_, hk, ?_⟩
      have := bdCount_lt hk
      simp only at this ⊢
      omega
  rw [key, Finset.card_range]
  omega

end WGA

end UnionCorr
