import ScalarCentering.Coefficients
import ScalarCentering.SmallCell

namespace ScalarCentering

variable {X : Box} {t s N : ℕ}

noncomputable def exampleLevels (X : Box) (N : ℕ) (ε : ℝ) : Levels X N ℝ ℝ where
  c t := if ht : t < N then coefficients (X.a N) (stencil X ht ε) else 0

theorem example_read (X : Box) (ht : t < N) (ε : ℝ) (g : Point → ℝ) :
    root (X.a N) ((exampleLevels X N ε).c t) g =
      price X.L 1 ε t * probe X t g := by
  simp only [exampleLevels, dif_pos ht, stencil_read]

theorem example_priced (X : Box) (N : ℕ) (ε : ℝ) :
    Priced (exampleLevels X N ε) 1 ε := by
  intro t ht g _ _ hl
  rw [example_read X ht, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (price_nonneg (ratio_pos X) zero_le_one ε t)]
  exact mul_le_of_le_one_right (price_nonneg (ratio_pos X) zero_le_one ε t) (probe_norm X t hl)

theorem example_mean (X : Box) (ht : t < N) (ε : ℝ) (f : Point → ℝ) :
    uniform (exampleLevels X N ε) f t = 0 := by
  have ha := (spacing X t).1
  have he := root_mean (mesh_ratio X ht.le) ((exampleLevels X N ε).c t)
    (fineTotal (X.n t * X.m t N) (X.a N) f)
  rw [example_read X ht, probe_constant, mul_zero, smul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero 4 ha.ne')

theorem example_charge (X : Box) (ht : t < N) (ε : ℝ) (f : Point → ℝ) :
    original (exampleLevels X N ε) f t = charge X ε f t := by
  have ha := (spacing X t).1
  have he := root_raw (n := X.n t) (mesh_ratio X ht.le) ((exampleLevels X N ε).c t) f
  rw [example_read X ht, smul_eq_mul] at he
  unfold charge original
  rw [he, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 4 ha.ne')]

/-- Exact signed failure under the unit-root hypothesis. For ε=0 the array
already satisfies the stronger bound without any epsilon loss. -/
theorem sharp_marks (hL : 3 ∣ X.L) (hs : s ≤ N) (ε lead : ℝ) :
    let R := exampleLevels X N ε
    let f := modes X N (weights X (1/10 + ε))
    kept R f s lead - translated R f lead =
      -(((N - s : ℕ) : ℝ) * (X.side ^ 4 / X.h ^ 2)) := by
  intro R f
  have hz (t : ℕ) (ht : t ∈ Finset.range s) : uniform R f t = 0 :=
    example_mean X (lt_of_lt_of_le (Finset.mem_range.mp ht) hs) ε f
  have hc (t : ℕ) (ht : t ∈ Finset.Ico s N) : fluctuation R f t = charge X ε f t := by
    have htN := (Finset.mem_Ico.mp ht).2
    unfold fluctuation R
    rw [example_mean X htN, sub_zero, example_charge X htN]
  rw [mark_split R f hs, Finset.sum_eq_zero hz, Finset.sum_congr rfl hc, zero_sub]
  exact congrArg Neg.neg (endpoint_sum hL s N ε)

end ScalarCentering

#print axioms ScalarCentering.example_read
#print axioms ScalarCentering.example_priced
#print axioms ScalarCentering.example_mean
#print axioms ScalarCentering.example_charge
#print axioms ScalarCentering.sharp_marks
