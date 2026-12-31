import SectorGap.ExpGeometric

/-!
# A complex exponential enclosure on a real action interval

All powers are centered at the middle of the admitted action range.
The analytic estimate works for complex couplings without projecting
away a phase. The common subtraction is allowed to amplify the error.
-/

noncomputable section
namespace SectorGap.DiskTail
open ExpCut

def coef (z : ℂ) (j : ℕ) : ℂ := z^j / (j.factorial:ℂ)
def series (m : ℕ) (z : ℂ) : ℂ := ∑ j ∈ Finset.range m, coef z j

theorem norm_coef (z : ℂ) (j : ℕ) : ‖coef z j‖ = term ‖z‖ j := by
  rw [coef,term,norm_div,norm_pow,Complex.norm_natCast]

theorem exp_sum (z : ℂ) : HasSum (coef z) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp ℂ z

theorem truncate {E : Type*} [NormedAddCommGroup E] (f : ℕ → E) (m : ℕ) :
    HasSum (fun j => if j < m then f j else 0) (∑ j ∈ Finset.range m, f j) := by
  have eq : ∑ j ∈ Finset.range m, f j =
      ∑ j ∈ Finset.range m, if j < m then f j else 0 :=
    Finset.sum_congr rfl fun j hj => (if_pos (Finset.mem_range.mp hj)).symm
  rw [eq]
  exact hasSum_sum_of_ne_finset_zero fun j hj => if_neg (mt Finset.mem_range.mpr hj)

theorem uniform {z : ℂ} {L : ℝ} (m : ℕ) (h : ‖z‖ ≤ L) :
    ‖Complex.exp z - series m z‖ ≤ Real.exp (Real.exp 1 * L - m * 1) := by
  apply le_trans _ (uniform_tail m zero_lt_one (norm_nonneg _) h)
  rw [abs_of_nonneg (sub_nonneg.mpr (below _ (norm_nonneg _)))]
  refine ((exp_sum z).sub (truncate (coef z) m)).norm_le_of_bounded
    ((mass ‖z‖).sub (truncate (term ‖z‖) m)) (fun j => ?_)
  by_cases hj : j < m <;> simp [hj,norm_coef]

end SectorGap.DiskTail

#print axioms SectorGap.DiskTail.norm_coef
#print axioms SectorGap.DiskTail.exp_sum
#print axioms SectorGap.DiskTail.truncate
#print axioms SectorGap.DiskTail.uniform
