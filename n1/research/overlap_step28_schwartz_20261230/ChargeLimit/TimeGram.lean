import ChargeLimit.TimeTests

/-! The positive quadratic reading of one signed profile implies
all finite matrix inequalities by linearity on compact supports. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {a b c e : ℝ} {P H : ℝ → ℝ}
variable {k l : ℝ → ℝ} {η : Fin n → ℝ → ℝ}

lemma entry_combo (f : ℝ → ℝ) (η : Fin n → ℝ → ℝ) (w : Fin n → ℝ) (p : ℝ × ℝ) :
    entry f (fun u => ∑ i, w i * η i u) (fun u => ∑ i, w i * η i u) p =
      ∑ i, ∑ j, w i * w j * entry f (η i) (η j) p := by
  simp only [entry,times,Finset.sum_mul]
  simp only [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem Smeared.gram (p : Smeared f) (hf : ContinuousOn f (Ioi 0))
    (d : ∀ i, TimeTest (η i)) (w : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, w i * w j * cross f (η i) (η j) := by
  refine (p _ (TimeTest.combo d w)).trans_eq ?_
  have hi (i j : Fin n) := (entry_integrable hf (d i) (d j)).const_mul (w i * w j)
  unfold cross
  simp_rw [entry_combo f η w]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [integral_const_mul]

end ChargeLimit.VacuumSign
