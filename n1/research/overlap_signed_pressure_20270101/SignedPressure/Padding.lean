import SignedPressure.Panel

/-! Remove the auxiliary offset at fixed period. The conclusion concerns the original ratio and allows the weight to vary with period. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SignedPressure

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift PressureRatio
variable {X : Model} {u : ℕ → ℝ}

theorem growing (f : Frame X) : Tendsto X.V atTop atTop := by
  have h (n : ℕ) : ∀ i, n * X.k ≤ i → (2 : ℝ) ^ n ≤ X.V i := by
    induction n with
    | zero => intro i _; simpa using f.volume_one i
    | succ n ih =>
      intro i hi
      rw [Nat.succ_mul] at hi
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' (show X.k ≤ i by omega)
      rw [pow_succ']
      exact le_trans (mul_le_mul_of_nonneg_left (ih a (by omega)) (by norm_num)) (f.volume_step a)
  apply tendsto_atTop.2
  intro R
  obtain ⟨n,t⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually (eventually_gt_atTop R)).exists
  exact (eventually_ge_atTop (n * X.k)).mono fun i hi => t.le.trans (h n i hi)

theorem unpad {q v t a c ε : ℝ} (p : 0 ≤ q) (b : 0 < v) (j : 0 < t) (r : t ≤ 1)
    (g : 0 < a) (h : a ≤ Real.exp (-ε*v)) (m : Real.log 2 ≤ ε/2*v)
    (eq : c*v = Real.log (VacuumShare.damp (t*q) + (a+1)) - Real.log (VacuumShare.damp (t*q) + a))
    (s : c ≤ ε/2) : Real.exp (-ε*v) ≤ q := by
  by_contra! low
  let y := VacuumShare.damp (t*q)
  have z : 0 ≤ y := div_nonneg (by positivity) (by positivity)
  have l : y ≤ q :=
    (div_le_self (mul_nonneg j.le p) (le_add_of_nonneg_right (mul_nonneg j.le p))).trans
      (mul_le_of_le_one_left p r)
  have i : Real.log (y+a) < Real.log (2 * Real.exp (-ε*v)) :=
    Real.log_lt_log (add_pos_of_nonneg_of_pos z g) (by linarith)
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at i
  have u := Real.log_nonneg (by linarith : 1 ≤ y+(a+1))
  change c*v = Real.log (y+(a+1)) - Real.log (y+a) at eq
  linarith [mul_le_mul_of_nonneg_right s b.le]

end SignedPressure

#print axioms SignedPressure.growing
#print axioms SignedPressure.unpad
