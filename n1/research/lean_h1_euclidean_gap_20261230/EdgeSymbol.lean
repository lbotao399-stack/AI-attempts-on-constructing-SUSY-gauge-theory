import ExactRate

/-!
# Resolving the threshold by a bounded spectral symbol

Work on the full symbol space. Below the threshold we set the
normalized symbol to zero, including on the ground band.
-/
noncomputable section
open Filter Topology MeasureTheory
namespace XuGap

def edgeMultiplier (e : ℝ) (p : FourMomentum) : ℂ :=
  if e ≤ p.1 then (Real.exp (e - p.1) : ℂ) else 0

def edgeLevel (e : ℝ) (p : FourMomentum) : ℂ := if p.1 = e then 1 else 0

theorem edgeMultiplier_le (e : ℝ) (p : FourMomentum) : ‖edgeMultiplier e p‖ ≤ 1 := by
  unfold edgeMultiplier
  split
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact sub_nonpos.mpr (by assumption)
  · simp

theorem edge_powers_bounded (e : ℝ) (n : ℕ) :
    BoundedSymbol (fun p => edgeMultiplier e p ^ n) := by
  refine ⟨Measurable.pow_const (Measurable.ite (measurableSet_le measurable_const measurable_fst)
    (by fun_prop) measurable_const) n, 1, fun p => ?_⟩
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (edgeMultiplier_le _ _)

theorem edgeLevel_bounded (e : ℝ) : BoundedSymbol (edgeLevel e) := by
  refine ⟨Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    measurable_const measurable_const, 1, fun p => ?_⟩
  unfold edgeLevel
  split <;> simp

theorem edge_pointwise (e : ℝ) (p : FourMomentum) :
    Tendsto (fun n : ℕ => edgeMultiplier e p ^ n) atTop (𝓝 (edgeLevel e p)) := by
  by_cases hp : p.1 = e
  · simp [edgeMultiplier, edgeLevel, hp, tendsto_const_nhds]
  rw [edgeLevel, if_neg hp]
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  unfold edgeMultiplier
  split
  · rename_i h
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    exact sub_neg.mpr (lt_of_le_of_ne h (Ne.symm hp))
  · simp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)

theorem JointSpectrum.edge_read_power (e : ℝ) (n : ℕ) :
    S.read (fun p => edgeMultiplier e p ^ n) = (S.read (edgeMultiplier e)) ^ n := by
  have one : BoundedSymbol (edgeMultiplier e) := by
    simpa only [pow_one] using edge_powers_bounded e 1
  induction n with
  | zero => simp only [pow_zero, S.one]
  | succ n ih =>
    simp only [pow_succ]
    rw [S.mul (edge_powers_bounded e n) one, ih]

theorem JointSpectrum.edge_read_limit (e : ℝ) (x : H) :
    Tendsto (fun n : ℕ => (S.read (edgeMultiplier e) ^ n) x)
      atTop (𝓝 (S.read (edgeLevel e) x)) := by
  simp_rw [← S.edge_read_power]
  apply S.strong (fun n p => edgeMultiplier e p ^ n) _ (edge_powers_bounded e)
    (edgeLevel_bounded e) (K := 2) _ (edge_pointwise e) x
  intro n p
  refine (norm_sub_le _ _).trans ?_
  have a : ‖edgeMultiplier e p ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (edgeMultiplier_le _ _)
  have b : ‖edgeLevel e p‖ ≤ 1 := by unfold edgeLevel; split <;> simp
  linarith

#print axioms XuGap.edgeMultiplier
#print axioms XuGap.edgeLevel
#print axioms XuGap.edgeMultiplier_le
#print axioms XuGap.edge_powers_bounded
#print axioms XuGap.edgeLevel_bounded
#print axioms XuGap.edge_pointwise
#print axioms XuGap.JointSpectrum.edge_read_power
#print axioms XuGap.JointSpectrum.edge_read_limit
end XuGap
