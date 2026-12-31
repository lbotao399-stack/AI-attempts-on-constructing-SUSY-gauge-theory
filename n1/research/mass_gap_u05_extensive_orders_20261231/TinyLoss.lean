import LinkVolume.Expense

/-! A quantitative perturbation estimate, uniform in the requested accuracy order once the lattice is fine enough. -/
noncomputable section
namespace LinkVolume
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GaugeMass XuGap.ActualU2APShiftPower
open XuGap.ActualU2FlatKinetic XuGap.ActualU2FlatInvertibility
open XuGap.ActualU2GWAlgebra XuGap.ActualU2PfaffianBinomial
variable {n : ℕ} [NeZero n] {U V : Config n} {A B T : Op n}
variable {k : ℕ} {μ : Fin 4} {β δ r t : ℝ}
open SeaDisk
open XuGap.ActualU1SignScalarU01
open scoped Classical
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1AdjointChordU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1MatrixSpectralU01
open MeasureTheory XuGap.ActualU1GaugeContinuityU01
variable {c ε : ℝ} {u v : SU2} {P Q : Mat2}
open BoundaryWords ThermalWords TwistedVacuum PairedWords
open LatticeGap XuGap.ActualU1SourceWellDefinedU01
variable {ρ : ℝ} {g : Geometry}
open LatticeDag.BoundsSplit LatticeDag.Ordered
variable {tr : Trajectory} {i N j l m d b : ℕ}
variable {f : ℕ → ℕ}
open XuGap.OriginalMeasure
variable {z : ℂ} {S : Config n → Op n}

theorem loss_product (a : 0 < r) (b : r ≤ 1) (c : Real.exp 1 * r ≤ 1)
    (p : 1 ≤ t) (e : 0 ≤ δ) (h : t*δ ≤ r^(l+1)) : t * loss δ ≤ r^l := by
  have d := (le_mul_of_one_le_left e p).trans (h.trans (pow_le_one₀ a.le b))
  rw [loss,mul_left_comm]
  apply (mul_le_mul (Real.exp_le_exp.mpr d) h (mul_nonneg (by linarith) e)
    (Real.exp_nonneg _)).trans
  rw [pow_succ',← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) c

theorem tiny_loss (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, ∀ l, expense tr i N * loss
      (drift (tr.size i N) 1 (tiny tr i N l)) ≤ tr.a N ^ l := by
  filter_upwards [pair_expense tr i,scale_ge tr (Real.exp 1),
    tr.a_lim.eventually (gt_mem_nhds zero_lt_one)] with N h t b
  have a := tr.a_pos N
  have y : Real.exp 1 * tr.a N ≤ 1 := by
    rw [scale,← one_div] at t
    exact (le_div_iff₀ a).mp t
  intro l
  apply loss_product a b.le y (expense_one _ _ _) _ (compressed h l)
  exact drift_nn _ zero_lt_one (by unfold tiny; positivity)

#print axioms LinkVolume.loss_product
#print axioms LinkVolume.tiny_loss

end LinkVolume
end
