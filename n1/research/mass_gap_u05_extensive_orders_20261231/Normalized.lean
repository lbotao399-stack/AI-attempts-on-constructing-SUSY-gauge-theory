import LinkVolume.ExtraMargin
import LinkVolume.DoubleCost

/-! Simultaneous stability of the normalized readings, with cutoff independent of accuracy order, perturbation and polynomial insertion. -/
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
open LatticeDag.Compact LatticeDag.Exchange
variable {P : Config n → Obs n} {B₀ : ℝ}

theorem margin_floor (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, ∀ l, ∀ S : Config (tr.size i N) → Op (tr.size i N),
      Near (tr.β i N) S (margin tr i N l) → Probeable (tr.β i N) S →
      ‖SeaDisk.partition (tr.β i N) S - denominatorA tr i N‖ ≤
        1/2*‖denominatorA tr i N‖ := by
  filter_upwards [tiny_uniform tr i,tr.a_lim.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/2))] with N e t
  intro l S h p
  rw [margin_eq] at h
  apply (e _ _ h p).trans
  have a : tr.a N < 1/2 := t
  have b : 1 ≤ 19*sites tr i N+(l+1) := by omega
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (pow_le_pow_of_le_one (tr.a_pos _).le (by linarith) b).trans
  simpa only [pow_one] using a.le

theorem normalized (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, ∀ l, ∀ S : Config (tr.size i N) → Op (tr.size i N),
      Near (tr.β i N) S (margin tr i N l) → Probeable (tr.β i N) S →
      ∀ P ∈ LatticeDag.Compact.Good (tr.size i N), ∀ B : ℝ, 0 ≤ B →
      (∀ U, weighted 1 (P U) ≤ B) →
      SummableLinks (tr.β i N) (SeaDisk.inserted S P) →
      ‖readPerturbed (tr.β i N) S P - expect (tr.β i N) 0 P‖ ≤ tr.a N^l * B := by
  filter_upwards [margin_floor tr i,margin_loss tr i] with N h w
  intro l S e p P q B k a y
  have t := double_cost (tr.lattice i N).even q k a e p y
    (denominatorA_nz _ _ _) (h _ _ e p)
  have x := tr.a_pos N
  have d := drift_nn (tr.size i N) zero_lt_one
    (show 0 ≤ margin tr i N l by unfold margin; positivity)
  have m : 0 ≤ loss (drift (tr.size i N) 1 (margin tr i N l)) :=
    mul_nonneg (Real.exp_nonneg _) d
  exact t.trans ((quadratic_charge (expense_one tr i N) k m).trans
    (mul_le_mul_of_nonneg_right (w l) k))

#print axioms LinkVolume.margin_floor
#print axioms LinkVolume.normalized

end LinkVolume
end
