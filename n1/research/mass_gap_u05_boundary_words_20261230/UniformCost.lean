import BoundaryWords.SegmentLipschitz
import BoundaryWords.ClockCost
import BoundaryWords.BareEquivalent

/-! One power controls the length of the admissible interval, magnitude and mass variation at once. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU2GaugeMass XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SignScalarU01
open ThermalWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m u s : ℝ} {k : ℕ}
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1AdmittedPolarityU01
variable {A : Op n} {t r : ℝ}
open scoped ComplexOrder
open MeasureTheory LatticeGap TwistedVacuum PairedWords
open XuGap.ActualU1SourceWellDefinedU01
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {i N b l c j : ℕ} {M : ℕ → ℝ}
open LatticeGap.Xi
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
variable {P : Raw} {F : ℕ → ℝ}

def referenceRatio (tr : Trajectory) (i : ℕ) (M : ℕ → ℝ) (N : ℕ) :=
  ‖denominator (n:=tr.size i N) (tr.β i N) (M N)‖ / ‖denominatorA tr i N‖

def slope (tr : Trajectory) (i : ℕ) (M F : ℕ → ℝ) (N : ℕ) :=
  referenceRatio tr i M N * F N * (1 + referenceRatio tr i M N) *
    (pairCount (tr.size i N):ℝ) * (M N)⁻¹

theorem Reference.control (q : Reference tr i M) (v : Grows tr F) :
    ∃ b : ℕ, ∀ᶠ N in atTop, tr.a N ^ b ≤ M N ∧
      referenceRatio tr i M N * F N ≤ scale tr N ^ b ∧ slope tr i M F N ≤ scale tr N ^ b := by
  have r : Grows tr (referenceRatio tr i M) := q.partition
  have t : Grows tr (slope tr i M F) :=
    (((r.mul v).mul ((growth_const tr 1).add r)).mul (pairs_grow tr i)).mul q.inverse
  obtain ⟨k,hk⟩ := q.inverse
  obtain ⟨l,hl⟩ := r.mul v
  obtain ⟨c,hc⟩ := t
  refine ⟨k+l+c,?_⟩
  filter_upwards [q.mass,hk,hl,hc,scale_ge tr 1] with N d a e u z
  refine ⟨?_,(le_abs_self _).trans (e.trans (pow_le_pow_right₀ z (by omega))),
    (le_abs_self _).trans (u.trans (pow_le_pow_right₀ z (by omega)))⟩
  have y : (M N)⁻¹ ≤ scale tr N ^ (k+l+c) :=
    (le_abs_self _).trans (a.trans (pow_le_pow_right₀ z (by omega)))
  rw [scale,inv_pow] at y
  exact (inv_le_inv₀ d.1 (pow_pos (tr.a_pos _) _)).mp y

#print axioms BoundaryWords.referenceRatio
#print axioms BoundaryWords.slope
#print axioms BoundaryWords.Reference.control

end BoundaryWords
end
