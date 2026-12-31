import XuGap.ActualU2FlatInvertibility
import SeaDisk.TraceNorm

/-! The four-AP half cycle gives an explicit left inverse of each flat symmetric difference. -/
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

def undo (T : Op n) (k : ℕ) := -(∑ j ∈ Finset.range k, (T^2)^j) * T

omit [NeZero n] in
theorem undo_diff (e : T*star T = 1) (a : (T^2)^k = -1) :
    undo T k * ((1/2:ℂ) • (T - star T)) = 1 := by
  rw [undo,mul_smul_comm,mul_assoc,mul_sub,e,← pow_two,neg_mul,geom_sum_mul,a]
  module

theorem undo_norm (e : ‖T‖ = 1) (k : ℕ) : ‖undo T k‖ ≤ (k:ℝ) := by
  apply le_trans (norm_mul_le _ _)
  rw [norm_neg,e,mul_one]
  apply le_trans (norm_sum_le _ _)
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using
    (Finset.sum_le_sum (s:=Finset.range k) (f:=fun j => ‖(T^2)^j‖) (g:=fun _ => (1:ℝ))
      fun j _ => by dsimp only; rw [← pow_mul]; exact (norm_pow_le _ _).trans (by rw [e,one_pow]))

theorem flat_undo (g : Geometry) (μ : Fin 4) :
    ∃ A : Op g.n, A * (flatFrame g.n).diff μ = 1 ∧ ‖A‖ ≤ (g.n:ℝ) := by
  let T := shift (identityConfig g.n) μ
  obtain ⟨k,u⟩ := g.even
  have a : (T^2)^k = -1 := by
    rw [← pow_mul,show 2*k = g.n by omega]
    exact identity_shift_ap_power (by have := g.lower; omega) μ
  have t : ‖T‖ = 1 := (flatFrame g.n).shift_norm μ
  exact ⟨undo T k,undo_diff (actual_shift_unitaryR _ μ) a,
    (undo_norm t k).trans (Nat.cast_le.mpr (by omega))⟩

#print axioms LinkVolume.undo
#print axioms LinkVolume.undo_diff
#print axioms LinkVolume.undo_norm
#print axioms LinkVolume.flat_undo

end LinkVolume
end
