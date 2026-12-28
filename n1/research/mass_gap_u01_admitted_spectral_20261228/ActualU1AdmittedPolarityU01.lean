import XuGap.ActualU1WilsonFrameU01
import XuGap.ActualU1AdjointChordU01
import XuGap.ActualU1PolarityConvergenceU01
namespace XuGap.ActualU1AdmittedPolarityU01
noncomputable section
open scoped Matrix Matrix.L2OpNorm
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1BlockShiftU01 ActualU1AdjointChordU01
open ActualU1WilsonGapAlgebraU01 ActualU1MatrixSpectralU01 ActualU1PolarityConvergenceU01
theorem shift_commutator_admitted {n:ℕ} [NeZero n] (β:ℝ) (U:Config n)
    (h:gaugeDensity β U≠0) (μ ν:Fin 4) (hμν:μ<ν) :
    Switch (shift U μ) (shift U ν) (1/40) := by
  unfold Switch
  simp only [shift_block,blockShift_mul]
  rw [advancePerm_comm ν μ,blockShift_sub]
  apply blockShift_norm_le _ _ _ (by norm_num)
  intro x
  let A := U (x,μ)*U (advance x μ,ν)
  let B := U (x,ν)*U (advance x ν,μ)
  have hp : plaquetteGroup U x μ ν=A*B⁻¹ := by simp [plaquetteGroup,A,B,mul_assoc]
  have hAB : adMatrix A-adMatrix B=(adMatrix (plaquetteGroup U x μ ν)-1)*adMatrix B := by
    rw [hp,adjoint_mul A B⁻¹,adjoint_inverse,sub_mul,one_mul,mul_assoc,adjoint_unitaryL,mul_one]
  have hc := actual_adjoint_plaquette_admitted β U h x μ ν hμν
  have hB := unitary_norm (adMatrix B) (adjoint_unitaryL B)
  have hn : ‖adMatrix A-adMatrix B‖≤1/40 := by
    rw [hAB]
    exact (norm_mul_le _ _).trans (by rw [hB,mul_one]; exact hc.le)
  change ‖shiftFiber U μ x*shiftFiber U ν (advance x μ)-
    shiftFiber U ν x*shiftFiber U μ (advance x ν)‖≤_
  simp only [shiftFiber,seam_other x μ ν hμν.ne,seam_other x ν μ hμν.ne.symm,
    smul_mul_assoc,mul_smul_comm,smul_smul,fiberColor_mul,←adjoint_mul]
  rw [mul_comm (spinSeam x ν) (spinSeam x μ),←smul_sub,←fiberColor_sub]
  change ‖(spinSeam x μ*spinSeam x ν) • fiberColor (adMatrix A-adMatrix B)‖≤_
  rw [norm_smul,norm_mul]
  have hs (ι:Fin 4) : ‖spinSeam x ι‖=1 := by unfold spinSeam; split <;> simp
  rw [hs,hs,one_mul,one_mul]
  exact (fiberColor_norm_le _).trans hn

theorem actual_wilson_hermitian {n:ℕ} [NeZero n] (U:Config n) :
    (wilsonH U).IsHermitian := by
  rw [←actual_H_literal U]
  exact (actualWilsonFrame U).H_star

theorem actual_slack_admitted {n:ℕ} [NeZero n] (β:ℝ) (U:Config n) 
    (h:gaugeDensity β U≠0) : ‖slack (wilsonH U)‖≤1023/1024 := by
  let W := actualWilsonFrame U
  have hE := W.H_square_error (e:=1/40) (fun i j hij=>shift_commutator_admitted β U h i j hij)
  change ‖W.H^2-1-W.gramSum‖≤30*(1/40:ℝ) at hE
  let E := W.H^2-1-W.gramSum
  have he : W.H^2=1+W.gramSum+E := by dsimp [E]; abel
  have hEn : ‖E‖≤3/4 := by dsimp [E]; linarith
  rw [←actual_H_literal U]
  exact slack_norm_from_gram W.H W.gramSum E W.gramSum_psd W.gramSum_norm hEn he

theorem actual_wilson_gap {n:ℕ} [NeZero n] (β:ℝ) (U:Config n)
    (h:gaugeDensity β U≠0) (i:Slot n) :
    (1/4:ℝ)≤((actual_wilson_hermitian U).eigenvalues i)^2 :=
  hermitian_gap_from_slack _ _ (actual_slack_admitted β U h) i

theorem actual_series_summable {n:ℕ} [NeZero n] (β:ℝ) (U:Config n)
    (h:gaugeDensity β U≠0) :
      Summable (fun k:ℕ => (signCoeff k:ℂ) • (slack (wilsonH U))^k) :=
  polarity_series_summable _ (actual_slack_admitted β U h)
#print axioms shift_commutator_admitted
#print axioms actual_wilson_hermitian
#print axioms actual_slack_admitted
#print axioms actual_wilson_gap
#print axioms actual_series_summable
end
end XuGap.ActualU1AdmittedPolarityU01
