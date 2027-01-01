import WilsonCompare.Distance
import WilsonCompare.Wilson

/-! Transfer the sharp estimate to the antiperiodic shift and all seam phases. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1WilsonGapAlgebraU01 (WilsonFrame Switch)
open IndexTransport
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01
open XuGap.ActualU1MatrixSpectralU01
namespace WilsonCompare

-- Block organization follows ActualU1AdmittedPolarityU01.shift_commutator_admitted.
theorem block_commutator {n:ℕ} [NeZero n] (U:Config n)
    {r:ℝ} (hr : 0 ≤ r) (μ ν:Fin 4) (hμν:μ<ν)
    (h:∀ x, ‖(1:Mat2)-plaquette U x μ ν‖ ≤ r) :
    Switch (shift U μ) (shift U ν) (2*r) := by
  unfold Switch
  simp only [shift_block,blockShift_mul]
  rw [advancePerm_comm ν μ,blockShift_sub]
  apply blockShift_norm_le _ _ _ (by positivity)
  intro x
  let A := U (x,μ)*U (advance x μ,ν)
  let B := U (x,ν)*U (advance x ν,μ)
  have hp : plaquetteGroup U x μ ν=A*B⁻¹ := by simp [plaquetteGroup,A,B,mul_assoc]
  have hAB : adMatrix A-adMatrix B=(adMatrix (plaquetteGroup U x μ ν)-1)*adMatrix B := by
    rw [hp,adjoint_mul A B⁻¹,adjoint_inverse,sub_mul,one_mul,mul_assoc,adjoint_unitaryL,mul_one]
  have hc := chord_le (plaquetteGroup U x μ ν)
  rw [plaquette_group_matrix] at hc
  have ht := hc.trans (mul_le_mul_of_nonneg_left (h x) (by norm_num))
  have hB := unitary_norm (adMatrix B) (adjoint_unitaryL B)
  have hn : ‖adMatrix A-adMatrix B‖≤2*r := by
    rw [hAB]
    exact (norm_mul_le _ _).trans (by rw [hB,mul_one]; exact ht)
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

variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (h : gaugeDensity β U ≠ 0)

include h in
theorem commutator (μ ν : Fin 4) (p : μ < ν) :
    Switch (shift U μ) (shift U ν) (1/60) := by
  have q := block_commutator U (r := 1/120) (by norm_num) μ ν p
    (fun x => (actual_plaquette_admitted β U h x μ ν p).le)
  exact q.trans (by norm_num)

include h in
theorem admitted : Tight (actualWilsonFrame U) := by
  intro μ ν p
  exact (commutator β U h μ ν p).trans (by norm_num)

include h in
theorem seam {z : Fin 4 → ℂ} (g : Circular z) :
    Tight (rotate U g) := by
  intro μ ν p
  change ‖changed U z μ*changed U z ν - changed U z ν*changed U z μ‖ ≤ _
  rw [square_norm U g]
  exact (commutator β U h μ ν p).trans (by norm_num)

end WilsonCompare

#print axioms WilsonCompare.block_commutator
#print axioms WilsonCompare.commutator
#print axioms WilsonCompare.admitted
#print axioms WilsonCompare.seam
