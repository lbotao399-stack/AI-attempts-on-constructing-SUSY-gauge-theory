import Su2Thermal.Admission

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1WilsonFrameU01.lean at 7b56eecdf. -/
section
set_option maxHeartbeats 3000000
namespace Thermal.ActualU1WilsonFrameU01
noncomputable section
open scoped Matrix Kronecker BigOperators Matrix.L2OpNorm
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualU1BlockShiftU01 ActualU1WilsonGapAlgebraU01 ActualMicroscopicRowsU01

theorem advance_retreat {n:Shape} (x:Site n) (μ:Fin 4) :
    advance (retreat x μ) μ=x := by
  fin_cases μ <;> simp [advance,retreat]

def advancePerm {n:Shape} (μ:Fin 4) : Equiv.Perm (Site n) where
  toFun x := advance x μ
  invFun x := retreat x μ
  left_inv x := retreat_advance x μ
  right_inv x := advance_retreat x μ

theorem advancePerm_comm {n:Shape} (μ ν:Fin 4) :
    (advancePerm (n:=n) μ).trans (advancePerm ν)=
      (advancePerm ν).trans (advancePerm μ) := by
  apply Equiv.ext
  intro x
  exact advance_comm x μ ν

theorem advance_coord_other {n:Shape} (x:Site n) (μ ν:Fin 4) (hne:μ≠ν) :
    coord (advance x μ) ν=coord x ν := by
  fin_cases μ <;> fin_cases ν <;> simp_all [advance,coord]

theorem seam_other {n:Shape} (x:Site n) (μ ν:Fin 4) (hne:μ≠ν) :
    spinSeam (advance x μ) ν=spinSeam x ν := by
  simp [spinSeam,advance_coord_other x μ ν hne]

def shiftFiber {n:Shape} (U:Config n) (μ:Fin 4) (x:Site n) : FiberM :=
  spinSeam x μ • fiberColor (adMatrix (U (x,μ)))

theorem shift_block {n:Shape} (U:Config n) (μ:Fin 4) :
    shift U μ=blockShift (advancePerm μ) (shiftFiber U μ) := by
  ext i j
  by_cases h1:j.1=advance i.1 μ <;> by_cases h2:i.2.1=j.2.1 <;>
    simp [shift,blockShift,advancePerm,shiftFiber,fiberColor,adMatrix,
      Matrix.kronecker,Matrix.kroneckerMap,Matrix.one_apply,h1,h2]

theorem liftSpin_block {n:Shape} (M:SpinM) :
    liftSpin (n:=n) M=blockShift (Equiv.refl (Site n)) (fun _=>fiberSpin M) := by
  ext i j
  by_cases h1:i.1=j.1 <;> by_cases h2:i.2.2=j.2.2 <;>
    simp [liftSpin,blockShift,fiberSpin,Matrix.kronecker,Matrix.kroneckerMap,
      Matrix.one_apply,h1,h2,eq_comm]

theorem liftSpin_mul {n:Shape} (A B:SpinM) :
    liftSpin (n:=n) A*liftSpin B=liftSpin (A*B) := by
  rw [liftSpin_block,liftSpin_block,blockShift_mul,liftSpin_block]
  simp [fiberSpin_mul]

theorem liftSpin_star {n:Shape} (A:SpinM) : star (liftSpin (n:=n) A)=liftSpin (star A) := by
  rw [liftSpin_block,blockShift_star,liftSpin_block]
  simp [fiberSpin_star]

theorem liftSpin_one {n:Shape} : liftSpin (n:=n) 1=1 := by
  rw [liftSpin_block]
  simp only [fiberSpin_one]
  exact blockShift_one

theorem liftSpin_neg {n:Shape} (A:SpinM) : liftSpin (n:=n) (-A)=-liftSpin A := by
  ext i j
  by_cases h : i.1=j.1 ∧ i.2.2=j.2.2 <;> simp [liftSpin,h]

theorem shiftFiber_unitaryL {n:Shape} (U:Config n) (μ:Fin 4) (x:Site n) :
    star (shiftFiber U μ x)*shiftFiber U μ x=1 := by
  unfold shiftFiber spinSeam
  split <;> simp [fiberColor_star, fiberColor_mul,adjoint_unitaryL,fiberColor_one]

theorem shiftFiber_unitaryR {n:Shape} (U:Config n) (μ:Fin 4) (x:Site n) :
    shiftFiber U μ x*star (shiftFiber U μ x)=1 := by
  unfold shiftFiber spinSeam
  split <;> simp [fiberColor_star, fiberColor_mul,adjoint_unitaryR,fiberColor_one]

theorem actual_shift_unitaryL {n:Shape} (U:Config n) (μ:Fin 4) :
    star (shift U μ)*shift U μ=1 := by
  rw [shift_block]
  exact blockShift_unitaryL _ _ (shiftFiber_unitaryL U μ)

theorem actual_shift_unitaryR {n:Shape} (U:Config n) (μ:Fin 4) :
    shift U μ*star (shift U μ)=1 := by
  rw [shift_block]
  exact blockShift_unitaryR _ _ (shiftFiber_unitaryR U μ)

theorem liftSpin_shift_commute {n:Shape} (A:SpinM) (U:Config n) (μ:Fin 4) :
    Commute (liftSpin A) (shift U μ) := by
  unfold Commute SemiconjBy
  rw [liftSpin_block,shift_block,blockShift_mul,blockShift_mul]
  simp only [Equiv.refl_trans,Equiv.trans_refl,Equiv.refl_apply,shiftFiber,
    mul_smul_comm,smul_mul_assoc,fiber_spin_color_commute]

def actualWilsonFrame {n:Shape} (U:Config n) : WilsonFrame (Slot n) where
  T := shift U
  gamma i := liftSpin (gammaSpin i)
  chir := ActualFiniteSU2OverlapU01.chir
  shiftL := actual_shift_unitaryL U
  shiftR := actual_shift_unitaryR U
  gammaSA i := by rw [liftSpin_star,gamma_star]
  gammaSq i := by rw [liftSpin_mul,gamma_sq,liftSpin_one]
  cliff i j h := by rw [liftSpin_mul,liftSpin_mul,gamma_cliff i j h,liftSpin_neg]
  spins i j := liftSpin_shift_commute (gammaSpin i) U j
  chirSA := by unfold chir; rw [liftSpin_star,grading_star]
  chirSq := by unfold chir; rw [liftSpin_mul,grading_sq,liftSpin_one]
  graded i := by unfold chir; rw [liftSpin_mul,liftSpin_mul,grading_gamma,liftSpin_neg]
  signs i := liftSpin_shift_commute gradingSpin U i

theorem actual_H_literal {n:Shape} (U:Config n) :
    (actualWilsonFrame U).H=wilsonH U := rfl

end
end Thermal.ActualU1WilsonFrameU01
end

/-! Rectangular adaptation of n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1PolarityConvergenceU01.lean at 7b56eecdf. -/
section
namespace Thermal.ActualU1PolarityConvergenceU01
noncomputable section
open scoped Matrix BigOperators Matrix.L2OpNorm ComplexOrder
open ActualU1MatrixSpectralU01
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
open ActualFiniteSU2OverlapU01

theorem polarity_series_summable {n:Shape} (H : ActualFiniteSU2OverlapU01.Op n)
    (h : ‖slack H‖≤1023/1024) :
    Summable (fun k:ℕ => (signCoeff k:ℂ) • (slack H)^k) := by
  have hq : ‖slack H‖<1 := h.trans_lt (by norm_num)
  apply (summable_geometric_of_lt_one (norm_nonneg (slack H)) hq).of_norm_bounded
  intro k
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (signCoeff_nonneg k)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (signCoeff_le_one k)).trans (norm_pow_le _ _)

end
end Thermal.ActualU1PolarityConvergenceU01
end

/-! Rectangular adaptation of n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1AdmittedPolarityU01.lean at 7b56eecdf. -/
section
namespace Thermal.ActualU1AdmittedPolarityU01
noncomputable section
open scoped Matrix Matrix.L2OpNorm
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1BlockShiftU01 ActualU1AdjointChordU01
open ActualU1WilsonGapAlgebraU01 ActualU1MatrixSpectralU01 ActualU1PolarityConvergenceU01

theorem shift_commutator_admitted {n:Shape} (β:ℝ) (U:Config n)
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

theorem actual_wilson_hermitian {n:Shape} (U:Config n) :
    (wilsonH U).IsHermitian := by
  rw [←actual_H_literal U]
  exact (actualWilsonFrame U).H_star

theorem actual_slack_admitted {n:Shape} (β:ℝ) (U:Config n)
    (h:gaugeDensity β U≠0) : ‖slack (wilsonH U)‖≤1023/1024 := by
  let W := actualWilsonFrame U
  have hE := W.H_square_error (e:=1/40) (fun i j hij=>shift_commutator_admitted β U h i j hij)
  change ‖W.H^2-1-W.gramSum‖≤30*(1/40:ℝ) at hE
  let E := W.H^2-1-W.gramSum
  have he : W.H^2=1+W.gramSum+E := by dsimp [E]; abel
  have hEn : ‖E‖≤3/4 := by dsimp [E]; linarith
  rw [←actual_H_literal U]
  exact slack_norm_from_gram W.H W.gramSum E W.gramSum_psd W.gramSum_norm hEn he

theorem actual_series_summable {n:Shape} (β:ℝ) (U:Config n)
    (h:gaugeDensity β U≠0) :
      Summable (fun k:ℕ => (signCoeff k:ℂ) • (slack (wilsonH U))^k) :=
  polarity_series_summable _ (actual_slack_admitted β U h)

end
end Thermal.ActualU1AdmittedPolarityU01
end
