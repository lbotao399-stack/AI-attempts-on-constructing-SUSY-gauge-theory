import B7ActualOldOriginalPfPairDerivative432
import B7ActualOldOriginalAPMasslessContactZero432
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Original A/P affine mass Pfaffians and their first coefficient. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeDag.Exchange
open LatticeGap Recon.Flux
open scoped Matrix
variable {n:ℕ}[NeZero n]

def oldMassVacComplex (D:Op n)(t:ℂ):ℂ:=
  pfaffianOrdered (slotCount n) (orderedMatrix ((charge:Op n)*D)+t • orderedMatrix (charge*(1-D)))

def oldMassVacSlope (D:Op n):ℂ:=deriv (oldMassVacComplex D) 0

theorem actual_pf_affine_hasDeriv (N:ℕ)(h:∃r:ℕ,N=r*2)
    (A B:OMat N):
    ∃d,HasDerivAt (fun t:ℂ=>pfaffianOrdered N (A+t • B)) d 0:=by
  obtain ⟨r,rfl⟩:=h
  exact ⟨_,actual_pf_derivative_pairs r A B⟩

theorem oldMassVac_hasDeriv (D:Op n):
    HasDerivAt (oldMassVacComplex D) (oldMassVacSlope D) 0:=by
  obtain ⟨d,hd⟩:=actual_pf_affine_hasDeriv (slotCount n)
    ⟨6*n^4,by rw [slotCount_eq];ring⟩
    (orderedMatrix ((charge:Op n)*D)) (orderedMatrix (charge*(1-D)))
  have hh:HasDerivAt (oldMassVacComplex D) d 0:=hd
  unfold oldMassVacSlope
  rw [hh.deriv]
  exact hh

theorem oldMassVac_ordered_affine (D:Op n)(m:ℝ):
    orderedMatrix ((charge:Op n)*((m:ℂ) • 1+((1-m:ℝ):ℂ) • D))=
      orderedMatrix (charge*D)+(m:ℂ) • orderedMatrix (charge*(1-D)):=by
  have he:(charge:Op n)*((m:ℂ) • 1+((1-m:ℝ):ℂ) • D)=
      charge*D+(m:ℂ) • (charge*(1-D)):=by
    rw [Complex.ofReal_sub,Complex.ofReal_one]
    simp only [mul_add,mul_smul_comm,mul_sub,mul_one]
    module
  rw [he]
  rfl

theorem oldMassVac_actual_A (U:Config n)(m:ℝ):
    oldMassVacComplex (overlap U) (m:ℂ)=vacuum U m:=by
  unfold oldMassVacComplex vacuum majoranaMatrix massive
  rw [oldMassVac_ordered_affine]

theorem oldMassVac_actual_P (U:Config n)(m:ℝ):
    oldMassVacComplex (Magnetic.overlap U) (m:ℂ)=Magnetic.berezin U m 1:=by
  rw [actual_P_empty_eq_vac]
  unfold oldMassVacComplex vac Magnetic.majorana Magnetic.massive
  rw [oldMassVac_ordered_affine]
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.oldMassVac_hasDeriv
#print axioms B7ActualOldOriginalObsGauge.oldMassVac_actual_A
#print axioms B7ActualOldOriginalObsGauge.oldMassVac_actual_P
