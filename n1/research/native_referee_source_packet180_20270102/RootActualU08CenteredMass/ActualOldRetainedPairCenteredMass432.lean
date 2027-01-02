import ActualOldRetainedPairMassJet432
import B7ActualOldOriginalAPTwoWordWick432
import B7ActualOldOriginalAPLocalWick432
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The actual original unscaled centered reading is the contact-subtracted
ordered fieldWord divided by its explicit (1-m) factor. The derivative at
the massless endpoint uses undivided finite coefficients, never an inverse
at zero. -/
noncomputable section
set_option maxHeartbeats 500000
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2SpinReality
open XuGap.ActualU2VacuumSign XuGap.ActualU2AdmittedSkew
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def oldRetainedPairContact432 (f g:Slot n→ℂ):ℂ:=f⬝ᵥ((-(charge:Op n))*ᵥg)

def oldRetainedPairCentered432 (U:Config n)(f g:Slot n→ℂ)(σ t:ℂ):ℂ :=
  σ*(actualOldRawRetainedPairMass432 U f g t-
    oldRetainedPairContact432 f g*oldMassVacComplex (overlap U) t)/(1-t)

theorem massive_centered_factor432 (U:Config n)(m:ℝ)(h:IsUnit (massive U m)):
    (massive U m)⁻¹-1=((1-m:ℝ):ℂ) • ((1-overlap U)*(massive U m)⁻¹):=by
  let R:Op n:=(massive U m)⁻¹
  have hv:massive U m*R=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)
  have hc:massive U m=1-((1-m:ℝ):ℂ) • (1-overlap U):=by
    unfold massive
    rw [Complex.ofReal_sub,Complex.ofReal_one]
    module
  calc
    R-1=R-massive U m*R:=by rw [hv]
    _=((1-m:ℝ):ℂ) • ((1-overlap U)*R):=by rw [hc,sub_mul,one_mul,smul_mul_assoc,sub_sub_cancel]

theorem actualOldRetainedPairCenteredMass432 (U:Config n)(f g:Slot n→ℂ)(σ:ℂ)
    (β m:ℝ)(hA:gaugeDensity β U≠0)(hm:0<m)(hm1:m<1):
    oldRetainedPairCentered432 U f g σ (m:ℂ)=
      σ*(f⬝ᵥ(((1-overlap U)*(massive U m)⁻¹*(-(charge:Op n)))*ᵥg))*vacuum U m:=by
  have hu:=actual_A_majorana_isUnit β m U hA hm hm1.le
  have hs:=actual_majorana_skew β U hA m
  have hR: IsUnit (massive U m):=(actual_A_massive_inverse β m U hA hm hm1.le).1
  have hWord:fieldWord U m 2 ![g,f]=(f⬝ᵥ((majoranaMatrix U m)⁻¹*ᵥg))*vacuum U m:=by
    unfold fieldWord vacuum
    exact actual_ordered_fieldWord_two _ hs hu g f
  have hInv:(majoranaMatrix U m)⁻¹=(massive U m)⁻¹*(-(charge:Op n)):=by
    unfold majoranaMatrix
    rw [Matrix.mul_inv_rev,actual_charge_inv_transpose,charge_transpose]
  have hfactor:=massive_centered_factor432 U m hR
  have hsub:
      f⬝ᵥ((majoranaMatrix U m)⁻¹*ᵥg)-oldRetainedPairContact432 f g=
        ((1-m:ℝ):ℂ)*(f⬝ᵥ(((1-overlap U)*(massive U m)⁻¹*(-(charge:Op n)))*ᵥg)):=by
    rw [hInv,oldRetainedPairContact432,←dotProduct_sub,←Matrix.sub_mulVec]
    have he:(massive U m)⁻¹*(-(charge:Op n))-(-charge)=
        (((1-m:ℝ):ℂ) • ((1-overlap U)*(massive U m)⁻¹))*(-charge):=by
      rw [←hfactor,sub_mul,one_mul]
    rw [he,smul_mul_assoc,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  unfold oldRetainedPairCentered432
  rw [actualOldRawRetainedPairMassReal432,oldMassVac_actual_A,hWord,←sub_mul,hsub,Complex.ofReal_sub,Complex.ofReal_one]
  have hn:(1:ℂ)-(m:ℂ)≠0:=by
    intro h; have he:(1:ℝ)=m:=by exact_mod_cast sub_eq_zero.mp h
    linarith
  field_simp

theorem actualOldRetainedPairCenteredDerivative432 (U:Config n)(f g:Slot n→ℂ)(σ:ℂ)
    (hzero:actualOldRawRetainedPairMass432 U f g 0=
      oldRetainedPairContact432 f g*oldMassVacComplex (overlap U) 0):
    HasDerivAt (oldRetainedPairCentered432 U f g σ)
      (σ*(deriv (actualOldRawRetainedPairMass432 U f g) 0-
        oldRetainedPairContact432 f g*oldMassVacSlope (overlap U))) 0:=by
  have hraw:HasDerivAt (actualOldRawRetainedPairMass432 U f g)
      (deriv (actualOldRawRetainedPairMass432 U f g) 0) 0:=by
    have h:=actualOldRawRetainedPairMassDerivative432 U f g
    rw [h.deriv]
    exact h
  have hVac:=oldMassVac_hasDeriv (overlap U)
  have hnum: HasDerivAt (fun t:ℂ=>σ*(actualOldRawRetainedPairMass432 U f g t-
      oldRetainedPairContact432 f g*oldMassVacComplex (overlap U) t))
      (σ*(deriv (actualOldRawRetainedPairMass432 U f g) 0-
        oldRetainedPairContact432 f g*oldMassVacSlope (overlap U))) 0:=
    (hraw.sub (hVac.const_mul _)).const_mul _
  have hden:HasDerivAt (fun t:ℂ=>1-t) (-1) 0:=by simpa using (hasDerivAt_id (0:ℂ)).const_sub (1:ℂ)
  unfold oldRetainedPairCentered432
  have hh:=hnum.fun_div hden (by norm_num)
  simpa [hzero] using hh
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.massive_centered_factor432
#print axioms B7ActualOldOriginalObsGauge.actualOldRetainedPairCenteredMass432
#print axioms B7ActualOldOriginalObsGauge.actualOldRetainedPairCenteredDerivative432
