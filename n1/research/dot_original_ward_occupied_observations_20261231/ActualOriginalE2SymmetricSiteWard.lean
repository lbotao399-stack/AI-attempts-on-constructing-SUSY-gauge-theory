import ActualOriginalE2FieldOrderDerivative
import XuGap.WardAxes

/-! Actual OLD two-sided physical site strike. The backward
coefficient is invariant along the same left rotor, because
it transports that rotor's own axis. Thus the full moving
FIELD-order Ward identity on the original Haar law pays the
backward term without any omitted derivative of its adjoint
coefficient. No pointwise division or independent measure. -/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.Measured XuGap.OriginalMeasure.Occupied
open MeasureTheory Filter
open scoped BigOperators Matrix Topology Matrix.L2OpNorm
variable {n:ℕ}[NeZero n]

theorem actualOldRotorCommutesAxis (b:Fin 3)(t:ℝ):
    rotor b t * colorBasis b = colorBasis b * rotor b t := by
  simp only [rotor,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
    one_mul,mul_one]

/-- The exact physical backward coefficient is constant along
the FULL one-link rotor orbit, not merely zero derivative at
the initial U. In particular no summation cancellation or
weak support estimate is used. -/
theorem actualOldBackwardAdj_orbit (e:Link n)(a b:Fin 3)
    (U:Config n)(t:ℝ):
    adjColor (((colorRotation e b).flow.move t U) e)⁻¹ a b =
      adjColor (U e)⁻¹ a b := by
  have hmove : ((colorRotation e b).flow.move t U) e =
      colorCurve b t * U e := by
    simp [LinkRotation.flow,colorRotation,singleCurve,Pi.mul_apply]
  rw [hmove,mul_inv_rev,adjColor_eq_colorCoeff,adjColor_eq_colorCoeff,
    fund_mul,star_mul]
  have hc : fundamental (colorCurve b t)⁻¹ * colorBasis b =
      colorBasis b * fundamental (colorCurve b t)⁻¹ := by
    rw [fund_inv]
    change star (rotor b t) * colorBasis b =
      colorBasis b * star (rotor b t)
    rw [rotor_star]
    exact actualOldRotorCommutesAxis b (-t)
  congr 1
  calc
    _ = fundamental (U e)⁻¹ *
      (fundamental (colorCurve b t)⁻¹ * colorBasis b *
        star (fundamental (colorCurve b t)⁻¹)) *
      star (fundamental (U e)⁻¹) := by noncomm_ring
    _ = _ := by rw [hc,mul_assoc,fund_unitaryR,mul_one]

def actualOldBackwardAdj (e:Link n)(a b:Fin 3)(U:Config n):ℂ :=
  (adjColor (U e)⁻¹ a b:ℂ)

theorem actualOldBackwardAdj_derivative (e:Link n)(a b:Fin 3)(U:Config n):
    HasDerivAt (fun t=>actualOldBackwardAdj e a b ((colorRotation e b).flow.move t U))
      0 0 := by
  simpa only [actualOldBackwardAdj,actualOldBackwardAdj_orbit] using
    (hasDerivAt_const (0:ℝ) (actualOldBackwardAdj e a b U))

theorem actualOldBackwardAdj_along (e:Link n)(a b:Fin 3)(U:Config n):
    Along (colorRotation e b).flow (actualOldBackwardAdj e a b) U := by
  apply along_of_field (d:=fun _=>0)
  · have he : ∀V:Config n,actualOldBackwardAdj e a b V =
        (adjColor (V e) b a:ℂ) := by
      intro V
      have h:=congrArg (fun A:Mat3=>A a b) (adjoint_inverse (V e))
      simpa [actualOldBackwardAdj,adMatrix,Matrix.star_apply] using h
    simp_rw [he]
    exact ((along_color (colorRotation e b) U e b a).toComplex).1
  · exact continuousAt_const
  · exact Eventually.of_forall (actualOldBackwardAdj_derivative e a b)

theorem actualOldBackwardAdj_ward (e:Link n)(a b:Fin 3)(β:ℝ)
    (x dx:Config n→Bra (Slot n))(h:Carried (colorRotation e b) x dx):
    (∫U:Config n,actualOldBackwardAdj e a b U*
      actualOldFieldCarriedResponse (colorRotation e b) β x dx U ∂linkMeasure n)=0 := by
  have ha : ∀U:Config n, Along (colorRotation e b).flow
      (fun V=>actualOldBackwardAdj e a b V*actualOldFieldValue β V (x V)) U :=
    fun U=>(actualOldBackwardAdj_along e a b U).times
      (actualOldFieldCarried_along _ β x dx h U)
  have he : velocity (colorRotation e b).flow
      (fun V=>actualOldBackwardAdj e a b V*actualOldFieldValue β V (x V)) =
      (fun V=>actualOldBackwardAdj e a b V*
        actualOldFieldCarriedResponse (colorRotation e b) β x dx V) := by
    funext U
    have hd:=(actualOldBackwardAdj_derivative e a b U).mul
      (actualOldFieldCarried_derivative _ β x dx h U)
    simpa only [velocity,zero_mul,zero_add,LinkFlow.zero] using hd.deriv
  rw [←he]
  exact along_haar _ ha

/-- Full physical site derivative with moving marked follower
on each actual rotor. The three backward derivative maps
are evaluated in the one COMMON physical test family x.
The '-1/2' converts native iPauli into physical -iPauli/2
both forward and backward. -/
def actualOldSymmetricFieldResponse (β:ℝ)(x:Config n→Bra (Slot n))
    (df:Config n→Bra (Slot n))(db:Fin 3→Config n→Bra (Slot n))
    (p:Site n)(ν:Fin 4)(a:Fin 3)(U:Config n):ℂ :=
  (-1/2:ℂ)*(actualOldFieldCarriedResponse (colorRotation (p,ν) a) β x df U +
    ∑b:Fin 3,actualOldBackwardAdj (retreat p ν,ν) a b U *
      actualOldFieldCarriedResponse (colorRotation (retreat p ν,ν) b) β x (db b) U)

theorem actualOldSymmetricFieldResponse_ward (β:ℝ)(x:Config n→Bra (Slot n))
    (df:Config n→Bra (Slot n))(db:Fin 3→Config n→Bra (Slot n))
    (p:Site n)(ν:Fin 4)(a:Fin 3)
    (hf:Carried (colorRotation (p,ν) a) x df)
    (hb:∀b,Carried (colorRotation (retreat p ν,ν) b) x (db b)):
    (∫U:Config n,actualOldSymmetricFieldResponse β x df db p ν a U ∂linkMeasure n)=0 := by
  letI := links_probability n
  have hfC : Continuous (actualOldFieldCarriedResponse (colorRotation (p,ν) a) β x df) := by
    have he:actualOldFieldCarriedResponse (colorRotation (p,ν) a) β x df =
        velocity (colorRotation (p,ν) a).flow (fun U=>actualOldFieldValue β U (x U)) :=
      funext fun U=>(actualOldFieldCarried_derivative _ β x df hf U).deriv.symm
    rw [he]
    exact continuous_iff_continuousAt.mpr fun U=>(actualOldFieldCarried_along _ β x df hf U).2.1
  have hbC : ∀b:Fin 3,Continuous (fun U:Config n=>
      actualOldBackwardAdj (retreat p ν,ν) a b U *
      actualOldFieldCarriedResponse (colorRotation (retreat p ν,ν) b) β x (db b) U) := by
    intro b
    apply Continuous.mul
    · exact continuous_iff_continuousAt.mpr fun U=>(actualOldBackwardAdj_along _ _ _ U).1
    · have he:actualOldFieldCarriedResponse (colorRotation (retreat p ν,ν) b) β x (db b) =
          velocity (colorRotation (retreat p ν,ν) b).flow (fun U=>actualOldFieldValue β U (x U)) :=
        funext fun U=>(actualOldFieldCarried_derivative _ β x (db b) (hb b) U).deriv.symm
      rw [he]
      exact continuous_iff_continuousAt.mpr fun U=>(actualOldFieldCarried_along _ β x (db b) (hb b) U).2.1
  have hi := hfC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj:∀b:Fin 3,Integrable (fun U:Config n=>
      actualOldBackwardAdj (retreat p ν,ν) a b U *
      actualOldFieldCarriedResponse (colorRotation (retreat p ν,ν) b) β x (db b) U)
      (linkMeasure n) := fun b=>(hbC b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold actualOldSymmetricFieldResponse
  rw [integral_const_mul,integral_add hi (integrable_finset_sum _ (fun i _=>hj i)),
    actualOldFieldCarried_ward _ β x df hf,integral_finset_sum _ (fun i _=>hj i)]
  simp_rw [actualOldBackwardAdj_ward _ a _ β x (db _) (hb _)]
  simp

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldSymmetricFieldResponse_ward
