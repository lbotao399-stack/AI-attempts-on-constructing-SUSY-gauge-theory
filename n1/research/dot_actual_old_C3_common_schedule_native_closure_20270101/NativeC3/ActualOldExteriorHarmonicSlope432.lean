import ActualOldExteriorLinearWedge432
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Genuine real small momentum linearization of actual exp(i p)-1.
This is a real punctured path through p=0, not complex momentum positivity. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Filter Set
open scoped Topology BigOperators Matrix

def actualOldRealMomentumLine432 (n:Fin 4→ℝ)(t:ℝ):HistMomentum:=
  fun i=>((t*n i:ℝ):ℂ)

theorem actualOldHistQRealSlope432 (n:Fin 4→ℝ)(i:Fin 4):
    Tendsto (fun t:ℝ=>(t:ℂ)⁻¹*histQ (actualOldRealMomentumLine432 n t) i)
      (𝓝[≠] (0:ℝ)) (𝓝 (Complex.I*(n i:ℂ))) :=by
  have h0:HasDerivAt (fun z:ℂ=>Complex.I*(n i:ℂ)*z) (Complex.I*(n i:ℂ)) 0:=by
    simpa using (hasDerivAt_id (0:ℂ)).const_mul (Complex.I*(n i:ℂ))
  have h1:HasDerivAt (fun z:ℂ=>Complex.exp (Complex.I*(n i:ℂ)*z)-1) (Complex.I*(n i:ℂ)) 0:=by
    have hh:=((Complex.hasDerivAt_exp (Complex.I*(n i:ℂ)*(0:ℂ))).comp (0:ℂ) h0).sub_const (1:ℂ)
    simpa using hh
  have h2:HasDerivAt (fun t:ℝ=>Complex.exp (Complex.I*(n i:ℂ)*(t:ℂ))-1)
      (Complex.I*(n i:ℂ)) 0:=by
    exact h1.comp_ofReal (z:=0)
  have h:=h2.tendsto_slope_zero
  convert h using 1
  funext t
  simp [histQ,actualOldRealMomentumLine432,Complex.ofReal_mul,Complex.real_smul]
  ring
  simp

theorem actualOldExteriorRealSlopeEntry432 (r:ℕ)(n:Fin 4→ℝ)
    (I:HistFace (r+1))(J:HistFace r):
    Tendsto (fun t:ℝ=>(t:ℂ)⁻¹*histDnext r (actualOldRealMomentumLine432 n t) I J)
      (𝓝[≠] (0:ℝ))
      (𝓝 (actualOldExteriorLinearWedge432 r (fun i=>Complex.I*(n i:ℂ)) I J)):=by
  classical
  unfold histDnext actualOldExteriorLinearWedge432
  simp only [Finset.mul_sum]
  apply tendsto_finset_sum
  intro a _
  by_cases h:I.val.erase a=J.val
  · simp only [h,if_true]
    convert (tendsto_const_nhds.mul (actualOldHistQRealSlope432 n a)) using 1
    funext t
    ring
  · simp only [h,if_false,mul_zero]
    exact tendsto_const_nhds

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldHistQRealSlope432
#print axioms Step17Source.Occupied.HardTwo.actualOldExteriorRealSlopeEntry432
