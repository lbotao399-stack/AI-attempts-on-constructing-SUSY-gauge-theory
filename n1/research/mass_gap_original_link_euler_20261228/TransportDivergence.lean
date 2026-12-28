import XuGap.MovingClover
import XuGap.LinkIntegration

/-!
# Zero divergence at the transported endpoint

The a-th row of Ad(U) is invariant under the entire a-th left
subgroup. Its contribution to the Haar divergence vanishes
separately, before summing over the three generators.
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

open ActualU1GaugeAdmissionU01

theorem axis_commute (a : Fin 3) (t : ℝ) :
    colorBasis a * fundamental (colorArc a t) =
      fundamental (colorArc a t) * colorBasis a := by
  rw [colorArc_matrix]
  simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]

theorem axis_invariance (a b : Fin 3) (t : ℝ) (u : SU2) :
    ActualFiniteSU2OverlapU01.adjColor (colorArc a t * u) a b =
      ActualFiniteSU2OverlapU01.adjColor u a b := by
  unfold ActualFiniteSU2OverlapU01.adjColor traceReal
  rw [fund_mul,Matrix.star_mul,← mul_assoc (colorBasis a),axis_commute]
  let R := fundamental (colorArc a t)
  let W := colorBasis a * fundamental u * colorBasis b * star (fundamental u)
  have he : trace (R * W * star R) = trace W := by
    dsimp only [R]
    rw [trace_mul_comm,← mul_assoc,fund_unitaryL,one_mul]
  simp only [W,R,mul_assoc] at he
  simp only [mul_assoc,he]

variable {n : ℕ}

theorem oneLink_adjoint_fixed (l : Link n) (a b : Fin 3) (t : ℝ) (U : Config n) :
    ActualFiniteSU2OverlapU01.adjColor (oneLinkPath l a (t,U) l) a b =
    ActualFiniteSU2OverlapU01.adjColor (U l) a b := by
  simp only [oneLinkPath,Pi.mul_apply,arcMultiplier,ite_true,axis_invariance]

theorem linkAction_stationary (l : Link n) (a : Fin 3) (f : Config n → ℂ)
    (U : Config n) (h : ∀ t, f (oneLinkPath l a (t,U)) = f U) :
    linkAction l a f U = 0 := by
  unfold linkAction pathSpeed
  simp only [h,deriv_const]

end XuGap

#print axioms XuGap.axis_commute
#print axioms XuGap.axis_invariance
#print axioms XuGap.oneLink_adjoint_fixed
#print axioms XuGap.linkAction_stationary
