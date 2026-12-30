import Regularity.Adjoints
import Regularity.SpinRadius
import Regularity.EulerAlgebra

/-!
# Radial skew symmetry and angular symmetry for the Euclidean Dirac operator
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset


theorem flat_skew (u v : Trial) : form (flatOp u) v = -form u (flatOp v) := by
  have t (i : Fin 4) : form (spinOp i (gradOp i u)) v = -form u (spinOp i (gradOp i v)) := by
    have h := grad_skew i u (spinOp i v)
    have b : spinOp i (gradOp i v) = gradOp i (spinOp i v) :=
      DFunLike.congr_fun (spin_grad i i).eq v
    rw [spin_symmetric,b,h,neg_neg]
  simp only [flatOp,LinearMap.sum_apply,Module.End.mul_apply,map_sum,t,sum_neg_distrib]

theorem radial_symmetric (a : Vec) (u v : Trial) :
    form (radialOp a u) v = form u (radialOp a v) := by
  have t (i : Fin 4) : form (spinOp i (xOp a i u)) v = form u (spinOp i (xOp a i v)) := by
    have h : spinOp i (xOp a i v) = xOp a i (spinOp i v) :=
      DFunLike.congr_fun (spin_coord a i i).eq v
    rw [spin_symmetric,coord_symmetric,h]
  simp only [radialOp,LinearMap.sum_apply,Module.End.mul_apply,map_sum,t]

theorem shift_skew (a : Vec) (u v : Trial) :
    form (shiftEuler a u) v = - form u (shiftEuler a v) := by
  have t (i : Fin 4) : form (xOp a i (gradOp i u)) v =
      -form u (xOp a i (gradOp i v)) - form u v := by
    have h := grad_skew i u (xOp a i v)
    have b : gradOp i (xOp a i v) = xOp a i (gradOp i v) + v := by
      have r := dx a i i
      rw [if_pos rfl] at r
      exact DFunLike.congr_fun r v
    rw [b,map_add] at h
    rw [coord_symmetric]
    linarith
  simp only [shiftEuler,eulerOp,LinearMap.add_apply,Module.End.one_apply,
    LinearMap.sum_apply,Module.End.mul_apply,map_sum,map_add,t,sum_sub_distrib,
    sum_neg_distrib,sum_const,card_univ,Fintype.card_fin]
  abel

theorem angular_symm (a : Vec) (u v : Trial) :
    form (angular a u) v = form u (angular a v) := by
  have t : flatOp (radialOp a v) + radialOp a (flatOp v) = shiftEuler a v + shiftEuler a v :=
    DFunLike.congr_fun (dirac_radial a) v
  have h := congrArg (form u) t
  simp only [map_add] at h
  simp only [angular,LinearMap.sub_apply,Module.End.mul_apply,map_sub,radial_symmetric,
    flat_skew,shift_skew]
  linarith

theorem no_cross_term (a : Vec) (w : Trial) :
    form (shiftEuler a w) (angular a w) = 0 := by
  have h : shiftEuler a (angular a w) = angular a (shiftEuler a w) :=
    DFunLike.congr_fun (angular_commutes a).eq w
  have t := shift_skew a w (angular a w)
  rw [h,←angular_symm a w (shiftEuler a w),form_symm (angular a w)] at t
  linarith

#print axioms XuGap.MagneticGrid.Regularity.flat_skew
#print axioms XuGap.MagneticGrid.Regularity.radial_symmetric
#print axioms XuGap.MagneticGrid.Regularity.shift_skew
#print axioms XuGap.MagneticGrid.Regularity.angular_symm
#print axioms XuGap.MagneticGrid.Regularity.no_cross_term

end XuGap.MagneticGrid.Regularity
