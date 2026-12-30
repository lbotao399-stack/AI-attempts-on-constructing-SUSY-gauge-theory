import Regularity.TrialClifford
import Regularity.TrialLeibniz

/-!
# The angular operator commutes with radial dilations on the common core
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


theorem euler_spin (a : Vec) (j : Fin 4) : Commute (eulerOp a) (spinOp j) := by
  apply Commute.sum_left
  intro i _
  exact ((spin_coord a j i).mul_right (spin_grad j i)).symm

theorem euler_coord (a : Vec) (j : Fin 4) :
    eulerOp a * xOp a j = xOp a j * eulerOp a + xOp a j := by
  have h (i : Fin 4) : xOp a i * gradOp i * xOp a j =
      xOp a j * (xOp a i * gradOp i) + if i=j then xOp a j else 0 := by
    have c : Commute (xOp a i) (xOp a j) := times_times _ _
    rw [mul_assoc,dx,mul_add,←mul_assoc,c.eq,mul_assoc]
    by_cases g : i=j
    · subst j
      rw [if_pos rfl,if_pos rfl,mul_one]
    rw [if_neg g,if_neg g,mul_zero]
  rw [eulerOp,sum_mul,mul_sum]
  simp only [h,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

theorem grad_euler (a : Vec) (j : Fin 4) :
    gradOp j * eulerOp a = eulerOp a * gradOp j + gradOp j := by
  have h (i : Fin 4) : gradOp j * (xOp a i * gradOp i) =
      xOp a i * gradOp i * gradOp j + if j=i then gradOp j else 0 := by
    rw [←mul_assoc,dx,add_mul,mul_assoc,(grad_grad j i).eq,←mul_assoc]
    by_cases g : j=i
    · subst j
      rw [if_pos rfl,if_pos rfl,one_mul]
    rw [if_neg g,if_neg g,zero_mul]
  rw [eulerOp,sum_mul,mul_sum]
  simp only [h,sum_add_distrib,sum_ite_eq,mem_univ,if_true]

theorem euler_radial (a : Vec) :
    eulerOp a * radialOp a = radialOp a * eulerOp a + radialOp a := by
  rw [radialOp,mul_sum,sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [←mul_assoc,(euler_spin a i).eq,mul_assoc,euler_coord,mul_add,←mul_assoc]

theorem flat_euler (a : Vec) :
    flatOp * eulerOp a = eulerOp a * flatOp + flatOp := by
  rw [flatOp,sum_mul,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc,grad_euler,mul_add,←mul_assoc (eulerOp a),(euler_spin a i).eq,mul_assoc]

theorem euler_product (a : Vec) : Commute (eulerOp a) (radialOp a * flatOp) := by
  show eulerOp a * (radialOp a * flatOp) = radialOp a * flatOp * eulerOp a
  rw [←mul_assoc,euler_radial,add_mul,mul_assoc,mul_assoc,flat_euler,mul_add]

theorem angular_commutes (a : Vec) : Commute (shiftEuler a) (angular a) := by
  have h : Commute (shiftEuler a) (radialOp a * flatOp) :=
    (euler_product a).add_left ((Commute.one_left _).add_left (Commute.one_left _))
  apply LinearMap.ext
  intro u
  simp only [angular,Module.End.mul_apply,LinearMap.sub_apply,map_sub]
  exact congrArg (fun z => z - shiftEuler a (shiftEuler a u)) (DFunLike.congr_fun h.eq u)

#print axioms XuGap.MagneticGrid.Regularity.euler_spin
#print axioms XuGap.MagneticGrid.Regularity.euler_coord
#print axioms XuGap.MagneticGrid.Regularity.grad_euler
#print axioms XuGap.MagneticGrid.Regularity.euler_radial
#print axioms XuGap.MagneticGrid.Regularity.flat_euler
#print axioms XuGap.MagneticGrid.Regularity.euler_product
#print axioms XuGap.MagneticGrid.Regularity.angular_commutes

end XuGap.MagneticGrid.Regularity
