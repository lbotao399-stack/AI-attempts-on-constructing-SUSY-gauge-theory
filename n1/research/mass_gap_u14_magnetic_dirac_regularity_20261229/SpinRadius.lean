import Regularity.TrialClifford
import Regularity.TrialLeibniz

/-!
# The Euclidean Dirac and radial Clifford anticommutator in four dimensions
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


theorem spin_reorder (i j : Fin 4) (A B : Operator) (h : Commute (spinOp j) A) :
    spinOp i * A * (spinOp j * B) = (spinOp i * spinOp j) * (A * B) := by
  rw [mul_assoc,←mul_assoc A,h.symm.eq,mul_assoc,mul_assoc]

theorem spin_exchange (a : Vec) (i j : Fin 4) :
    spinOp i * gradOp i * (spinOp j * xOp a j) +
      spinOp j * xOp a j * (spinOp i * gradOp i) =
      if i=j then xOp a i * gradOp i + xOp a i * gradOp i + 1 else 0 := by
  rw [spin_reorder i j _ _ (spin_grad j i),spin_reorder j i _ _ (spin_coord a i j),
    dx,mul_add,add_right_comm,←add_mul,spin_rel]
  by_cases h : i = j
  · subst j
    simp only [if_true,spin_square,one_mul,mul_one,add_mul]
  simp only [if_neg h,zero_mul,mul_zero,add_zero]

theorem dirac_radial (a : Vec) :
    flatOp * radialOp a + radialOp a * flatOp = shiftEuler a + shiftEuler a := by
  have r : flatOp * radialOp a + radialOp a * flatOp =
      ∑ i, (xOp a i * gradOp i + xOp a i * gradOp i + 1) := by
    unfold flatOp
    rw [sum_mul,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [radialOp,mul_sum,sum_mul,←sum_add_distrib]
    simp only [spin_exchange,sum_ite_eq,mem_univ,if_true]
  rw [r,shiftEuler,eulerOp,sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin]
  abel

theorem radial_diagonal (a : Vec) (i j : Fin 4) :
    spinOp i * xOp a i * (spinOp j * xOp a j) +
    spinOp j * xOp a j * (spinOp i * xOp a i) =
      if i = j then xOp a i * xOp a i + xOp a i * xOp a i else 0 := by
  have h : Commute (xOp a j) (xOp a i) := times_times _ _
  rw [spin_reorder i j _ _ (spin_coord a j i),spin_reorder j i _ _ (spin_coord a i j),
    h.eq,←add_mul,spin_rel]
  by_cases g : i = j
  · subst j
    simp only [if_true,add_mul,one_mul]
  simp only [if_neg g,zero_mul]

theorem radial_square (a : Vec) : radialOp a * radialOp a = ∑ i, xOp a i * xOp a i := by
  have t : radialOp a * radialOp a + radialOp a * radialOp a =
      (∑ i, xOp a i * xOp a i) + ∑ i, xOp a i * xOp a i := by
    unfold radialOp
    conv_lhs =>
      lhs
      rw [sum_mul]
    conv_lhs =>
      rhs
      rw [mul_sum]
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,sum_mul,←sum_add_distrib]
    simp only [radial_diagonal,sum_ite_eq,mem_univ,if_true]
  have u : (2:ℝ) • (radialOp a * radialOp a) = (2:ℝ) • (∑ i, xOp a i * xOp a i) := by
    simpa only [two_smul] using t
  exact (smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0)) u

#print axioms XuGap.MagneticGrid.Regularity.spin_reorder
#print axioms XuGap.MagneticGrid.Regularity.spin_exchange
#print axioms XuGap.MagneticGrid.Regularity.dirac_radial
#print axioms XuGap.MagneticGrid.Regularity.radial_diagonal
#print axioms XuGap.MagneticGrid.Regularity.radial_square

end XuGap.MagneticGrid.Regularity
