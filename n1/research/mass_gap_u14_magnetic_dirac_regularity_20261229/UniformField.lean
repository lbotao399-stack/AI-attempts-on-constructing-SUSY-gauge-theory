import Regularity.JointConnection
import Regularity.Geometry
import Regularity.ImageNorm

/-!
# Uniform zeroth-order control before any mode selection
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

open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)


def boundedPotential (C : ℝ) : Prop := ∀ ε ∈ Set.Icc (-1:ℝ) 1, ∀ x ∈ coverBall,
    ∀ v : Fiber, ‖correction (ε,x) v‖^2 ≤ C * ‖v‖^2

theorem potential_bound : ∃ C : ℝ, 0 ≤ C ∧ boundedPotential C := by
  obtain ⟨C,h,b⟩ := homogeneous_bound correction correction_smul correction_cont
    ((isCompact_Icc (a:=(-1:ℝ)) (b:=1)).prod (isCompact_closedBall (0:Vec) 7))
  refine ⟨C^2,sq_nonneg _,fun ε t x u v => ?_⟩
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (b (ε,x) ⟨t,u⟩ v) _

variable {u : Vec → Fiber} {a x : Vec} {C ε : ℝ}

theorem flat_correction (p : Test u) (q : harmonic ε u) (x : Vec) :
    flatD u x = -correction (ε,x) (u x) := by
  apply eq_neg_of_add_eq_zero_left
  have t := congrFun ((harmonic_iff _ _).mp q) x
  simpa only [D,covariant_split p,map_add,sum_add_distrib,Pi.zero_apply,flatD,correction] using t

def trimmed (a : Vec) (p : Test u) : Trial := localize p a (by norm_num : (0:ℝ) < 6)

theorem trimmed_eq (p : Test u) (d : radSq a x ≤ 32) :
    (trimmed a p).val =ᶠ[𝓝 x] u :=
  localize_near p (by norm_num : (0:ℝ)<6) (in_region d)

theorem uniform_image (k : boundedPotential C) (b : a ∈ box) (t : ε ∈ Set.Icc (-1:ℝ) 1)
    (p : Test u) (q : harmonic ε u) (d : radSq a x ≤ 32) :
    ‖(imageD a (trimmed a p)).val x‖^2 ≤ C * radSq a x * ‖(trimmed a p).val x‖^2 := by
  have w := trimmed_eq p d
  have f : flatD (trimmed a p).val x = flatD u x := by rw [flatD,flatD,w.fderiv_eq]
  rw [image_norm,f,flat_correction p q,norm_neg,w.eq_of_nhds,mul_comm C,mul_assoc]
  exact mul_le_mul_of_nonneg_left (k ε t x (in_cover b d) _) (rad_nonneg _ _)

#print axioms XuGap.MagneticGrid.Regularity.boundedPotential
#print axioms XuGap.MagneticGrid.Regularity.potential_bound
#print axioms XuGap.MagneticGrid.Regularity.flat_correction
#print axioms XuGap.MagneticGrid.Regularity.trimmed
#print axioms XuGap.MagneticGrid.Regularity.trimmed_eq
#print axioms XuGap.MagneticGrid.Regularity.uniform_image

end XuGap.MagneticGrid.Regularity
