import Regularity.ScaleGain
import Regularity.ScaleInside
import Regularity.Annulus

/-!
# Integrable terms of the scaled Carleman inequality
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


variable {a x : Vec} {z C L K ε : ℝ} {N : ℕ} {u : Vec → Fiber}

def sampleWeight (a : Vec) (z : ℝ) (N : ℕ) := weight a (soft z) (anchor z) N

def weightedMass (a : Vec) (z : ℝ) (N : ℕ) (v : Trial) (x : Vec) :=
  ‖sampleWeight a z N x • (cut a z v).val x‖^2

def force (a : Vec) (z : ℝ) (N : ℕ) (v : Trial) (x : Vec) :=
  ‖sampleWeight a z N x • (imageD a (cut a z v)).val x‖^2

def gainTerm (a : Vec) (z : ℝ) (N : ℕ) (v : Trial) (x : Vec) :=
  (N:ℝ) * (gainFn a (soft z) x * weightedMass a z N v x)

def boundaryTerm (a : Vec) (z : ℝ) (N : ℕ) (v : Trial) (x : Vec) :=
  2 * (sampleWeight a z N x)^2 * (costSlope z (radSq a x))^2 * ‖v.val x‖^2

theorem sample_pos (a x : Vec) (z : ℝ) (N : ℕ) : 0 < sampleWeight a z N x :=
  Real.exp_pos _

theorem force_integrable (p : 0 < z) (a : Vec) (N : ℕ) (v : Trial) :
    Integrable (force a z N v) volume :=
  integrable_self (timesOp _ (weight_smooth a (soft_pos p) (anchor z) N)
    (imageD a (cut a z v)))

theorem gain_integrable (p : 0 < z) (a : Vec) (N : ℕ) (v : Trial) :
    Integrable (gainTerm a z N v) volume := by
  let w := timesOp _ (weight_smooth a (soft_pos p) (anchor z) N) (cut a z v)
  refine ((integrable_inner w (timesOp _ (gain_smooth a (soft_pos p)) w)).const_mul
    (N:ℝ)).congr ?_
  filter_upwards with x
  change (N:ℝ) * ⟪w.val x,gainFn a (soft z) x • w.val x⟫_ℝ =
    (N:ℝ) * (gainFn a (soft z) x * ‖w.val x‖^2)
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq]

theorem scaled_carleman (p : 0 < z) (a : Vec) (N : ℕ) (v : Trial) :
    (∫ x, gainTerm a z N v x) ≤ ∫ x, force a z N v x := by
  unfold gainTerm
  rw [integral_const_mul]
  have h := carleman a (soft_pos p) (anchor z) N (cut a z v)
  simp only [force,sampleWeight,image_eq]
  exact h

#print axioms XuGap.MagneticGrid.Regularity.sampleWeight
#print axioms XuGap.MagneticGrid.Regularity.weightedMass
#print axioms XuGap.MagneticGrid.Regularity.force
#print axioms XuGap.MagneticGrid.Regularity.gainTerm
#print axioms XuGap.MagneticGrid.Regularity.boundaryTerm
#print axioms XuGap.MagneticGrid.Regularity.sample_pos
#print axioms XuGap.MagneticGrid.Regularity.force_integrable
#print axioms XuGap.MagneticGrid.Regularity.gain_integrable
#print axioms XuGap.MagneticGrid.Regularity.scaled_carleman

end XuGap.MagneticGrid.Regularity
