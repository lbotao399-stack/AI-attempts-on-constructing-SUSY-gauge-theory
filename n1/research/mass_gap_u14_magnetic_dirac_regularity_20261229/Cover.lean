import Regularity.Geometry

/-!
# A finite cover by translates of the half-open cell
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


def translates : Finset Shift := Fintype.piFinset fun _ => Icc (-7:ℤ) 7

theorem block_mem (x : Vec) (h : x ∈ coverBall) :
    (fun i => -⌊x i⌋) ∈ translates := by
  rw [coverBall,Metric.mem_closedBall,dist_zero_right] at h
  have r (i : Fin 4) : (-7:ℤ) ≤ ⌊x i⌋ ∧ ⌊x i⌋ ≤ (7:ℤ) := by
    have t := (norm_le_pi_norm x i).trans h
    rw [Real.norm_eq_abs,abs_le] at t
    constructor
    · apply Int.le_floor.mpr
      exact_mod_cast t.1
    exact_mod_cast (Int.floor_le (x i)).trans t.2
  rw [translates,Fintype.mem_piFinset]
  intro i
  rw [mem_Icc]
  have s := r i
  omega

def density (u : Vec → Fiber) (x : Vec) : ℝ := ‖u x‖^2

variable {u : Vec → Fiber}

theorem Test.density_period (p : Test u) (k : Shift) (x : Vec) :
    density u (shiftVec k x) = density u x := by
  refine lattice_period (f:=density u) ?_ k x
  intro y i
  rw [density,density,p.seam,LinearIsometry.norm_map]

def portion (A : Set Vec) (u : Vec → Fiber) : Vec → ℝ := A.indicator (density u)

theorem portion_nonneg (A : Set Vec) (u : Vec → Fiber) (x : Vec) :
    0 ≤ portion A u x :=
  Set.indicator_nonneg (fun z _ => sq_nonneg ‖u z‖) x

theorem cover_sum (p : Test u) (x : Vec) :
    portion coverBall u x ≤ ∑ k ∈ translates, portion unitCell u (shiftVec k x) := by
  by_cases b : x ∈ coverBall
  · refine le_trans ?_ (single_le_sum (fun i _ => portion_nonneg unitCell u (shiftVec i x))
      (block_mem x b))
    rw [portion,Set.indicator_of_mem b,portion,Set.indicator_of_mem (floor_cell x),p.density_period]
  rw [portion,Set.indicator_of_not_mem b]
  exact sum_nonneg fun k _ => portion_nonneg _ _ _

#print axioms XuGap.MagneticGrid.Regularity.translates
#print axioms XuGap.MagneticGrid.Regularity.block_mem
#print axioms XuGap.MagneticGrid.Regularity.density
#print axioms XuGap.MagneticGrid.Regularity.Test.density_period
#print axioms XuGap.MagneticGrid.Regularity.portion
#print axioms XuGap.MagneticGrid.Regularity.portion_nonneg
#print axioms XuGap.MagneticGrid.Regularity.cover_sum

end XuGap.MagneticGrid.Regularity
