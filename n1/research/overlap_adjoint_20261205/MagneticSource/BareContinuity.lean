import BareOccupation

/-!
# Continuity of the finite wedge and its measured entries
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}

theorem continuous_insert {E : Type} [TopologicalSpace E] {v : E → Fields n} {f : E → State n}
    (a : Continuous v) (b : Continuous f) :
    Continuous (fun z => insertField (v z) (f z)) := by
  let R : Fields n →ₗ[ℂ] State n →ₗ[ℂ] State n :=
    { toFun := insertField
      map_add' := fun u w => LinearMap.ext (insert_add u w)
      map_smul' := fun c w => LinearMap.ext (insert_scale c w) }
  let T : Fields n →ₗ[ℂ] State n →L[ℂ] State n :=
    (LinearMap.toContinuousLinearMap : (State n →ₗ[ℂ] State n) ≃ₗ[ℂ]
      (State n →L[ℂ] State n)).toLinearMap.comp R
  exact (T.continuous_of_finiteDimensional.comp a).clm_apply b

theorem continuous_filled (m : ℕ) :
    Continuous (fun v : Fin m → Fields n => filled (List.ofFn v)) := by
  induction m with
  | zero =>
    simp only [List.ofFn_zero]
    exact continuous_const
  | succ m ih =>
    simp only [List.ofFn_succ,filled]
    exact continuous_insert (continuous_apply _) (ih.comp (continuous_pi fun i => continuous_apply _))

theorem continuous_pair (i : RootColor n) : Continuous (plusPair i) :=
  continuous_insert continuous_const (continuous_insert continuous_const continuous_id)

theorem continuous_marked (u : State n) (f g : Site n → ℝ) (c : ℝ) :
    Continuous (fun v => barePair u v f g c) := by
  simp only [barePair,double_mass]
  refine continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_)
  exact continuous_const.mul (continuous_const.inner ((continuous_pair i).comp (continuous_pair j)))

theorem continuous_partner (n : ℕ) : Continuous (gridJ physicalJ : Fields n → Fields n) := by
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro v w
  rw [dist_eq_norm,dist_eq_norm,←field_sub,fieldJ_norm]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.continuous_insert
#print axioms XuGap.MagneticGrid.continuous_filled
#print axioms XuGap.MagneticGrid.continuous_pair
#print axioms XuGap.MagneticGrid.continuous_marked
#print axioms XuGap.MagneticGrid.continuous_partner
