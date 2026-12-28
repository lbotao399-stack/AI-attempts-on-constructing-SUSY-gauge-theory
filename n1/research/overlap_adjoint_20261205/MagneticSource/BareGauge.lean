import BareSquare

/-!
# The product Haar law with the original collar on every increasing plane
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
set_option synthInstance.maxHeartbeats 180000
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Mat2 fundamental colorBasis traceReal collar
  cutoffBump gaugeHaar linkMeasure plaquetteWeight)
open XuGap.NativePTransitions947 (Mat U gamma)
open XuGap.NativePSU2947 (SU SU_mul SU_inv gamma_SU)
open XuGap.ActualU1GaugeAdmissionU01 (fundamental_trace_le)
variable [NeZero n]

def planeWeight (β : ℝ) (A : Config n) (x : Site n) (i j : Fin 4) :=
  if i < j then plaquetteWeight β (coverSquare A x i j:Mat) else 1

def twistedGauge (β : ℝ) (A : Config n) :=
  ∏ x : Site n, ∏ i : Fin 4, ∏ j : Fin 4, planeWeight β A x i j

theorem measurable_twisted (β : ℝ) : Measurable (twistedGauge (n:=n) β) := by
  refine Finset.measurable_prod _ fun x _ => Finset.measurable_prod _ fun i _ =>
    Finset.measurable_prod _ fun j _ => ?_
  by_cases e : i<j
  · simp only [planeWeight,if_pos e]
    exact cover_meas _ _ _ _
  simp only [planeWeight,if_neg e]
  exact measurable_const

theorem gauge_positive (β : ℝ) (A : Config n) : 0 ≤ twistedGauge β A := by
  refine prod_nonneg fun x _ => prod_nonneg fun i _ => prod_nonneg fun j _ => ?_
  unfold planeWeight
  split
  · exact mul_nonneg (Real.exp_pos _).le (collar_unit _).1
  exact zero_le_one

theorem gauge_ceiling (β : ℝ) (p : 0 ≤ β) (A : Config n) :
    twistedGauge β A ≤ (Real.exp β)^(6*n^4) := by
  let q (i j : Fin 4) := if i<j then Real.exp β else 1
  have h (x : Site n) (i j : Fin 4) : 0 ≤ planeWeight β A x i j ∧ planeWeight β A x i j ≤ q i j := by
    unfold planeWeight q
    split
    · exact cover_price _ _ _ _ _ p
    exact ⟨zero_le_one,le_rfl⟩
  have u (x : Site n) : (∏ i : Fin 4, ∏ j : Fin 4, planeWeight β A x i j) ≤
      (∏ i : Fin 4, ∏ j : Fin 4, q i j) :=
    prod_le_prod (fun i _ => prod_nonneg fun j _ => (h x i j).1)
      (fun i _ => prod_le_prod (fun j _ => (h x i j).1) (fun j _ => (h x i j).2))
  have e : (∏ i : Fin 4, ∏ j : Fin 4, q i j) = (Real.exp β)^6 := by
    simp [q,Fin.prod_univ_four]
    ring
  refine (prod_le_prod (fun x _ => prod_nonneg fun i _ => prod_nonneg fun j _ =>
    (h x i j).1) (fun x _ => u x)).trans_eq ?_
  rw [e,prod_const,card_univ,←pow_mul]
  congr 1
  simp [Site]
  ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.measurable_twisted
#print axioms XuGap.MagneticGrid.gauge_positive
#print axioms XuGap.MagneticGrid.gauge_ceiling
