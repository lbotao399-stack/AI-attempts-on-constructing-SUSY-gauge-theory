import WilsonPatch.TreeFace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration of one free link with independent fixed twists
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset MeasureTheory Filter
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure gaugeHaar)
open XuGap.ActualFiniteSU2OverlapU01 (Site Link Config SU2 coord advance)
open XuGap.ActualMicroscopicRowsU01 (retreat retreat_advance)
open XuGap.ActualU1WilsonFrameU01 (advance_retreat advance_coord_other)


theorem reflected_mean {f : SU2 → ℝ} (h : Continuous f) :
    (∫ u, f u⁻¹ ∂gaugeHaar) = ∫ u, f u ∂gaugeHaar := by
  let t (x y : SU2) := f (x⁻¹*y)
  have c : Continuous (Function.uncurry t) := h.comp (continuous_fst.inv.mul continuous_snd)
  have p := integral_integral_swap (μ:=gaugeHaar) (ν:=gaugeHaar) (f:=t)
    (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have a (x) : (∫ y, t x y ∂gaugeHaar) = ∫ y, f y ∂gaugeHaar :=
    integral_mul_left_eq_self _ _
  have b (y) : (∫ x, t x y ∂gaugeHaar) = ∫ x, f x⁻¹ ∂gaugeHaar := by
    simpa only [t,mul_inv_rev,inv_inv] using
      integral_mul_left_eq_self (μ:=gaugeHaar) (fun x => f x⁻¹) y⁻¹
  simp_rw [a,b] at p
  simpa using p.symm

theorem direct_mean {f : SU2 → ℝ} (h : Continuous f) (a b : SU2) :
    (∫ u, f (a*u*b) ∂gaugeHaar) = ∫ u, f u ∂gaugeHaar := by
  rw [integral_mul_left_eq_self (μ:=gaugeHaar) (fun v => f (v*b)) a]
  have c : Continuous (fun v => f (v*b)) := h.comp (continuous_id.mul continuous_const)
  rw [←reflected_mean c,←reflected_mean h]
  simpa only [mul_inv_rev,inv_inv] using
    integral_mul_left_eq_self (μ:=gaugeHaar) (fun x => f x⁻¹) b⁻¹

theorem reverse_mean {f : SU2 → ℝ} (h : Continuous f) (a b : SU2) :
    (∫ u, f (a*u⁻¹*b) ∂gaugeHaar) = ∫ u, f u ∂gaugeHaar :=
  (reflected_mean (f:=fun v => f (a*v*b))
    (h.comp ((continuous_const.mul continuous_id).mul continuous_const))).trans (direct_mean h a b)

abbrev Board (I : Type) := I → SU2

abbrev haarGrid (I : Type) [Fintype I] := Measure.pi (fun _ : I => gaugeHaar)

variable {I : Type} [DecidableEq I]

def oneEdge (p : I) (u : SU2) : Board I := fun l => if l = p then u else 1

theorem edge_cont (p : I) : Continuous (oneEdge p) := by
  refine continuous_pi fun i => ?_
  by_cases e : i=p
  · simp only [oneEdge,if_pos e];exact continuous_id
  · simp only [oneEdge,if_neg e];exact continuous_const

theorem untouched {p l : I} (h : l ≠ p) (u : SU2) (A : Board I) :
    (oneEdge p u * A) l = A l := by simp [oneEdge,h]

theorem inserted (p : I) (u : SU2) (A : Board I) :
    (oneEdge p u * A) p = u*A p := by simp [oneEdge]

theorem average_edge [Fintype I] (p : I) {F : Board I → ℝ} (h : Continuous F) :
    (∫ A, F A ∂haarGrid I) =
      ∫ A, (∫ u, F (oneEdge p u * A) ∂gaugeHaar) ∂haarGrid I := by
  letI : IsProbabilityMeasure (haarGrid I) := by unfold haarGrid; infer_instance
  letI : Measure.IsMulLeftInvariant (haarGrid I) := by unfold haarGrid; infer_instance
  let t (u : SU2) (A : Board I) := F (oneEdge p u * A)
  have q : Continuous (Function.uncurry t) :=
    h.comp (((edge_cont p).comp continuous_fst).mul continuous_snd)
  have g := integral_integral_swap (μ:=gaugeHaar) (ν:=haarGrid I) (f:=t)
    (q.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have b (u) : (∫ A, t u A ∂haarGrid I) = ∫ A, F A ∂haarGrid I :=
    integral_mul_left_eq_self _ _
  simp_rw [b] at g
  simpa [t] using g

#print axioms XuGap.MagneticGrid.WilsonPatch.reflected_mean
#print axioms XuGap.MagneticGrid.WilsonPatch.direct_mean
#print axioms XuGap.MagneticGrid.WilsonPatch.reverse_mean
#print axioms XuGap.MagneticGrid.WilsonPatch.Board
#print axioms XuGap.MagneticGrid.WilsonPatch.haarGrid
#print axioms XuGap.MagneticGrid.WilsonPatch.oneEdge
#print axioms XuGap.MagneticGrid.WilsonPatch.edge_cont
#print axioms XuGap.MagneticGrid.WilsonPatch.untouched
#print axioms XuGap.MagneticGrid.WilsonPatch.inserted
#print axioms XuGap.MagneticGrid.WilsonPatch.average_edge

end XuGap.MagneticGrid.WilsonPatch
