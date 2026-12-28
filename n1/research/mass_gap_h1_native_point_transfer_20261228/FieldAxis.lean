import D4Bridge.CurrentCartesian
import XuGap.ChartDirection
import XuGap.PointCorner
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Take the derivative of the translated origin operator on the same finite band.
Only the real line in the specified coordinate is differentiated. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable (C : MultipletChart Z F)

def fieldAxis (v : V) (d : ℝ) (x : Momentum) := J.transport x (C.full v d)

theorem fieldAxis_part {d : ℝ} (hd : 0 ≤ d) (v : V) (x : Momentum) :
    fieldAxis C v d x = physicalPoint (Z.fields.form (C.label false v)) d x +
      physicalPoint (Z.fields.form (C.label true v)) d x := by
  rw [Z.point_move _ hd,Z.point_move _ hd]
  simp only [JointSpectrum.moving,one_smul,compressed,originOp,physicalPoint_nested _ le_rfl,
    fieldAxis,C.split,map_add]
  rfl

theorem fieldAxis_cont {d : ℝ} (hd : 0 ≤ d) (v : V) :
    Continuous (fieldAxis C v d) := by
  simp_rw [show fieldAxis C v d = _ from funext (fieldAxis_part C hd v)]
  exact (Z.point_continuous _ hd).add (Z.point_continuous _ hd)

theorem hookUnit_vector (v : V) (i : Fin 4) :
    F.vector (hookUnit i) v = currentPartial F i v := by
  rw [PointMultiplet.vector,Finset.sum_eq_single i]
  · simp [hookUnit,currentPartial_apply]
  · intro j _ hj
    simp [hookUnit,EuclideanSpace.single_apply,Ne.symm hj,hj]
  · simp

theorem fieldAxis_line {d : ℝ} (hd : 0 ≤ d) (v : V) (x : Momentum) (i : Fin 4) :
    HasLineDerivAt ℝ (fieldAxis C v d) (fieldAxis C (currentPartial F i v) d x)
      x (hookUnit i) := by
  have h := ((J.transport x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (C.point_axis hd (hookUnit i) v 0)
  rw [zero_smul,J.transport_zero,hookUnit_vector] at h
  change HasDerivAt (fun t : ℝ => J.transport (x + t • hookUnit i) (C.full v d)) _ 0
  simp_rw [J.transport_add]
  exact h

#print axioms XuGap.NativeSchwartz.fieldAxis
#print axioms XuGap.NativeSchwartz.fieldAxis_part
#print axioms XuGap.NativeSchwartz.fieldAxis_cont
#print axioms XuGap.NativeSchwartz.hookUnit_vector
#print axioms XuGap.NativeSchwartz.fieldAxis_line
end XuGap.NativeSchwartz
