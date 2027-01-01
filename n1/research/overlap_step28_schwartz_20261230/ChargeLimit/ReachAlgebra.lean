import ChargeLimit.ReachVertices
import ChargeLimit.VertexSymmetry

/-! Polarization commutes with assembling vertices and cycling the trace. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalResponse

open Chart (Near Index Bounds)
variable {N : ℕ+} {c : SU2 → ℝ} {n d : ℕ} {x y z : Index N} {p q r : ℝ}
open Haar (Edge straight)
open Chart (seed unit encode)
open FreeHessian (I idx inverse)
variable {D M K : ℝ}
open Force (Face faces visits)
open FreeHessian (touched stars active member readL firstTerm localH probe Bound ray)
variable {i j k : I N} {f : Face N} {X Y Z : Chart.Field N}
open LogDet (speed)

lemma single_add (X Y : Chart.Field N) : single (X + Y) = single X + single Y := by
  rw [single,single,single,← add_mul]
  congr 1
  ext i j
  simp [assemble,one,firstTerm,Chart.start,Finset.sum_add_distrib]

lemma double_add_left (X Y Z : Chart.Field N) :
    double (X + Y) Z = double X Z + double Y Z := by
  rw [double,double,double,← add_mul]
  congr 1
  ext i j
  simp [assemble,two,Finset.sum_add_distrib]

lemma double_add_right (X Y Z : Chart.Field N) :
    double X (Y + Z) = double X Y + double X Z := by
  rw [double,double,double,← add_mul]
  congr 1
  ext i j
  simp [assemble,two,Finset.sum_add_distrib]

lemma pair_add (X Y : Chart.Field N) :
    pair (X+Y) (X+Y) = pair X X + pair Y Y + pair X Y + pair Y X := by
  simp only [pair,single_add,double_add_left,double_add_right,add_mul,mul_add,Matrix.trace_add]
  ring

lemma assembled_one (X : Chart.Field N) : assemble (one X) = speed (ray X) 0 := by
  ext i j
  exact (FreeHessian.first_ray X i j 0).symm

lemma assembled_two (X : Chart.Field N) :
    assemble (two X X) = speed (speed (ray X)) 0 := by
  ext i j
  exact (FreeHessian.second_ray X i j).symm

lemma cycle (A B : Matrix (I N) (I N) ℝ) :
    ((A*B)*(A*B)).trace = ((B*A)*(B*A)).trace := by
  rw [mul_assoc,Matrix.trace_mul_comm A,← mul_assoc,← mul_assoc,mul_assoc (B*A)]

theorem diagonal (X : Chart.Field N) : LogDet.secondTrace (ray X) 0 = pair X X := by
  rw [FreeHessian.second_eq,Matrix.trace_sub,pair,single,double,assembled_one,assembled_two,
    Matrix.trace_mul_comm (inverse N),cycle]

end ChargeLimit.LocalResponse
