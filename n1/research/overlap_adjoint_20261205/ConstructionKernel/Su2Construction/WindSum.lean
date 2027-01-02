import Su2Construction.SmearData

/-! Absolute summation over the actual winding classes. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

open Torus
variable {n k : ℕ} [NeZero n]


variable {I J : Type} [DecidableEq I] (f : J → I) {h g : J → ℂ}

theorem wind_summable (hh : Summable (fun j => ‖h j‖)) (i : I) :
    Summable (fun j => if f j = i then h j else 0) := by
  exact Summable.of_norm_bounded _ hh (fun j => by split <;> simp)

theorem wind_sub (hh : Summable (fun j => ‖h j‖)) (hg : Summable (fun j => ‖g j‖)) (i : I) :
    windWeight f (h - g) i = windWeight f h i - windWeight f g i := by
  unfold windWeight
  rw [← (wind_summable f hh i).tsum_sub (wind_summable f hg i)]
  apply tsum_congr
  intro j
  split <;> simp

variable [Fintype I]

theorem wind_sum (hh : Summable (fun j => ‖h j‖)) (F : I → ℂ) :
    HasSum (fun j => h j * F (f j)) (∑ i, windWeight f h i * F i) := by
  have hu := hasSum_sum (s := Finset.univ) (fun (i : I) _ =>
    (wind_summable f hh i).hasSum.mul_right (F i))
  simpa only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] using hu

theorem wind_bound (hh : Summable (fun j => ‖h j‖)) :
    (∑ i, ‖windWeight f h i‖) ≤ ∑' j, ‖h j‖ := by
  have hu := hasSum_sum (s := Finset.univ) (fun (i : I) _ =>
    (wind_summable f hh i).norm.hasSum)
  have he : HasSum (fun j => ‖h j‖)
      (∑ i, ∑' j, ‖if f j = i then h j else 0‖) := by
    simpa only [apply_ite norm,norm_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true] using hu
  rw [he.tsum_eq]
  exact Finset.sum_le_sum (fun i _ => norm_tsum_le_tsum_norm (wind_summable f hh i).norm)

end XuGap.Su2Construction
end
