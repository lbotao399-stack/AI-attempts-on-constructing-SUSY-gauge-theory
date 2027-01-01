import ChargeLimit.GLPhysical
import ChargeLimit.GLChart

/-! Differentiated radial and mass coordinates on one common domain of regularity. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
open Annulus (radial coord region)
variable {C D : ℝ} {P Q : Base → ℝ} {p : Base} {x y : Space}

def Regular (P : Base → ℝ) := ∀ r h u, Safe r h u → ContDiffAt ℝ ∞ P (r,h,u)

def EvenMass (P : Base → ℝ) := ∀ r h u, Safe r h u → P (r,-h,u) = P (r,h,u)

def profile (i j : Fin 4) (p : Base) := coefficient i j p.1 p.2.1 p.2.2
def dr (P : Base → ℝ) (p : Base) := fderiv ℝ P p (1,0,0)
def dh (P : Base → ℝ) (p : Base) := fderiv ℝ P p (0,1,0)

lemma regular (i j : Fin 4) : Regular (profile i j) := fun _ _ _ hs => base_smooth i j hs
lemma even_mass (i j : Fin 4) : EvenMass (profile i j) := fun r h u _ => mass_even i j r h u

lemma Regular.dr (hP : Regular P) : Regular (VectorLoop.dr P) := fun r h u hu =>
  ((hP r h u hu).fderiv_right (by simp)).clm_apply contDiffAt_const

lemma Regular.dh (hP : Regular P) : Regular (VectorLoop.dh P) := fun r h u hu =>
  ((hP r h u hu).fderiv_right (by simp)).clm_apply contDiffAt_const

lemma radial_deriv (hP : Regular P) (hs : Safe r h u) :
    HasDerivAt (fun t => P (t,h,u)) (dr P (r,h,u)) r :=
  ((hP r h u hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).prodMk ((hasDerivAt_const r h).prodMk (hasDerivAt_const r u)))

lemma mass_deriv (hP : Regular P) (hs : Safe r h u) :
    HasDerivAt (fun t => P (r,t,u)) (dh P (r,h,u)) h :=
  ((hP r h u hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt h
    ((hasDerivAt_const h r).prodMk ((hasDerivAt_id' h).prodMk (hasDerivAt_const h u)))

lemma Regular.bound (hP : Regular P) : ∃ C : ℝ, ∀ p ∈ chart, |P p| ≤ C := by
  have hc : ContinuousOn P chart :=
    fun p hp => (hP _ _ _ (chart_safe hp)).continuousAt.continuousWithinAt
  simpa only [Real.norm_eq_abs] using chart_compact.exists_bound_of_continuousOn hc

end ChargeLimit.VectorLoop
