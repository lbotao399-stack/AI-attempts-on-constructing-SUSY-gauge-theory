import ChargeLimit.ReachSparse

/-! The two polarized vertices of the translated hard-link determinant. -/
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

def one (X : Chart.Field N) : Panel N := fun f i j => firstTerm X f i j 0

def two (X Y : Chart.Field N) : Panel N := fun f i j =>
  Chart.hessian (localH (probe i f) (probe j f)) 0 (readL f X) (readL f Y)

lemma one_support (X : Chart.Field N) : Supported (one X) :=
  fun _ _ _ h => FreeHessian.no_first h X

lemma two_support (X Y : Chart.Field N) : Supported (two X Y) := by
  intro f i j h
  simp [two,Chart.hessian,FreeHessian.absent h]

lemma one_bound (h : Bound M) (hM : 0 ≤ M) (X : Chart.Field N) (f : Face N) (i j : I N) :
    |one X f i j| ≤ M * ‖readL f X‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  exact FreeHessian.first_bound h X f i j

lemma two_bound (h : Bound M) (X Y : Chart.Field N) (f : Face N) (i j : I N) :
    |two X Y f i j| ≤ M * ‖readL f X‖ * ‖readL f Y‖ := by
  have he : ‖Chart.hessian (localH (probe i f) (probe j f)) 0‖ ≤ M :=
    (le_add_of_nonneg_left (norm_nonneg (fderiv ℝ (localH (probe i f) (probe j f)) 0))).trans (h i j f)
  exact (Chart.mixed _ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (norm_nonneg _))

def single (X : Chart.Field N) := assemble (one X) * inverse N
def double (X Y : Chart.Field N) := assemble (two X Y) * inverse N

def pair (X Y : Chart.Field N) :=
  (double X Y).trace - (single X * single Y).trace

end ChargeLimit.LocalResponse
