import ChargeLimit.ReachUniform

/-! Exponential locality of the first integrated gauge Hessian in every pair of coarse coordinates. -/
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
variable {a b : Coarse N}
open Chart (hessian action)
open Fluctuation (gaugeForm)

def kernel (c : SU2 → ℝ) (a b : Coarse N) :=
  gaugeForm c N (spike a) (spike b)

def Decay (c : SU2 → ℝ) (p M : ℝ) :=
  ∀ {N : ℕ+} (a b : Coarse N), |kernel c a b| ≤ M * p ^ steps (cross N a) (cross N b)

lemma combine {u v w d g r : ℝ} (h : 4*g = u + v + 2*d*w)
    (hu : |u| ≤ r) (hv : |v| ≤ r) (hw : |w| ≤ r) :
    |g| ≤ (1+|d|) * r / 2 := by
  have ha := (abs_add_le u v).trans (add_le_add hu hv)
  have hb := abs_add_le (u+v) (2*d*w)
  rw [← h,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),
    abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
  linarith only [hb,ha,mul_le_mul_of_nonneg_left hw (abs_nonneg d)]

theorem exponential : ∃ p M : ℝ, 0 < p ∧ p < 1 ∧ 0 < M ∧
    ∀ {c : SU2 → ℝ} (J : Force.Collar c), Decay c p (M * (1+|Tree.shift J|)/2) := by
  obtain ⟨p,M,hp,ht,hm,h⟩ := uniform
  refine ⟨p,M,hp,ht,hm,?_⟩
  intro c J N a b
  obtain ⟨L⟩ := Chart.bounds J.valid
  have hr := (h b a).1
  rw [comm] at hr
  exact (combine (identity L J a b) (h a b).1 hr ((h a b).2 c)).trans_eq (by ring)

theorem decay (hc : IsCutoff c) :
    ∃ p M : ℝ, 0 < p ∧ p < 1 ∧ 0 < M ∧ Decay c p M := by
  obtain ⟨p,M,hp,ht,hm,h⟩ := exponential
  obtain ⟨J⟩ := Force.collar hc
  exact ⟨p,M*(1+|Tree.shift J|)/2,hp,ht,by positivity,h J⟩

end ChargeLimit.LocalResponse
