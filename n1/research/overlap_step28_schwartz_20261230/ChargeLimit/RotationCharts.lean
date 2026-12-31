import ChargeLimit.EuclideanLine
import ChargeLimit.BoostTuples

/-! Euclidean rotations in the 2,3 plane are imaginary rapidities.
The interpolation commutes with the chart and with reindexing.
Thus the line stays in every chart that contains its endpoint. -/
noncomputable section
open Paper Complex
namespace ChargeLimit.Rotation
open Ordered Wedge
variable {k : ℕ} {z : ComplexPoints k}

def angle (θ : ℝ) := (θ:ℂ)*I
def chartAt (θ : ℝ) (σ : Fin k → Fin k) (z : ComplexPoints k) :=
  Wedge.move (angle θ) (z ∘ σ)

def rotate (θ : ℝ) (x : X) : X := WithLp.toLp 2
  ![x 0,x 1,Real.cos θ * x 2 - Real.sin θ * x 3,Real.cos θ * x 3 + Real.sin θ * x 2]

lemma angle_cos (θ : ℝ) : cosh (angle θ) = (Real.cos θ:ℂ) := by
  simp [angle,cosh_mul_I]

lemma angle_sin (θ : ℝ) : sinh (angle θ) = (Real.sin θ:ℂ)*I := by
  simp [angle,sinh_mul_I]

lemma chart_euclidean (θ : ℝ) (σ : Fin k → Fin k) (x : Points k) :
    chartAt θ σ (euclidean x) = euclidean (rotate θ ∘ x ∘ σ) := by
  funext i μ
  fin_cases μ <;>
    simp [chartAt,rotate,euclidean,Wedge.move,Wedge.motion,angle_cos,angle_sin,
      -ofReal_cos,-ofReal_sin]
  · ring_nf
    simp [sub_eq_add_neg]
  ring

lemma chart_diff (θ : ℝ) (σ : Fin k → Fin k) :
    Differentiable ℂ (chartAt θ σ) := by
  refine differentiable_pi.mpr fun i => differentiable_pi.mpr fun μ => ?_
  fin_cases μ <;> simp [chartAt,Wedge.move,Wedge.motion] <;> fun_prop

lemma chart_angle (σ : Fin k → Fin k) (z : ComplexPoints k) :
    Continuous (fun θ => chartAt θ σ z) :=
  (move_analytic (z ∘ σ)).continuous.comp (by unfold angle; fun_prop)

lemma chart_line (θ : ℝ) (σ : Fin k → Fin k) (z : ComplexPoints k) (s : ℂ) :
    chartAt θ σ (interpolate z s) = interpolate (chartAt θ σ z) s := by
  funext i μ
  apply Complex.ext <;> fin_cases μ <;>
    simp [chartAt,interpolate,Wedge.move,Wedge.motion,angle_cos,angle_sin,
      -ofReal_cos,-ofReal_sin] <;> ring

def window (θ : ℝ) (σ : Fin k → Fin k) : Set (ComplexPoints k) :=
  chartAt θ σ ⁻¹' tube k

lemma window_open (θ : ℝ) (σ : Fin k → Fin k) : IsOpen (window θ σ) :=
  (tube_open k).preimage (chart_diff θ σ).continuous

lemma window_line {θ : ℝ} {σ : Fin k → Fin k} (h : z ∈ window θ σ) :
    Set.MapsTo (interpolate z) (segment ℝ 0 I) (window θ σ) := by
  intro s hs
  change chartAt θ σ (interpolate z s) ∈ tube k
  rw [chart_line]
  exact interpolate_tube h hs

lemma euclidean_window (θ : ℝ) (σ : Fin k → Fin k) (x : Points k) :
    euclidean x ∈ window θ σ ↔ rotate θ ∘ x ∘ σ ∈ chamber k := by
  rw [window,Set.mem_preimage,chart_euclidean,chamber_iff]

end ChargeLimit.Rotation
