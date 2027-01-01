import ChargeLimit.IRRational
import ChargeLimit.IRModelSmooth

/-! The actual second Taylor coefficient at zero radius via an affine numerator. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}
open Screening (Jet quad jet)
open Annulus (axis)

def coefficient (i j : Fin 4) (u : Space) :=
  -2 * ((2*u i^2 - 1) * (4*u j^2 - 1) - 2*u j * slope i j u)

def curve (i j : Fin 4) (r : ℝ) (u : Space) (t : ℝ) :=
  model i j (r,u,t)

lemma input_near (u : Space) (j : Fin 4) :
    ∀ᶠ t in 𝓝 (0:ℝ), input u j t ≠ 0 :=
  (input_jet u j).smooth.continuousAt.eventually_ne (by simp [input])

lemma product (hu : ‖u‖ = 1) (i j : Fin 4) :
    (fun t => curve i j 0 u t * input u j t) =ᶠ[𝓝 0]
      (fun t => -2 * (2 * u i ^ 2 - 1) + -2 * slope i j u * t) := by
  filter_upwards [input_near u j] with t ht
  rw [curve,model,at_zero,fraction hu,div_mul_cancel₀ _ ht]

theorem quadratic (hu : ‖u‖ = 1) (i j : Fin 4) :
    quad (curve i j 0 u) = coefficient i j u := by
  have ht : Safe 0 u := ⟨norm_ne_zero_iff.mp (by rw [hu]; norm_num),
    fun k => by simpa using (show 0 < 2*Real.pi by positivity)⟩
  have hs : ContDiffAt ℝ 2 (curve i j 0 u) 0 := by
    have he := model_smooth i j (p:=(0,u,0)) ht (by simpa using ht)
    have hh : ContDiffAt ℝ 2 (model i j) (0,u,0) := he.of_le
      (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat))))
    exact hh.comp (f:=fun t => (0,u,t)) 0 (by fun_prop)
  obtain ⟨h₀,h₁,h₂⟩ := (((Screening.jet hs).mul (input_jet u j)).congr
    (product hu i j)).unique (affine _ _)
  simp only [mul_one] at h₀ h₁ h₂
  rw [coefficient]
  linear_combination h₂ - 2 * u j * h₁ + (4*u j^2-1) * h₀

end ChargeLimit.Infrared
