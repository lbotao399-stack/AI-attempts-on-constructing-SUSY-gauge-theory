import LocalBounds.RaySpan

/-!
# Summing the six actual directional derivatives at every dilation

Each multiplier is compact. The transfer extension is used only to
apply linearity to a pointwise identity of these multipliers.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : Fields m t Λ} {a : Λ}
local notation "OpH" => H →L[ℂ] H

open UniformGradient
variable {L : Finset UniformGradient.Chart} {ρ : ℝ}

theorem Compose.partition_scale (p : Probe L) (he : 0 < e) (hρ : 0 < ρ) (k : Momentum) :
    ∑ i, (atScale (rayPartition p i) e ρ).f k * (rayCoordinate (sixAt p i).spinor k : ℂ) =
      ((e*ρ : ℝ):ℂ) * (atScale UniformGradient.shell e ρ).f k := by
  let t := (ratio e ρ)⁻¹
  change ∑ i, (rayPartition p i).f (t • k) * (rayCoordinate (sixAt p i).spinor k : ℂ) =
    ((e*ρ : ℝ):ℂ) * UniformGradient.shell.f (t • k)
  rw [← partition_rays p _,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,Complex.ofReal_mul t (rayCoordinate (sixAt p i).spinor k)]
  have h : ((e*ρ:ℝ):ℂ) * (t:ℂ) = 1 := by
    rw [← Complex.ofReal_mul,show e*ρ*t = 1 by
      unfold t
      rw [ratio_eq he hρ,mul_inv_cancel₀ (mul_pos he hρ).ne'],Complex.ofReal_one]
  linear_combination -(rayPartition p i).f (t • k) * (rayCoordinate (sixAt p i).spinor k : ℂ) * h

theorem Compose.sum_direction (g : Generators m) (p : Probe L) (he : 0 < e)
    (hρ : 0 < ρ) (U : OpH) :
    ∑ i, partialSum g he.le (rayWeights (sixAt p i).spinor)
      (operatorTest m e (atScale (rayPartition p i) e ρ) U) =
        Complex.I • (((e*ρ:ℝ):ℂ) • operatorTest m e (atScale UniformGradient.shell e ρ) U) := by
  simp_rw [transfer_derivative g he]
  rw [← Finset.smul_sum,← map_sum,← transfer_line]
  apply congrArg (fun X : OpH => Complex.I • X)
  rw [← map_smul]
  apply congrArg (transferLine m e U)
  funext k
  rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact partition_scale p he hρ k

theorem Compose.sum_direction_bound (g : Generators m) (p : Probe L) (he : 0 < e)
    (hρ : 0 < ρ) (U : OpH) :
    (e*ρ) * ‖operatorTest m e (atScale UniformGradient.shell e ρ) U‖ ≤
    ∑ i, ‖partialSum g he.le (rayWeights (sixAt p i).spinor)
      (operatorTest m e (atScale (rayPartition p i) e ρ) U)‖ := by
  refine le_trans ?_ (norm_sum_le _ _)
  rw [sum_direction g p he hρ,norm_smul,norm_smul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_of_nonneg (mul_pos he hρ).le]

#print axioms XuGap.Compose.partition_scale
#print axioms XuGap.Compose.sum_direction
#print axioms XuGap.Compose.sum_direction_bound
end XuGap
