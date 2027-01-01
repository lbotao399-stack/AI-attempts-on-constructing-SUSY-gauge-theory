import TargetStressTransfer.Graph

/-! Recover linearity in the test directly from the two heat factors, without postulating it for the field or differentiating a heat inverse. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
open MeasureTheory
open scoped SchwartzMap LineDeriv ComplexConjugate ContDiff
variable {κ : ℝ → GoT.Test}
local notation "Field" => Module.End ℂ U.smooth
theorem read_limit (sp : U.SpectrumIn forwardCone) (heat : Recon.IsHeat κ)
    {F : ℝ → Op} {φ : GoT.Test → Field} (h : Recon.Bounded U φ)
    (g : Recon.Gives U κ F φ) (f : GoT.Test) (v : U.smooth) (w : H) :
    Tendsto (fun E => ⟪w,average U (slice U F E) f (v : H)⟫_ℂ)
      atTop (𝓝 ⟪w,(φ f v : H)⟫_ℂ) := by
  refine ((band_strong U sp w).inner (graph U sp h f v)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with E p
  rw [native U sp heat g f E p,move_star (band_star U E)]

theorem affine_test (sp : U.SpectrumIn forwardCone) (heat : Recon.IsHeat κ)
    {F : ℝ → Op} {φ : GoT.Test → Field} (h : Recon.Bounded U φ)
    (g : Recon.Gives U κ F φ) (z : ℂ) (f b : GoT.Test) :
    φ (z • f + b) = z • φ f + φ b := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply ext_inner_left ℂ
  intro w
  have t := ((read_limit U sp heat h g f v w).const_mul z).add
    (read_limit U sp heat h g b v w)
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Submodule.coe_add,
    Submodule.coe_smul_of_tower,inner_add_right,inner_smul_right]
  apply tendsto_nhds_unique (read_limit U sp heat h g _ v w)
  apply t.congr
  intro E
  let A := slice U F E
  have e : average U A (z • f + b) v =
      z • average U A f v + average U A b v := by
    change (∫ x, (z • f + b) x • orbit U A v x) =
      z • (∫ x, f x • orbit U A v x) + ∫ x, b x • orbit U A v x
    have j : Integrable (fun x => z • f x • orbit U A v x) :=
      (orbit_integrable U A v f).smul z
    change (∫ x, (z * f x + b x) • orbit U A v x) = _
    simp only [add_smul,mul_smul]
    rw [integral_add j (orbit_integrable U A v b),integral_smul]
  change _ = ⟪w,average U A (z • f + b) v⟫_ℂ
  rw [e,inner_add_right,inner_smul_right]

def linear (sp : U.SpectrumIn forwardCone) (heat : Recon.IsHeat κ)
    {F : ℝ → Op} {φ : GoT.Test → Field} (h : Recon.Bounded U φ)
    (g : Recon.Gives U κ F φ) : GoT.Test →ₗ[ℂ] Field where
  toFun := φ
  map_add' f b := by simpa using affine_test U sp heat h g 1 f b
  map_smul' z f := by
    have e : φ 0 = 0 := by
      have a := affine_test U sp heat h g 1 0 0
      rw [one_smul,one_smul,zero_add] at a
      exact add_left_cancel (a.symm.trans (add_zero _).symm)
    simpa [e] using affine_test U sp heat h g z f 0

end
end TargetStressTransfer

#print axioms TargetStressTransfer.read_limit
#print axioms TargetStressTransfer.affine_test
#print axioms TargetStressTransfer.linear
