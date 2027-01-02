import KernelJets.Exchange
import Guarded.Events

/-! The derivative polynomial enters the original second moment. The signed payload is retained intact until the norm in the simultaneous-event estimate. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open GroupedPaths MagneticGrid Matrix Filter Topology MeasureTheory
open scoped ENNReal ContDiff
variable {γ ι κ χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι]
    [Fintype χ] {chart s : Set (ι → ℝ)}
    {β : ℂ} {Kc Dc a R : ℝ} {e : κ × χ ↪ ι}
    {Q C : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ}
    (data : GaussianData Q C β Kc Dc a R 1 0 e d x ratio (fun _ => 1) s)
open Guarded InteriorJets

include data in
theorem moment (m : ℕ) : GaussianData Q C β Kc Dc a R 1 m e d x ratio (fun _ => 1) s where
  positive := data.positive
  realPart := data.realPart
  pos := data.pos
  inverse := data.inverse
  cap := data.cap
  tail := data.tail
  tilt := data.tilt
  nn := data.nn
  price := data.price
  rows := data.rows
  small := data.small
  coeff := zero_le_one
  event := data.event
  ratioBound := data.ratioBound
  scoreBound z _ := by
    rw [norm_one,scorePrice,one_mul]
    exact one_le_pow₀ (energy_one z)

variable [Fintype κ] {Out : Type} [Fintype Out] (f : Out → chart → ℂ)
    (dom : MeasurableSet chart) (mf : ∀ y, Measurable (f y)) {B : ℝ} {m : ℕ}
    (nn : 0 ≤ B) (bound : ∀ z, ∑ y, ‖f y z‖ ≤ B*(∏ g, ratioPrice d x g z.val)*energy z.val^m)

include data dom mf nn bound in
theorem weighted (sub : s ⊆ chart)
    (support : ∀ y z, f y z ≠ 0 → z.val ∈ s) :
    (∑ y, ∫⁻ z, ENNReal.ofReal ‖originalJoinedDensity944 Q β z * clipped chart f y z‖) ≤
      integralPrice β Kc Dc a R 1 m e x B := by
  classical
  have q := moment data m
  have off (z : ι → ℝ) (h : z ∉ s) : allOutputs (clipped chart f) z = 0 := by
    have zero (y : Out) : clipped chart f y z = 0 := by
      by_cases hz : z ∈ chart
      · rw [clipped,dif_pos hz]
        exact by_contra fun hn => h (support y ⟨z,hz⟩ hn)
      simp [clipped,hz]
    simp [allOutputs,zero]
  refine (q.integrate (clipped chart f) nn (fun y => measurable_clip dom _ y (mf y))
    off ?_).1
  intro z hz
  simp only [allOutputs_norm,clipped,dif_pos (sub hz),scorePrice,one_mul]
  exact bound ⟨z,sub hz⟩

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.moment
#print axioms XuGap.KernelJets.weighted
