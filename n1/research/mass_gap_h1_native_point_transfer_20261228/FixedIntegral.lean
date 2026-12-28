import D4Bridge.ExcessIntegral

/-! For a fixed relative transfer, integrate the even shell profile
with one constant for all radii and no uniformity of the energy threshold. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : ℝ → H →L[ℂ] H} {o : H} {a b : ℝ}
    {X Y : ℝ → ℝ → H →L[ℂ] H}
variable {M : ℝ → ℝ → ℝ → H →L[ℂ] H}

def sharpRadial (M : ℝ → ℝ → ℝ → H →L[ℂ] H) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ t : ℝ, 0 < t →
    ∀ᶠ E in 𝓝[>] (0:ℝ), ‖M E s t‖ ≤ K * E^(3:ℝ) * s^((5:ℝ)/2) * Real.exp (-t)

theorem fixed_integral (u : RadialShell P o 1 M) (r : sharpRadial M) :
    radialSum M ∈ fixedRadius H 3 (5/2) := by
  obtain ⟨C,hc,b⟩ := u.bound
  obtain ⟨K,hk,k⟩ := r
  refine ⟨K+1,by positivity,fun s hs hu => ?_⟩
  have h := eventual_integral (f := fun E => M E s) (j:=3)
    (mul_nonneg hc (Real.sqrt_nonneg s))
    (mul_nonneg hk (Real.rpow_nonneg hs.le ((5:ℝ)/2)))
    (fun E he ht => u.integrable E he ht s hs hu)
    (fun E he ht t hi hj => (b E he ht s hs hu t hi hj).trans_eq (by ring))
    (fun t ht => (k s hs hu t ht).mono fun E hE => hE.trans_eq (by ring))
    (Real.rpow_pos_of_pos hs ((5:ℝ)/2))
  exact h.mono fun E hE => hE.trans_eq (by ring)

#print axioms XuGap.NativeSchwartz.sharpRadial
#print axioms XuGap.NativeSchwartz.fixed_integral
end XuGap.NativeSchwartz
