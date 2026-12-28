import D4Bridge.FixedCurl

/-! Convert the two fixed-radius bounds to the original annular profiles.
Reflection acts before taking the norm on the second column. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)

theorem fixed_profile {x : V} (hx : ∀ f, F.smear f false x = 0)
    (h : Z.shell.read centerRing.test (C.full x) ∈ fixedRadius H (9/2) (7/2)) :
    curlSharp C x := by
  obtain ⟨K,hK,k⟩ := h
  refine ⟨K,hK,fun s hs hu => ?_⟩
  refine limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ (x := 0) ?_) ?_
  · filter_upwards [low_energy] with E he
    exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg he.1.le _)
  filter_upwards [low_energy,k s hs hu] with E he h'
  rw [relativeRing,← chart_local_read C hx _ he.1,div_le_iff₀ (Real.rpow_pos_of_pos he.1 _)]
  rw [show (9:ℝ)/2-1 = 7/2 by norm_num,mul_right_comm]
  exact h'

theorem fixed_chiral {v : ℂ} (hv : v ≠ 0)
    (r : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 → sharpGradient Z.shell C.primary v w)
    (r' : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      sharpGradient Z.shell.reflect C.secondary (conj v * Complex.I) w)
    (z : WeylPair) :
    curlSharp C (F.rightHook.currentCurl z) ∧ curlSharp C (F.leftHook.currentCurl z) := by
  constructor
  · apply fixed_profile C (F.right_odd z)
    exact fixed_hook C.right_orbit centerRing z (fixed_curl hv
      (fun u _ => C.right_band u) r centerRing centerRing_zero (spinUnit 0) (spinUnit 1) z)
  apply fixed_profile C (F.left_odd z)
  rw [← Z.shell.reflect_read centerRing]
  have k : conj v * Complex.I ≠ 0 := mul_ne_zero (by simpa using hv) Complex.I_ne_zero
  exact fixed_hook C.left_orbit centerRing.reflect z (fixed_curl k
    (fun u _ => C.left_band u) r' centerRing.reflect
      (CompactTransfer.reflect_away centerRing_zero) (spinUnit 0) (spinUnit 1) z)

#print axioms XuGap.NativeSchwartz.fixed_profile
#print axioms XuGap.NativeSchwartz.fixed_chiral
end XuGap.NativeSchwartz
