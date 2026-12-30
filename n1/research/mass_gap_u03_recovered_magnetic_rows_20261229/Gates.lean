import Recovered.Harmonic
import Recovered.Observed

/-! Use both orders of the same separated tests without paying twice for a common point. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open Real
theorem high (x : ℝ) (v : profile x ≠ 0) : 1 < 4*cos x := by
  by_contra! h
  exact v (smoothTransition.zero_of_nonpos (by linarith))

theorem phase_gap {x y : ℝ} (h : profile x * profile (y+π) ≠ 0) :
    1 < 2*(cos x-cos y) := by
  obtain ⟨p,q⟩ := mul_ne_zero_iff.mp h
  have a := high x p
  have b := high _ q
  rw [cos_add_pi] at b
  linarith only [a,b]

theorem phase_pair (x y : ℝ) :
    profile x*profile (y+π) + profile y*profile (x+π) ≤ 4*(cos x-cos y)^2 := by
  have u (a b : ℝ) : profile a * profile b ≤ 1 :=
    mul_le_one₀ (profile_unit _).2 (profile_unit _).1 (profile_unit _).2
  by_cases v : profile x*profile (y+π) = 0
  · rw [v,zero_add]
    by_cases g : profile y*profile (x+π) = 0
    · rw [g]; positivity
    exact (u _ _).trans (by nlinarith only [phase_gap g,sq_nonneg (cos y-cos x-1/2)])
  have g : profile y*profile (x+π) = 0 := by
    by_contra e
    linarith only [phase_gap v,phase_gap e]
  rw [g,add_zero]
  exact (u _ _).trans (by nlinarith only [phase_gap v,sq_nonneg (cos x-cos y-1/2)])

def wave (p : PatchChoice) := ((3^p.j : ℕ):ℝ)

theorem wave_pos (p : PatchChoice) : 0 < wave p := by unfold wave; positivity

theorem coordinate_bound (p : PatchChoice) (z : PairBox) :
    sightTest p z + flipPair (sightTest p) z ≤ 4*wave p^2 *
      (differenceSq (circleMode 0 true) z + differenceSq (circleMode 0 false) z) := by
  let x := z.1.val 0*(2*π)
  let y := z.2.val 0*(2*π)
  let K : ℕ := 3^p.j
  have u := (phase_pair (K*x) (K*y)).trans
    (mul_le_mul_of_nonneg_left (harmonic_bound K x y) (by norm_num : (0:ℝ) ≤ 4))
  rw [←mul_assoc (4:ℝ) ((K:ℝ)^2) (circleSq x y)] at u
  change unitProbe K 0 z.1.val * unitProbe K π z.2.val +
    unitProbe K 0 z.2.val * unitProbe K π z.1.val ≤ 4*(K:ℝ)^2 * circleSq x y
  unfold unitProbe
  rw [add_zero,add_zero,show z.1.val 0*K*(2*π) = K*x by unfold x; ring,
    show z.2.val 0*K*(2*π) = K*y by unfold y; ring]
  exact u

#print axioms XuGap.MagneticGrid.Recovered.high
#print axioms XuGap.MagneticGrid.Recovered.phase_gap
#print axioms XuGap.MagneticGrid.Recovered.phase_pair
#print axioms XuGap.MagneticGrid.Recovered.wave
#print axioms XuGap.MagneticGrid.Recovered.wave_pos
#print axioms XuGap.MagneticGrid.Recovered.coordinate_bound

end XuGap.MagneticGrid.Recovered
end
