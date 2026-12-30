import StressNoise.Prefix
import StressNoise.Escape

/-! Alternating unit errors can be invisible in the signed prefix totals, even though no individual triple is accurate. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.StressNoise

set_option maxHeartbeats 600000

open XuGap.VacuumStress Calibration

def repeatValue (x : ℝ) : Triple := ⟨x,x,x⟩

def flip (n : ℕ) : ℝ := if n%2 = 0 then 1 else 0

def alternating (n : ℕ) : ℝ := 1 + (flip (n+1) - flip n)

def switches (n : ℕ) := repeatValue (alternating n)

theorem alt_values (n : ℕ) : alternating n = 0 ∨ alternating n = 2 := by
  by_cases h : n%2 = 0
  · left
    simp [alternating,flip,h,show (n+1)%2 ≠ 0 by omega]
  · right
    norm_num [alternating,flip,h,show (n+1)%2 = 0 by omega]

theorem alternate_tracks : tracks alternating (fun _ => 1) := by
  intro ε he
  have hl : ∀ᶠ n : ℕ in atTop, 1/ε < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hl] with n hn
  simp only [alternating,Finset.sum_add_distrib,Finset.sum_range_sub,add_sub_cancel_left]
  have hb := (div_lt_iff₀ he).mp hn
  have hm : |flip n - flip 0| ≤ 1 := by unfold flip; split_ifs <;> norm_num
  exact hm.trans hb.le

theorem alternate_signed : signed switches (fun _ => flat) := by
  simpa only [signed,switches,repeatValue,quad,flat,zero_mul,mul_zero,zero_add]
    using And.intro alternate_tracks (And.intro alternate_tracks alternate_tracks)

theorem alternate_unreliable : ¬ reliable switches (fun _ => flat) := by
  intro h
  have he : {n | ¬ accurate (switches n) flat (1/2)} = Set.univ := by
    ext n
    rcases alt_values n with hn|hn <;> norm_num [accurate,switches,repeatValue,hn,quad,flat]
  have hbad := h (1/2) (by norm_num)
  rw [he] at hbad
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop 0).and (hbad (1/2) (by norm_num))).exists
  simp at hn'
  linarith [show (0:ℝ) < n by exact_mod_cast hn]

#print axioms XuGap.StressNoise.repeatValue
#print axioms XuGap.StressNoise.flip
#print axioms XuGap.StressNoise.alternating
#print axioms XuGap.StressNoise.switches
#print axioms XuGap.StressNoise.alt_values
#print axioms XuGap.StressNoise.alternate_tracks
#print axioms XuGap.StressNoise.alternate_signed
#print axioms XuGap.StressNoise.alternate_unreliable

end XuGap.StressNoise
