import WilsonPatch.ColumnPressure

/-!
# A common leading logarithm of both sector pressures when the logarithmic slope is two
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Link linkMeasure)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
variable {S : MagneticScales}
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {b : Micro S} {n M : ℕ} [NeZero n] {p : PatchChoice} {K D B β r t : ℝ}
open Real (exp log)



def normalizedCost (z : Column b) := freeCost z / ((b.side:ℝ)^4 * log b.side)

def residualCost (B : ℝ) := 3*log 27/2 + 9/2*B

theorem entropy_sandwich {z : Column b} (a : budget K z) (q : b.β ≤ B*(b.side:ℝ)^2)
    (p : 1 < b.side) :
    9/2 * (log (1+b.β) / log b.side) - residualCost B * (log b.side)⁻¹ ≤
      normalizedCost z ∧ normalizedCost z ≤ 9 + K * (log b.side)⁻¹ := by
  have x : (1:ℝ) < b.side := by exact_mod_cast p
  have y := Real.log_pos x
  have u : (0:ℝ) < b.side := by linarith only [x]
  have h : 0 < (b.side:ℝ)^4 * log b.side := by positivity
  obtain ⟨t,w⟩ := free_interval a q
  unfold normalizedCost residualCost
  constructor
  · refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right t h.le)
    unfold loss excess
    field_simp
    ring
  · refine (div_le_div_of_nonneg_right w h.le).trans (le_of_eq ?_)
    unfold loss
    field_simp
    ring

variable {ι : Type*} {l : Filter ι}

theorem free_limit (S : ι → MagneticScales) (b : ∀ i, Micro (S i))
    (z : ∀ i, Column (b i)) (h : Tendsto (fun i => (b i).side) l atTop)
    (a : ∀ᶠ i in l, budget K (z i) ∧ (b i).β ≤ B*((b i).side:ℝ)^2)
    (t : Tendsto (fun i => log (1+(b i).β) / log (b i).side) l (𝓝 2)) :
    Tendsto (fun i => normalizedCost (z i)) l (𝓝 9) := by
  have m : Tendsto (fun i => (log (b i).side)⁻¹) l (𝓝 0) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h)).inv_tendsto_atTop
  have low := (t.const_mul (9/2)).sub (m.const_mul (residualCost B))
  have high := (m.const_mul K).const_add 9
  norm_num only [mul_zero,sub_zero,add_zero,show (9/2:ℝ)*2 = 9 by norm_num] at low high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [a,h.eventually (eventually_gt_atTop 1)] with i q p
    exact (entropy_sandwich q.1 q.2 p).1
  filter_upwards [a,h.eventually (eventually_gt_atTop 1)] with i q p
  exact (entropy_sandwich q.1 q.2 p).2

#print axioms XuGap.MagneticGrid.WilsonPatch.normalizedCost
#print axioms XuGap.MagneticGrid.WilsonPatch.residualCost
#print axioms XuGap.MagneticGrid.WilsonPatch.entropy_sandwich
#print axioms XuGap.MagneticGrid.WilsonPatch.free_limit

end XuGap.MagneticGrid.WilsonPatch
