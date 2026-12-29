import RegularPull

/-!
# Only finitely many integer translates can meet two specified compact sets
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}
open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)
local instance : IsProbabilityMeasure unitMeasure := unitMeasure_probability
open Metric
variable {k l : Shift} {K L : Set Vec}

theorem finite_translates (h : IsCompact K) (c : IsCompact L) :
    ∃ s : Finset Shift, ∀ x ∈ K, ∀ k ∉ s, shiftVec k x ∉ L := by
  obtain ⟨A,a⟩ := h.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨B,b⟩ := c.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨n,t⟩ := exists_int_gt (A+B)
  refine ⟨Finset.Icc (fun _ => -n) (fun _ => n),?_⟩
  intro x p k q v
  have m (i : Fin 4) : -n ≤ k i ∧ k i ≤ n := by
    have r := (norm_le_pi_norm x i).trans (a x p)
    have u := (norm_le_pi_norm (shiftVec k x) i).trans (b _ v)
    rw [Real.norm_eq_abs,abs_le] at r
    rw [Real.norm_eq_abs,abs_le] at u
    change -B ≤ x i+(k i:ℝ) ∧ x i+(k i:ℝ) ≤ B at u
    constructor <;> apply Int.cast_le (R:=ℝ) |>.mp <;> push_cast <;> linarith
  exact q (Finset.mem_Icc.mpr ⟨fun i => (m i).1,fun i => (m i).2⟩)

theorem finite_pulls (h : IsCompact K) (c : HasCompactSupport f) :
    ∃ s : Finset Shift, ∀ x ∈ K, ∀ k ∉ s, colorPull k f x = 0 := by
  obtain ⟨s,b⟩ := finite_translates h (show IsCompact (tsupport f) from c)
  refine ⟨s,fun x u k v => ?_⟩
  rw [colorPull,image_eq_zero_of_nmem_tsupport (b x u k v),map_zero]

def periodTest (f : Vec → Fiber) (x : Vec) := ∑' k : Shift, colorPull k f x

theorem local_period (c : HasCompactSupport f) (x : Vec) :
    ∃ s : Finset Shift, periodTest f =ᶠ[𝓝 x] fun y => ∑ k ∈ s, colorPull k f y := by
  obtain ⟨s,a⟩ := finite_pulls (isCompact_closedBall x 1) c
  refine ⟨s,?_⟩
  filter_upwards [closedBall_mem_nhds x zero_lt_one] with y h
  exact tsum_eq_sum (a y h)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.finite_translates
#print axioms XuGap.MagneticGrid.finite_pulls
#print axioms XuGap.MagneticGrid.local_period
