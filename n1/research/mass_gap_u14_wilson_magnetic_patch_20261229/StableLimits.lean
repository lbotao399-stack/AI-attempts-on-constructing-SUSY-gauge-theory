import WilsonPatch.ScalarRemoval

/-!
# Vanishing relative errors preserve finite limits in either direction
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



variable {ι E : Type*} [NormedAddCommGroup E] {l : Filter ι}
    {u v : ι → E} {z : E} {e : ι → ℝ}

theorem error_transfer (t : Tendsto e l (𝓝 0)) (g : Tendsto u l (𝓝 z))
    (h : ∀ᶠ i in l, ‖v i - u i‖ ≤ e i * ‖u i‖) : Tendsto v l (𝓝 z) := by
  have a : Tendsto (fun i => e i*‖u i‖) l (𝓝 0) := by simpa using t.mul g.norm
  have r : Tendsto (fun i => v i - u i) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) h a)
  simpa only [Pi.add_def,sub_add_cancel,zero_add] using r.add g

theorem error_iff (t : Tendsto e l (𝓝 0))
    (h : ∀ᶠ i in l, 0 ≤ e i ∧ ‖v i - u i‖ ≤ e i * ‖u i‖) :
    Tendsto u l (𝓝 z) ↔ Tendsto v l (𝓝 z) := by
  refine ⟨fun g => error_transfer t g (h.mono fun _ a => a.2),fun g => ?_⟩
  have a : Tendsto (fun i => 2*e i) l (𝓝 0) := by simpa using t.const_mul 2
  apply error_transfer a g
  filter_upwards [h,t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with i m r
  have f := mul_le_mul_of_nonneg_right r.le (norm_nonneg (u i))
  have b : ‖u i‖ ≤ 2 * ‖v i‖ := by
    have q := norm_sub_norm_le (u i) (v i)
    rw [norm_sub_rev] at q
    linarith only [q,m.2,f]
  rw [norm_sub_rev]
  exact m.2.trans ((mul_le_mul_of_nonneg_left b m.1).trans_eq (by ring))

theorem exponential_error {n : ι → ℕ} (h : Tendsto n l atTop) :
    Tendsto (fun i => 4*exp (-(n i:ℝ)^4)) l (𝓝 0) := by
  have a := (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp h)
  have g := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp a)
  simpa [Function.comp_def] using g.const_mul 4

#print axioms XuGap.MagneticGrid.WilsonPatch.error_transfer
#print axioms XuGap.MagneticGrid.WilsonPatch.error_iff
#print axioms XuGap.MagneticGrid.WilsonPatch.exponential_error

end XuGap.MagneticGrid.WilsonPatch
