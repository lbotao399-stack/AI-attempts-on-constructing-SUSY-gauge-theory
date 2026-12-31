import PatchGap.Cluster
import PatchGap.Stationary
import PatchGap.Root

/-! The analytic solution is the original rooted global minimizer for every paired input in a fixed-patch neighborhood. This argument also excludes competing distant minima. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open Filter Topology
open scoped ContDiff
open ActualU1GaugeAdmissionU01
variable {S : Type} [Fintype S]

def frame (r : S) (M : Pairs S) := HeldChart.link ∘ angles r M

theorem frame_origin (r : S) : frame r 0 = 1 := by
  funext x
  simp [frame,angles_zero,HeldChart.link_zero]

theorem match_min (r : S) : ∀ᶠ M in 𝓝 (0 : Pairs S), ∀ h, h r = 1 →
    minimal M h → paired M → frame r M = h := by
  let l := fun h : S → SU2 => fun x => HeldChart.logarithm (fundamental (h x))
  have val : l 1 = 0 := by
    funext x
    simp [l,fund_one,HeldChart.log_one]
  have cl : Continuous l := continuous_pi fun x =>
    HeldChart.smooth_log.continuous.comp (HeldChart.continuous_input.comp (continuous_apply x))
  have t : Tendsto (fun p : Pairs S × (S → SU2) => (p.1,l p.2))
      (𝓝 (0,1)) (𝓝 0) := by
    have c : Continuous (fun p : Pairs S × (S → SU2) => (p.1,l p.2)) :=
      continuous_fst.prodMk (cl.comp continuous_snd)
    simpa only [val,Prod.mk_zero_zero] using c.tendsto (0,1)
  have u : ∀ᶠ p : Pairs S × (S → SU2) in 𝓝 (0,1), ∀ x, HeldChart.link (l p.2 x) = p.2 x := by
    refine eventually_all.mpr fun x => ?_
    have c : Continuous (fun p : Pairs S × (S → SU2) => p.2 x) :=
      (continuous_apply x).comp continuous_snd
    have k : Tendsto (fun p : Pairs S × (S → SU2) => p.2 x) (𝓝 (0,1)) (𝓝 (1:SU2)) :=
      c.tendsto _
    exact k.eventually HeldChart.link_log
  have e : ∀ᶠ M in 𝓝 (0 : Pairs S), ∀ h, h r = 1 → minimal M h →
      (paired M → frame r M = h) := by
    refine (cluster r (p := fun p => p.2 r = 1 → minimal p.1 p.2 → paired p.1 → frame r p.1 = p.2) ?_).mono fun _ a h re mm => a h re mm re mm
    filter_upwards [t.eventually (recover_angles r),u] with p a b re mm hp
    have b' : HeldChart.link ∘ l p.2 = p.2 := funext b
    have eq := a (root_stationary r (v := l p.2)
      (by simp [l,re,fund_one,HeldChart.log_one]) hp (by rw [b']; exact mm))
    exact (congrArg (fun s => HeldChart.link ∘ s) eq).trans b'
  exact e

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.frame
#print axioms XuGap.PatchGap.frame_origin
#print axioms XuGap.PatchGap.match_min
