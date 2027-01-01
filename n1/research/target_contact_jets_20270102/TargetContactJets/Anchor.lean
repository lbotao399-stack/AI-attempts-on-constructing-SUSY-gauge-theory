import TargetContactJets.Normal
import TargetContactJets.Bump

/-! Multiplication by an arbitrary smooth function of the anchor is of order zero in all normal directions. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
open Step16Joint
variable {n : ℕ}
theorem anchor_smooth (n : ℕ) : ContDiff ℝ ∞ (anchor n) :=
  contDiff_pi.mpr fun _ => contDiff_apply ℝ ℝ _

theorem sample_anchor (u : Data d) (i : ι) (h : ℤ) (x : Chart 4)
    {g : Chart 4 → ℝ} {f : Local (d i) → ℂ}
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) :
    sample u i h (fun y => g (anchor (d i) y) • f y) x = g x • sample u i h f x := by
  have s : ContDiff ℝ ∞ (slice x f) :=
    hf.comp (contDiff_const.add (moving (d i)).contDiff)
  have r : slice x (fun y => g (anchor (d i) y) • f y) = g x • slice x f := by
    ext y
    simp only [slice,anchor_fixed,Pi.smul_apply]
  unfold sample
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
  rw [← on_slice a x (f:=fun y => g (anchor (d i) y) • f y) ((hg.comp (anchor_smooth _)).smul hf),
    ← on_slice a x hf,r,iteratedFDeriv_const_smul_apply (contDiff_infty.mp s k).contDiffAt,
    smul_apply,mul_smul_comm]

def anchored (p : Chart (4*n)) (y : Local n) :=
  approx (0 : Chart 4) 0 (anchor n y) • Complex.exp (phaseMap p y)

theorem smooth_anchored (p : Chart (4*n)) : ContDiff ℝ ∞ (anchored p) :=
  (((bump (0 : Chart 4) 0).contDiff_normed (μ:=volume)).comp (anchor_smooth _)).smul
    (phaseMap p).contDiff.cexp

end
end TargetContactJets

#print axioms TargetContactJets.anchor_smooth
#print axioms TargetContactJets.sample_anchor
#print axioms TargetContactJets.anchored
#print axioms TargetContactJets.smooth_anchored
