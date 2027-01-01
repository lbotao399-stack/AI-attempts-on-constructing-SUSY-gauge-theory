import TargetContactJets.Anchor

/-! One compact cutoff works at every order and frequency, including the singleton at frequency zero. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
open Step16Joint
variable {n : ℕ}
def coverBump (n : ℕ) : ContDiffBump (0 : Local n) := ⟨2,3,by norm_num,by norm_num⟩

def probe (p : Chart (4*n)) : Local n → ℂ := ⇑(coverBump n) • anchored p

theorem probe_smooth (p : Chart (4*n)) : ContDiff ℝ ∞ (probe p) :=
  (coverBump n).contDiff.smul (smooth_anchored p)

theorem probe_compact (p : Chart (4*n)) : HasCompactSupport (probe p) :=
  (coverBump n).hasCompactSupport.smul_right

theorem near_diagonal (p : Chart (4*n)) (x : Chart 4) :
    probe p =ᶠ[𝓝 (together n x)] anchored p := by
  by_cases i : x ∈ tsupport (approx (0 : Chart 4) 0)
  · rw [approx,ContDiffBump.tsupport_normed_eq,Metric.mem_closedBall,dist_zero_right] at i
    have w : together n x ∈ Metric.ball 0 (coverBump n).rIn := by
      rw [Metric.mem_ball,dist_zero_right]
      have e : ‖together n x‖ ≤ ‖x‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => norm_le_pi_norm x _
      norm_num [coverBump,bump] at i ⊢
      linarith
    filter_upwards [(coverBump n).eventuallyEq_one_of_mem_ball w] with y a
    change coverBump n y = 1 at a
    change coverBump n y • anchored p y = anchored p y
    rw [a,one_smul]
  · have g := notMem_tsupport_iff_eventuallyEq.mp i
    have r : Tendsto (anchor n) (𝓝 (together n x)) (𝓝 x) := by
      simpa only [anchor_project] using (anchor_continuous n).continuousAt
        (x:=together n x) |>.tendsto
    filter_upwards [g.comp_tendsto r] with y a
    change approx (0 : Chart 4) 0 (anchor n y) = 0 at a
    change coverBump n y • anchored p y = anchored p y
    simp only [anchored,a,zero_smul,smul_zero]

theorem read_probe (u : Data d) (i : ι) (h : ℤ) (p : Chart (4*d i)) :
    diagonal u i h (probe p) = cut u i h p := by
  have s : ∀ x : Chart 4, sample u i h (probe p) x =
      approx (0 : Chart 4) 0 x • cut u i h p := by
    intro x
    rw [sample_congr _ _ _ (near_diagonal p x)]
    exact (sample_anchor u i h x (g:=approx (0 : Chart 4) 0)
      (f:=fun y => Complex.exp (phaseMap p y))
      (bump _ _).contDiff_normed (phaseMap p).contDiff.cexp).trans
        (congrArg _ (symbol u i h p x))
  simp only [diagonal,s]
  exact (bump _ _).integral_normed_smul volume _

end
end TargetContactJets

#print axioms TargetContactJets.coverBump
#print axioms TargetContactJets.probe
#print axioms TargetContactJets.probe_smooth
#print axioms TargetContactJets.probe_compact
#print axioms TargetContactJets.near_diagonal
#print axioms TargetContactJets.read_probe
