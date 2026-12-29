import ProbeLimit
import OptimalMass

/-!
# Effective mass from the measured diagonal

The finite time values give upper bounds. Their convergence does not
give a lower bound at any finite time. The nonzero assumption excludes
the zero quotient of a purely ground space.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {S : JointSpectrum H} {v : H}

def JointSpectrum.effectiveMass (S : JointSpectrum H) (v : H) (n : ℕ) : ℝ :=
  -Real.log (S.readRatio v n) / 2

theorem JointSpectrum.ratio_pos (hv : v ∈ S.bottomProbes)
    (pos : 0 < ‖S.buffer - S.cut 0‖) (n : ℕ) : 0 < S.readRatio v n := by
  have active := JointSpectrum.probe_active hv pos
  exact div_pos (S.reading_pos v active (n+1)) (S.reading_pos v active n)

theorem JointSpectrum.mass_antitone (hv : v ∈ S.bottomProbes)
    (pos : 0 < ‖S.buffer - S.cut 0‖) : Antitone (S.effectiveMass v) := by
  intro i j hij
  have mono := S.ratio_monotone v (JointSpectrum.probe_active hv pos)
  exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log
    (JointSpectrum.ratio_pos hv pos i) (mono hij))) (by norm_num : (0:ℝ) ≤ 2)

theorem JointSpectrum.mass_limit (hv : v ∈ S.bottomProbes)
    (pos : 0 < ‖S.buffer - S.cut 0‖) :
    Tendsto (S.effectiveMass v) atTop (𝓝 (-Real.log ‖S.buffer - S.cut 0‖)) := by
  have h := ((JointSpectrum.probe_ratio_limit hv pos).log
    (sq_pos_of_pos pos).ne').neg.div_const 2
  rw [Real.log_pow] at h
  convert h using 2
  norm_num
  ring

theorem JointSpectrum.mass_upper (hv : v ∈ S.bottomProbes)
    (pos : 0 < ‖S.buffer - S.cut 0‖) (n : ℕ) :
    -Real.log ‖S.buffer - S.cut 0‖ ≤ S.effectiveMass v n :=
  le_of_tendsto (JointSpectrum.mass_limit hv pos)
    ((eventually_ge_atTop n).mono (fun _ hn => JointSpectrum.mass_antitone hv pos hn))

theorem JointSpectrum.mass_gap_iff (hv : v ∈ S.bottomProbes)
    (pos : 0 < ‖S.buffer - S.cut 0‖) :
    (∃ d : ℝ, 0 < d ∧ S.cut d = S.cut 0) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n in atTop, ε ≤ S.effectiveMass v n := by
  rw [S.gap_iff_buffer]
  constructor
  · intro gap
    exact ⟨_,neg_pos.mpr (Real.log_neg pos gap),
      (Eventually.of_forall (JointSpectrum.mass_upper hv pos)).frequently⟩
  rintro ⟨ε,he,h⟩
  by_contra! hg
  have lim := (JointSpectrum.mass_limit hv pos).eventually
    (gt_mem_nhds ((neg_nonpos.mpr (Real.log_nonneg hg)).trans_lt he))
  obtain ⟨_,ha,hb⟩ := (h.and_eventually lim).exists
  exact (not_lt_of_ge ha) hb

#print axioms XuGap.JointSpectrum.effectiveMass
#print axioms XuGap.JointSpectrum.ratio_pos
#print axioms XuGap.JointSpectrum.mass_antitone
#print axioms XuGap.JointSpectrum.mass_limit
#print axioms XuGap.JointSpectrum.mass_upper
#print axioms XuGap.JointSpectrum.mass_gap_iff
end XuGap
