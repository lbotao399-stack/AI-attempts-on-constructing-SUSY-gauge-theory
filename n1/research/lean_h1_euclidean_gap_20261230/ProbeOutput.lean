import StrictFinite
import ProbeRate

/-!
# A dense set of probes for the optimal invariant mass

Both positivity and a nontrivial complement to the ground space are
visible in the hypotheses. The first can come from the H1 reduction.
-/
noncomputable section
open Filter Topology Set TopologicalSpace
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]


variable {ι L : Type*} [CompleteSpace H] [Group L] [TopologicalSpace L]
    {S : JointSpectrum H} (Z : ContinuumSector S L ι)

/-- The conclusion keeps a single set of vectors for every tested rate.
The largest admissible rate is attained as a bound but never at finite
time as a measured effective mass. -/
def ContinuumSector.probeOutput (Z : ContinuumSector S L ι) : Prop :=
  let e := -Real.log ‖S.buffer - S.cut 0‖
  IsGreatest {d : ℝ | 0 < d ∧ ∀ p ∈ jointSupport S.μ,
    p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2} e ∧
  S.cut e = S.cut 0 ∧ Z.wordDecay e ∧ Dense S.bottomProbes ∧
  ∀ v ∈ S.bottomProbes,
    (∀ d : ℝ, 0 < d → (Z.wordDecay d ↔ S.denseRead {v} d)) ∧
    (∀ n, 0 < S.evenReading v n) ∧
    (∀ n, e < S.effectiveMass v n) ∧
    Antitone (S.effectiveMass v) ∧
    Tendsto (S.effectiveMass v) atTop (𝓝 e)

theorem ContinuumSector.probe_output [SeparableSpace L] (pos : 0 < ‖S.buffer - S.cut 0‖)
    (gap : ‖S.buffer - S.cut 0‖ < 1) : Z.probeOutput := by
  obtain ⟨opt,flat,_⟩ := Z.optimal_mass pos gap
  obtain ⟨he,mass⟩ := opt.1
  refine ⟨opt,flat,(Z.word_iff_mass he).mpr mass,S.bottom_dense,fun v hv =>
    ⟨fun _ hd => Z.one_probe_iff hv hd,S.reading_pos v (JointSpectrum.probe_active hv pos),
      JointSpectrum.strict_finite_mass hv pos ?_,JointSpectrum.mass_antitone hv pos,
      JointSpectrum.mass_limit hv pos⟩⟩
  simpa only [flat, sub_self, ContinuousLinearMap.zero_apply, norm_zero, zero_pow
    (by decide : 2 ≠ 0)] using S.edgeReading_limit he mass v

#print axioms XuGap.ContinuumSector.probeOutput
#print axioms XuGap.ContinuumSector.probe_output
end XuGap
