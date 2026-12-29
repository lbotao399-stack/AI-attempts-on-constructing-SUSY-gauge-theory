import EffectiveMass

/-!
# One probe replaces all local word tests at each proposed rate
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]


variable {ι L : Type*} [CompleteSpace H] [Group L] [TopologicalSpace L]
    {S : JointSpectrum H} (Z : ContinuumSector S L ι)

theorem ContinuumSector.one_probe_iff {v : H} (hv : v ∈ S.bottomProbes)
    {e : ℝ} (he : 0 < e) : Z.wordDecay e ↔ S.denseRead {v} e :=
  (Z.word_iff_step he).trans (JointSpectrum.single_rate hv).symm

include Z in
theorem ContinuumSector.one_probe_mass_iff {v : H} (hv : v ∈ S.bottomProbes)
    {e : ℝ} (he : 0 < e) :
    S.denseRead {v} e ↔ ∀ p ∈ jointSupport S.μ,
      p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 :=
  (Z.one_probe_iff hv he).symm.trans (Z.word_iff_mass he)

#print axioms XuGap.ContinuumSector.one_probe_iff
#print axioms XuGap.ContinuumSector.one_probe_mass_iff
end XuGap
