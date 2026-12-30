import GoT.Compat

/-! # Exponentially separated radii for the anomaly test -/

noncomputable section
open Filter Topology

namespace SectorGap.Probe

def radius (m : ℕ) := Real.exp (-(m : ℝ))

theorem positive (m : ℕ) : 0 < radius m := Real.exp_pos _

theorem towards : Tendsto radius atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2
    ⟨Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop),
      Eventually.of_forall positive⟩

end SectorGap.Probe

#print axioms SectorGap.Probe.positive
#print axioms SectorGap.Probe.towards
