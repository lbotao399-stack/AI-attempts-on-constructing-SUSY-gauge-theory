import ActualBoundedDeficitCalibration432
import Mathlib.Topology.Sequences

open Filter Topology Set
namespace ActualBoundedDeficitCalibration432

/-- Compactness of the simultaneously measured action and mass
coefficients along a hypothetical uniformly negative energy sequence.
The fixed positive intervals are derived, not input. -/
theorem compact_bad_pair {a m e:ℕ→ℝ} {c M ε:ℝ}
    (hc:0<c) (hε:0<ε)
    (ha:∀ n,c≤a n) (hm:∀ n,|m n|≤M)
    (he:∀ n,e n= -m n/a n) (hbad:∀ n,e n< -ε) :
    ∃ u:ℕ→ℕ,StrictMono u ∧ ∃ a0 m0:ℝ,c≤a0 ∧ ε*c≤m0 ∧
      Tendsto (a∘u) atTop (𝓝 a0) ∧ Tendsto (m∘u) atTop (𝓝 m0) := by
  let K:Set (ℝ×ℝ):=Icc c (M/ε) ×ˢ Icc (ε*c) M
  have hK:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  have hb(n:ℕ):(a n,m n)∈K := by
    obtain ⟨h1,h2,h3,h4⟩:=bad_energy_bounds hc hε (ha n) (hm n) (he n) (hbad n)
    exact ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
  obtain ⟨z,hz,u,hu,hlim⟩:=hK.tendsto_subseq hb
  refine ⟨u,hu,z.1,z.2,hz.1.1,hz.2.1,?_,?_⟩
  · simpa only [Function.comp_def, Prod.fst, Prod.snd] using (continuous_fst.tendsto z).comp hlim
  · simpa only [Function.comp_def, Prod.fst, Prod.snd] using (continuous_snd.tendsto z).comp hlim

end ActualBoundedDeficitCalibration432
#print axioms ActualBoundedDeficitCalibration432.compact_bad_pair
