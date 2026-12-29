import EnergyWindow
import EnergyDensity

/-!
# A flat band and boost covariance exclude all remaining null sets
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open XuGap
namespace GoT.Energy

open TopologicalSpace
variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [Group L] [TopologicalSpace L] [SeparableSpace L]

theorem off_ground (A : LorentzAction S L) {s : Set ℝ} (hs : MeasurableSet s)
    {e : ℝ} (he : 0 < e) (flat : S.cut e = S.cut 0) (h0 : 0 ∉ s)
    (hz : volume (s ∩ Ioi e) = 0) (x : H) : S.μ x (Prod.fst ⁻¹' s) = 0 := by
  have high := A.energy_null (hs.inter measurableSet_Ioi) hz (fun h => h0 h.1) x
  have low := (flat_iff S he.le).mp flat x
  have f : ∀ᵐ p ∂S.μ x, p ∉ Prod.fst ⁻¹' s := by
    filter_upwards [S.ae_jointSupport x, compl_mem_ae_iff.mpr low, compl_mem_ae_iff.mpr high] with p hp hl hh
    intro ps
    have pos := lt_of_le_of_ne ((norm_nonneg _).trans (S.support_future p hp))
      (show 0 ≠ p.1 by intro k;exact h0 (k.symm ▸ (show p.1 ∈ s from ps)))
    rcases le_or_gt p.1 e with q|q
    · exact hl ⟨pos,q⟩
    · exact hh ⟨ps,q⟩
  rw [ae_iff] at f
  simpa only [not_not] using f

#print axioms GoT.Energy.off_ground
end GoT.Energy
