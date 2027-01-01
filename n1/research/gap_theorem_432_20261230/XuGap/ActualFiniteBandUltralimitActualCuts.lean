import XuGap.ActualFiniteBandUltralimitJointSpectrum
import XuGap.ActualFiniteBandUltralimitSpectralSandwich

/-! Apply the exact spectral sandwich and core identity to the actual
constructed joint spectrum without a new spectral-realization premise. -/

noncomputable section

open Filter Topology Set Metric

open scoped InnerProductSpace ComplexConjugate ENNReal

namespace XuGap

namespace ActualUltraPreHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)

theorem actualJointSpectrum_cut_sandwich (hp : ∀ n, 0 < e n)
    (L δ : ℝ) (hL : 0 ≤ L) (hδ : 0 < δ) :
    (actualJointSpectrum U S e he hp).cut L * scaledCut U S e he L hL = scaledCut U S e he L hL ∧
      scaledCut U S e he L hL * (actualJointSpectrum U S e he hp).cut L = scaledCut U S e he L hL ∧
      scaledCut U S e he (L+δ) (by linarith) * (actualJointSpectrum U S e he hp).cut L =
        (actualJointSpectrum U S e he hp).cut L ∧
      (actualJointSpectrum U S e he hp).cut L * scaledCut U S e he (L+δ) (by linarith) =
        (actualJointSpectrum U S e he hp).cut L := by
  let T := actualJointSpectrum U S e he hp
  have hr := actualJointSpectrum_continuous U S e he hp
  have hrev := actualAuxCut_sandwich_reverse U S e he T hr L δ hL hδ hp
  exact ⟨actualAuxCut_left_sandwich U S e he T hr L hL hp,hrev.1,
    actualAuxCut_right_sandwich U S e he T hr L δ hL hδ hp,hrev.2⟩

end ActualUltraPreHilbert

end XuGap
