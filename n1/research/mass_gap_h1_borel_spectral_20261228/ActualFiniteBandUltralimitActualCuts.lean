import XuGap.ActualFiniteBandUltralimitSpectralCore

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

theorem actualJointSpectrum_core_eq (hp : ∀ n, 0 < e n) (x : Hilbert U S e he) :
    (∃ n : ℕ, scaledCut U S e he n (Nat.cast_nonneg n) x = x) ↔
      ∃ n : ℕ, (actualJointSpectrum U S e he hp).cut n x = x :=
  actualAuxCut_core_eq U S e he (actualJointSpectrum U S e he hp)
    (actualJointSpectrum_continuous U S e he hp) hp x


end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.actualJointSpectrum_cut_sandwich
#print axioms XuGap.ActualUltraPreHilbert.actualJointSpectrum_core_eq
end XuGap
