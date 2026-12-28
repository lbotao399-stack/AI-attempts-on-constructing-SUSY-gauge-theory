import XuGap.ActualWardLocalityParity
import XuGap.ActualOriginalLocalLinearWard
noncomputable section
open Set Metric
namespace XuGap
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R:UnitResolution H} (F:ContinuumFields R ι)
theorem actualWardLocality_localLinear (w:WardLocality F) (z:ℂ) (O:Set Momentum)
    (q:Bool) (j:ι) (k:SpaceTest)
    (hk:HasCompactSupport (⇑k:Momentum→ℂ)) (hs:tsupport k⊆O) (hp:F.parity j=q) :
    gradedDiff (F.susy.spin z) (F.smear j k).act q∈actualLocalLinearRow F O (!q) := by
  rw [← hp]
  exact w.paritySpan F z O j k hk hs
theorem actualWardLocality_scaledRoster (w:WardLocality F) (e:ℕ→ℝ) :
    ∀ n:ℕ,∀ x:Momentum,∀ z:ℂ,∀ q:Bool,∀ j:ι,∀ k:SpaceTest,
      HasCompactSupport (⇑k:Momentum→ℂ)→tsupport k⊆closedBall x (4*(e n)⁻¹)→F.parity j=q →
      gradedDiff (F.susy.spin z) (F.smear j k).act q∈actualLocalLinearRow F (closedBall x (4*(e n)⁻¹)) (!q) :=
  fun n x z=>actualWardLocality_localLinear F w z (closedBall x (4*(e n)⁻¹))
#print axioms XuGap.actualWardLocality_localLinear
#print axioms XuGap.actualWardLocality_scaledRoster
end XuGap
