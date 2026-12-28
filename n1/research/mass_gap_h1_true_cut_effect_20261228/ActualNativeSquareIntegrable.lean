import XuGap.ActualNativeSquareAverage
import XuGap.ActualSpatialQuadratic
import XuGap.ActualNativeFormalAdjoint
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (hp : ∀ i, 0 < e i)
    (m : ℕ) (u : ActualUltraPreHilbert U S e he)
    (hu : ∀ i, S.cut (e i*m) (u.seq.val i)=u.seq.val i)
    (B D : NativeCutBlocks S e) (p q : ℕ)
    (hB : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e B j k i‖ ≤ C*(1+(j:ℝ)+k)^p/(1+|(j:ℝ)-k|)^N)
    (hD : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e D j k i‖ ≤ C*(1+(j:ℝ)+k)^q/(1+|(j:ℝ)-k|)^N)
include hB in
theorem actualNativeProductOrbit_integrable (R : NativeBoundedMap S e)
    (hTail : ∃ C : ℝ, 0 ≤ C ∧ ∀ n i,
      ‖(nativePlateauProductBlock S e B D m n m).data i-R.data i‖ ≤ C/(1+(n:ℝ)))
    (hAdj : ∀ x y : (actualJointSpectrum U S e he hp).resolution.smooth,
      ⟪(nativeFieldAct U S e he hp B p hB x:Hilbert U S e he),(y:Hilbert U S e he)⟫_ℂ =
      ⟪(x:Hilbert U S e he),(nativeFieldAct U S e he hp D q hD y:Hilbert U S e he)⟫_ℂ)
    (μ : Measure FourMomentum) [IsProbabilityMeasure μ] :
    Integrable (fun z => ‖nativeFieldAct U S e he hp D q hD (nativeOrbitSmooth U S e he hp m u hu (-z))‖^2) μ := by
  let T := actualJointSpectrum U S e he hp
  have hi := actualSpatialMatrix_integrable T (R.limit U S e he) μ (embed U S e he u)
  apply hi.re.congr
  filter_upwards with z
  change (⟪T.U (-z) (embed U S e he u),R.limit U S e he (T.U (-z) (embed U S e he u))⟫_ℂ).re = _
  rw [show T.U (-z) = scaledTranslation U S e he (-z) from actualJointSpectrum_translation U S e he hp (-z)]
  change (nativeActualOrbitMatrix U S e he R u z).re = _
  rw [actualNativeProductOrbit_eq U S e he hp m u hu B D p q hB hD R hTail hAdj]
  rfl

#print axioms XuGap.ActualUltraPreHilbert.actualNativeProductOrbit_integrable
end ActualUltraPreHilbert
end XuGap
