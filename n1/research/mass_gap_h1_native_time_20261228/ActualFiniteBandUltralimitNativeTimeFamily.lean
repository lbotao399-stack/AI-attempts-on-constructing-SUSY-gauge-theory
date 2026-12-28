import XuGap.ActualFiniteBandUltralimitNativeTime
import XuGap.ActualTimeFamilyRegular
import XuGap.ActualFiniteBandUltralimitNativeLinearGraph
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (hp : ∀ n, 0 < e n)
    (B : ℕ → NativeCutBlocks S e) (p : ℕ → ℕ)
    (hB : ∀ r N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e (B r) j k i‖ ≤ C*(1+(j:ℝ)+k)^(p r)/(1+|(j:ℝ)-k|)^N)

theorem nativeTimeFamily_regular
    (hder : ∀ r l m i, S.read (auxSymbol (actualPlateauMoment l) (e i)) * (B r).data l m i -
      (B r).data l m i * S.read (auxSymbol (actualPlateauMoment m) (e i)) = (B (r+1)).data l m i)
    (hstrong : ∀ r, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k, ∀ᶠ i in (U : Filter ℕ),
      ‖nativeWindowData S e (B r) j k i‖ ≤ C*(1+(j:ℝ)+k)/(1+|(j:ℝ)-k|)^3) :
    EnergyRegular (actualN (actualJointSpectrum U S e he hp))
      ((nativeActualRapidMapFromWindows U S e he (B 0) hp (p 0) (hB 0)).linear
      (actualJointSpectrum U S e he hp).resolution) := by
  let T := actualJointSpectrum U S e he hp
  let A (r : ℕ) := nativeActualRapidMapFromWindows U S e he (B r) hp (p r) (hB r)
  change EnergyRegular (actualN T) ((A 0).linear T.resolution)
  apply actualTimeFamily_regular T A
  · intro r
    exact nativeTime_exact U S e he hp (B r) (B (r+1)) (p r) (p (r+1)) (hB r) (hB (r+1)) (hder r)
  · intro r
    obtain ⟨C,hC,hstrong⟩ := hstrong r
    refine ⟨8*C,by positivity,fun x => ?_⟩
    exact nativeActualRapidMap_linear_graph U S e he (B r) hp (p r) (hB r) C hC hstrong x

#print axioms XuGap.ActualUltraPreHilbert.nativeTimeFamily_regular
end ActualUltraPreHilbert
end XuGap
