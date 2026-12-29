import XuGap.NativeGWActualPairRoster947
import XuGap.NativePairTerminalRoster947
import XuGap.NativePairMarginalIntegral947

/-! Complete the missing import of NativeGWActualPairPhysicalPatch947.
Only the scalar sum of the measured marginals is integrated. -/
namespace XuGap.NativeGWActualPairTerminalPatch947
noncomputable section
open scoped BigOperators Matrix InnerProductSpace
open MeasureTheory
open XuGap.NativeGWActualPairedKernel947 XuGap.NativeGWActualAntiunitary947
open XuGap.NativeActualEucFieldCore947 XuGap.NativePairProfileRead947
open XuGap.NativeReflectedGrid947 XuGap.ActualNativeQColor
open XuGap.NativeGWMatrixProjection947 XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativePhysicalSignJ XuGap.ActualNativeQuaternionicMatrix
open XuGap.ActualU2QuaternionicBasis

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

theorem actual_terminal_patch_roster {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) [IsFiniteMeasure μ] (A : Set X) (hA : MeasurableSet A)
    (n r : ℕ) [NeZero n] (F : X → Matrix (FullIndex n) (FullIndex n) ℂ)
    (C h w0 ε : ℝ) (w0p : 0 < w0)
    (hF : ∀ U ∈ A, jReal (jMatrix n) (F U))
    (hRank : ∀ U ∈ A, Module.finrank ℂ (kernel n (F U)) = 4)
    (hcap : ∀ U ∈ A, ∀ z ∈ kernel n (F U), ‖z‖ = 1 → ∀ x : Grid n,
      ‖(fieldHilbertEuc n).symm z x‖ ≤ C*h^2)
    (f g : I → Grid n → ℝ) (hf : ∀ i x, 0 ≤ f i x) (hg : ∀ i x, 0 ≤ g i x)
    (hcover : ∀ x y, XuGap.NativePairTorusCount947.safePair n r x y = true →
      1 ≤ ∑ i, f i x * g i y)
    (hloss : 4*C^4*h^8*((n^4*((2*r)^4+4*(2*r+2)*n^3) : ℕ) : ℝ) ≤ 1/2)
    (K : I → X → ℝ) (hInt : ∀ i, Integrable (K i) μ)
    (hNon : ∀ᵐ U ∂μ, ∀ i, 0 ≤ K i U)
    (hmarked : ∀ U ∈ A, ∀ u v : PiLp 2 (fun _ : Grid n => SC),
      GoodPairs (@nativeJ n _) (kernel n (F U))
        [(fieldHilbertEuc n u,-nativeJ (fieldHilbertEuc n u)),
         (fieldHilbertEuc n v,-nativeJ (fieldHilbertEuc n v))] →
      ∃ w : ℝ, ∃ e : I → ℝ, w0 ≤ w ∧
        (∀ i, K i U = w * ((profilePairRead u v (f i) (g i)).re + e i)) ∧
        (∀ i, |e i| ≤ ε))
    (hsmall : (Fintype.card I : ℝ)*ε ≤ 1/2) :
    w0 * μ.real A ≤ ∑ i, ∫ U, K i U ∂μ := by
  apply XuGap.NativePairMarginalIntegral947.compensated_roster_patch μ A hA K w0 w0p hInt hNon
  intro U hU
  obtain ⟨u,v,pairs,mass⟩ :=
    XuGap.NativeGWActualPairRoster947.actual_rank4_safe_profile_roster n r (F U)
      (hF U hU) (hRank U hU) C h (hcap U hU) f g hf hg hcover hloss
  obtain ⟨w,e,hw,hK,he⟩ := hmarked U hU u v pairs
  exact XuGap.NativePairTerminalRoster947.terminal_roster_lower
    (fun i => (profilePairRead u v (f i) (g i)).re) e (fun i => K i U)
    w w0 ε w0p.le hw hK mass he hsmall

end
end XuGap.NativeGWActualPairTerminalPatch947
#print axioms XuGap.NativeGWActualPairTerminalPatch947.actual_terminal_patch_roster
