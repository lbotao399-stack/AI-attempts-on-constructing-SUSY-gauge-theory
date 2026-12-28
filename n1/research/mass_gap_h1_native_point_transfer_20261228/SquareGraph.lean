import D4Bridge.LinearWindows

/-! The polynomial estimates hold on the whole original sequence. Only
the order-one improvement uses membership in the ultrafilter. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H)
    (e : ℕ → ℝ) (D : ℕ → ℕ → ℕ → H →L[ℂ] H)
    (he : ∀ i, 0 < e i)
    {C : ℝ} {p : ℕ} (hD : Raw S e D C p)
    (U : Ultrafilter ℕ)

theorem square_graph (h : SquareOrder S e D U) (f : SpaceTest) (hf : LocalTest 1 f) :
    EnergyRegular (actualN (actualJointSpectrum U S e (fun i => (he i).le) he))
      (nativeFieldAct U S e (fun i => (he i).le) he (blocks S e D he hD f)
        p (rapid_rows S e D he hD f)) := by
  let B (r : ℕ) := blocks S e D he hD (timeChain f r)
  exact nativeTimeFamily_regular U S e (fun i => (he i).le) he B (fun _ => p)
    (fun r => rapid_rows S e D he hD (timeChain f r))
    (fun r => tested_moment S e D he hD (timeChain f r))
    (fun r => linear_windows S e D he hD U h _ (timeChain_local hf r))

include hD in
theorem identified_graph (h : SquareOrder S e D U) (f : SpaceTest) (hf : LocalTest 1 f)
    (B : NativeCutBlocks S e) (hB : ∀ N : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ j k i,
      ‖nativeWindowData S e B j k i‖ ≤ A*(1+(j:ℝ)+k)^p/(1+|(j:ℝ)-k|)^N)
    (idB : ∀ l m i v, B.data l m i v = sample S e D f l m i v) :
    EnergyRegular (actualN (actualJointSpectrum U S e (fun i => (he i).le) he))
      (nativeFieldAct U S e (fun i => (he i).le) he B p hB) := by
  have eq : B = blocks S e D he hD f := by
    have ht : B.data = sample S e D f := by
      funext l m i
      exact ContinuousLinearMap.ext (idB l m i)
    cases B
    simp only [NativeCutBlocks.data] at ht
    subst_vars
    rfl
  subst B
  exact square_graph S e D he hD U h f hf

#print axioms XuGap.NativeSchwartz.square_graph
#print axioms XuGap.NativeSchwartz.identified_graph
end XuGap.NativeSchwartz
