import Step05ActualNativeFixedColorCompactOrder432
import Step05ActualNativeLocalBothCompositionPrice432

/-! Actual fixed compact signed exp composed with a genuine weak
frame chart at an arbitrary point in its fixed unit-color ball.
All finite orders K have a single fixed outer price; zero-order
unit operator norm is retained exactly. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeAdjointPathLipschitz851
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix.Norms.L2Operator BigOperators ContDiff Topology

theorem rawTopNativeFixedColorComposeOrder432(K:ℕ):
    ∃C:ℝ,1≤C∧∀(E:Type)[NormedAddCommGroup E][NormedSpace ℝ E],
      ∀(f:E→(Fin 3→ℝ))(x:E)(s:Bool),‖f x‖≤1→ContDiffAt ℝ K f x→∀D:ℝ,1≤D→
      (∀ i : ℕ, 1 ≤ i → i ≤ K → ‖iteratedFDeriv ℝ i f x‖≤D^i)→
      ContDiffAt ℝ K (rawTopNativeFixedColorFactor432 s∘f) x∧
      ∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k (rawTopNativeFixedColorFactor432 s∘f) x‖≤(C*D)^k:=by
  obtain ⟨B,hB,hColor⟩:=rawTopNativeFixedColorCompactOrder432 K
  let C:ℝ:=K.factorial*B^K
  have hC:1≤C:=by
    have hK:(1:ℝ)≤K.factorial:=by exact_mod_cast Nat.factorial_pos K
    exact one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hB)
  refine ⟨C,hC,?_⟩
  intro E _ _ f x s hBall hf D hD hJet
  have hg:ContDiffAt ℝ K (rawTopNativeFixedColorFactor432 s) (f x):=(rawTopNativeFixedColorFactorSmooth432 s).contDiffAt.of_le (by simp)
  refine ⟨hg.comp x hf,?_⟩
  intro k hk
  by_cases hk0:k=0
  · subst k
    simpa only [norm_iteratedFDeriv_zero,Function.comp_apply,pow_zero] using hColor s 0 hk (f x) hBall
  have hOuter(i:ℕ)(hi:i≤k):‖iteratedFDeriv ℝ i (rawTopNativeFixedColorFactor432 s) (f x)‖≤B^K:=
    (hColor s i (hi.trans hk) (f x) hBall).trans (pow_le_pow_right₀ hB (hi.trans hk))
  have hPrice:=rawTopNativeLocalBothCompositionPrice432 f (rawTopNativeFixedColorFactor432 s) x k
    (hf.of_le (by exact_mod_cast hk)) (hg.of_le (by exact_mod_cast hk)) (B^K) D hOuter
    (fun i hi hik=>hJet i hi (hik.trans hk))
  have hfac:(k.factorial:ℝ)≤K.factorial:=by exact_mod_cast Nat.factorial_le hk
  have hK1:1≤k:=by omega
  calc
    _≤k.factorial*B^K*D^k:=hPrice
    _≤C*D^k:=by unfold C;gcongr
    _≤C^k*D^k:=mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hC hK1) (by positivity)
    _=(C*D)^k:=(mul_pow C D k).symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFixedColorComposeOrder432
