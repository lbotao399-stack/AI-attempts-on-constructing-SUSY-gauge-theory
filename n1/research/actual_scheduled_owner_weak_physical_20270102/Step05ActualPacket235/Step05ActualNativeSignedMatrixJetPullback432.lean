import Step05ActualNativeMat2StarCLM432
import Step05ActualNativeDescriptorUniformJet432
import Step05ActualNativeLocalOccurrencePullback432

/-! Fixed actual color group reads and matrix adjoint pullback preserve
uniform derivative prices on arbitrary joint input. The inverse of
an original SU2 factor is the actual matrix adjoint, not a fitted
matrix inverse, and the CLM field coordinate projections cost ≤1. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix.Norms.L2Operator ContDiff Topology

def rawTopNativeFixedColorJetConst432:ℝ:=1+∑s:Bool,∑k:Fin 5,‖iteratedFDeriv ℝ k.val (rawTopNativeFixedColorFactor432 s) 0‖

theorem rawTopNativeFixedColorJetConstOne432:1≤rawTopNativeFixedColorJetConst432:=by
  unfold rawTopNativeFixedColorJetConst432
  linarith [show 0≤∑s:Bool,∑k:Fin 5,‖iteratedFDeriv ℝ k.val (rawTopNativeFixedColorFactor432 s) 0‖ by positivity]

theorem rawTopNativeFixedColorJetPullback432 {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
    (P:E→L[ℝ](Fin 3→ℝ))(hP:‖P‖≤1)(s:Bool)(k:ℕ)(hk1:1≤k)(hk4:k≤4):
    ‖iteratedFDeriv ℝ k (rawTopNativeFixedColorFactor432 s∘P) 0‖≤rawTopNativeFixedColorJetConst432^k:=by
  refine (rawTopNativeLocalLinearJetNorm432 P hP _ k ((rawTopNativeFixedColorFactorSmooth432 s).of_le (by simp)).contDiffAt).trans ?_
  let j:Fin 5:=⟨k,by omega⟩
  have h1:‖iteratedFDeriv ℝ j.val (rawTopNativeFixedColorFactor432 s) 0‖≤
      ∑i:Fin 5,‖iteratedFDeriv ℝ i.val (rawTopNativeFixedColorFactor432 s) 0‖:=
    Finset.single_le_sum (f:=fun i:Fin 5=>‖iteratedFDeriv ℝ i.val (rawTopNativeFixedColorFactor432 s) 0‖) (fun i _=>norm_nonneg _) (Finset.mem_univ j)
  have h2:(∑i:Fin 5,‖iteratedFDeriv ℝ i.val (rawTopNativeFixedColorFactor432 s) 0‖)≤
      ∑t:Bool,∑i:Fin 5,‖iteratedFDeriv ℝ i.val (rawTopNativeFixedColorFactor432 t) 0‖:=
    Finset.single_le_sum (f:=fun s:Bool=>∑i:Fin 5,‖iteratedFDeriv ℝ i.val (rawTopNativeFixedColorFactor432 s) 0‖) (fun s _=>Finset.sum_nonneg (fun i _=>norm_nonneg _)) (Finset.mem_univ s)
  have h3:‖iteratedFDeriv ℝ k (rawTopNativeFixedColorFactor432 s) 0‖≤rawTopNativeFixedColorJetConst432:=by
    unfold rawTopNativeFixedColorJetConst432
    linarith [h1.trans h2]
  exact h3.trans (by simpa using pow_le_pow_right₀ rawTopNativeFixedColorJetConstOne432 hk1)

theorem rawTopNativeMat2StarJetPullback432 {E Y:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
    [NormedAddCommGroup Y][NormedSpace ℝ Y]
    (P:E→L[ℝ]Y)(hP:‖P‖≤1)(f:Y→Mat2)(s:Bool)(k:ℕ)(hf:ContDiffAt ℝ k f 0):
    let g:=if s then f∘P else rawTopNativeMat2StarCLM432∘f∘P
    ‖iteratedFDeriv ℝ k g 0‖≤‖iteratedFDeriv ℝ k f 0‖:=by
  intro g
  cases s
  · change ‖iteratedFDeriv ℝ k (rawTopNativeMat2StarCLM432∘f∘P) 0‖≤_
    have hs:ContDiffAt ℝ k (f∘P) 0:=by
      have hh:=hf
      rw [←map_zero P] at hh
      exact hh.comp _ P.contDiff.contDiffAt
    have h:=rawTopNativeMat2StarCLM432.norm_iteratedFDeriv_comp_left hs (x:=0) (n:=k) le_rfl
    refine h.trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) rawTopNativeMat2StarNorm432).trans (rawTopNativeLocalLinearJetNorm432 P hP f k hf)
  · exact rawTopNativeLocalLinearJetNorm432 P hP f k hf

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFixedColorJetPullback432
#print axioms Step17Source.Occupied.Marked.rawTopNativeMat2StarJetPullback432
