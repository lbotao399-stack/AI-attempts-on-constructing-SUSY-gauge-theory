import XuGap.SeparatedBound
import XuGap.PointOperators
noncomputable section
open Filter Topology Real
open scoped InnerProductSpace
namespace XuGap
variable {D H P ι:Type*} [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {E:P→EnergyPieces D H} {m:ℕ} {C:ℝ} {b:ContDiffBump (0:ℝ)}
 (T:∀ w,SeparatedFields ι (E w) m C b) (hC:0≤C)
 (l:List ι) (hl:l.Nodup)
 (F:∀ w,PointForm (E w))
 (hRead:∀ w n (a:EnergyInput (E w) n) (u v:H),
    Tendsto (fun k:ℕ=>⟪u,(E w).read n ((T w).word timeLow l (2^(k+firstShell n)) (a.includeBand v))⟫_ℂ)
      atTop (𝓝 ((F w).read 0 (a.includeBand u) (a.includeBand v))))
include hC hl hRead in
theorem actualSeparatedPoint_uniformBand:
    ∃ p:ℕ,∃ K:ℝ,0≤K∧∀ w n (a:EnergyInput (E w) n),‖(F w).op a a 0‖≤K*(1+(n:ℝ))^p:=by
  obtain ⟨p,K,hK,h⟩:=SeparatedFields.bound T hC l hl
  refine ⟨p,K,hK,fun w n a=>?_⟩
  obtain ⟨U,hU,hErr⟩:=h w n a
  have hEq:(F w).op a a 0=U:=by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    rw [PointForm.op_element]
    have hT:Tendsto (fun k:ℕ=>(E w).read n ((T w).word timeLow l (2^(k+firstShell n)) (a.includeBand v))) atTop (𝓝 (U v)):=by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g:=fun k:ℕ=>K*(1+(n:ℝ))^p*(1/2)^k*‖v‖) (fun _=>norm_nonneg _) (fun k=>hErr k v) ?_
      have hhalf:Tendsto (fun k:ℕ=>(1/2:ℝ)^k) atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [mul_zero,zero_mul] using (hhalf.const_mul (K*(1+(n:ℝ))^p)).mul_const ‖v‖
    exact tendsto_nhds_unique (hRead w n a u v) (tendsto_const_nhds.inner hT)
  exact hEq ▸ hU
#print axioms XuGap.actualSeparatedPoint_uniformBand
end XuGap
