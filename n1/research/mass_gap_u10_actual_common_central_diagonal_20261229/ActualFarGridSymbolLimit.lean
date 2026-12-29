import XuGap.ActualFarGridSymbol
noncomputable section
open Filter Topology MeasureTheory Finset
open scoped InnerProductSpace
namespace XuGap
theorem actualFarSymbol_tendsto (p:FourMomentum):
    Tendsto (fun n=>actualFarSymbol n p) atTop (𝓝 (actualZeroMomentumSymbol p)):=by
  by_cases hp:p=0
  · subst p
    have h(n:ℕ):actualFarSymbol n 0=1:=by
      have hc(a:Fin 4):component a 0=0:=by simp [component]
      simp [actualFarSymbol,translationWave,timePhase,hc,actualFarMean_zero]
    simp only [actualZeroMomentumSymbol,if_pos rfl,h]
    exact tendsto_const_nhds
  · have hcomp:∃ a:Fin 4,component a p≠0:=by
      by_contra! h
      exact hp (actualFarComponent_detect p h)
    obtain ⟨a,ha⟩:=hcomp
    have hP(a:Fin 4):Tendsto (fun n=>actualFarMean n (component a p)) atTop
        (𝓝 (if component a p=0 then (1:ℂ) else 0)):=by
      split_ifs with h
      · simp only [h,actualFarMean_zero]
        exact tendsto_const_nhds
      · exact actualFarMean_tendsto _ h
    have ht:=tendsto_finset_prod (univ:Finset (Fin 4)) (fun i _=>hP i)
    have hzero:(∏ i:Fin 4,if component i p=0 then (1:ℂ) else 0)=0:=
      Finset.prod_eq_zero (mem_univ a) (if_neg ha)
    rw [hzero] at ht
    rw [actualZeroMomentumSymbol,if_neg hp]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [actualFarSymbol,norm_mul,translationWave_norm,one_mul,norm_zero] using ht.norm


#print axioms XuGap.actualFarSymbol_tendsto
end XuGap
