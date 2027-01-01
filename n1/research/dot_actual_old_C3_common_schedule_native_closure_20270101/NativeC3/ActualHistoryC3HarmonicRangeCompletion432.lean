import ActualHistoryC3QuadraticCore432
import ActualHistoryC3HarmonicContinuous432
import ActualOldThreeFormHarmonicApproximation432
import Mathlib.Topology.Order.OrderClosed

/-! Every complex three-form is reached by the actual real
punctured-momentum curvature image. Passing the same quadratic
inequality to the harmonic point does not require positivity
of an arbitrary complex continuation. -/
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Filter Set
open scoped Matrix BigOperators Topology

theorem actualHistVecQuadContinuous432 {I:Type}[Fintype I]:
    Continuous (fun x:Matrix I I ℂ × (I→ℂ)=>actualHistVecQuad432 x.1 x.2):=by
  unfold actualHistVecQuad432 actualHistVecPair432 dotProduct Matrix.mulVec
  fun_prop

theorem actualHistVecNormSqContinuous432 {I:Type}[Fintype I]:
    Continuous (actualHistVecNormSq432 (I:=I)):=by
  unfold actualHistVecNormSq432
  fun_prop

theorem actualHistRealMomentumLineContinuous432 (n:Fin 4→ℝ):
    Continuous (actualOldRealMomentumLine432 n):=by
  unfold actualOldRealMomentumLine432
  fun_prop

theorem actualHistRealMomentumLineZero432(n:Fin 4→ℝ):actualOldRealMomentumLine432 n 0=0:=by
  funext i
  simp [actualOldRealMomentumLine432]

theorem actualHistRealMomentumLineEventuallyCube432(n:Fin 4→ℝ)(hn:n≠0):
    ∀ᶠ t:ℝ in 𝓝[≠] (0:ℝ),
      (∀i,(actualOldRealMomentumLine432 n t i).im=0 ∧ |(actualOldRealMomentumLine432 n t i).re|≤Real.pi) ∧
      actualOldRealMomentumLine432 n t≠0:=by
  obtain ⟨i,hi⟩:∃i,n i≠0:=by
    by_contra h
    push_neg at h
    exact hn (funext h)
  have hsmall (j:Fin 4):∀ᶠ t:ℝ in 𝓝 (0:ℝ), |t*n j|<Real.pi:=by
    have h:ContinuousAt (fun t:ℝ=>|t*n j|) 0:=by fun_prop
    exact h.eventually_lt continuousAt_const (by simp [Real.pi_pos])
  have hsmall' := (Filter.eventually_all.mpr hsmall).filter_mono
    (show 𝓝[≠] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  filter_upwards [hsmall',self_mem_nhdsWithin] with t ht ht0
  have htne:t≠0:=by simpa using ht0
  constructor
  · intro j
    exact ⟨by simp [actualOldRealMomentumLine432],by simpa [actualOldRealMomentumLine432] using (ht j).le⟩
  · intro h
    have he:=congrFun h i
    change ((t*n i:ℝ):ℂ)=0 at he
    exact mul_ne_zero htne hi (by exact_mod_cast he)

theorem actualHistGenericThreeFormLimit432
    {A I:Type}[Fintype I] (l:Filter A)[NeBot l]
    (C:A→Matrix I I ℂ)(v:A→I→ℂ)
    (B:Matrix I I ℂ)(z:I→ℂ)(m:ℝ)
    (hC:Tendsto C l (𝓝 B))(hv:Tendsto v l (𝓝 z))
    (hRange:∀ᶠ t in l,m*actualHistVecNormSq432 (v t)≤actualHistVecQuad432 (C t) (v t)):
    m*actualHistVecNormSq432 z≤actualHistVecQuad432 B z:=by
  have hQc:Tendsto (fun a:Matrix I I ℂ × (I→ℂ)=>actualHistVecQuad432 a.1 a.2)
    (𝓝 (B,z)) (𝓝 (actualHistVecQuad432 B z)):=actualHistVecQuadContinuous432.continuousAt
  have hp:Tendsto (fun t=>(C t,v t)) l (𝓝 (B,z)):=hC.prodMk_nhds hv
  have hQ:Tendsto (fun t=>actualHistVecQuad432 (C t) (v t)) l (𝓝 (actualHistVecQuad432 B z)):=
    Filter.Tendsto.comp (f:=fun t:A=>(C t,v t))
      (g:=fun a:Matrix I I ℂ × (I→ℂ)=>actualHistVecQuad432 a.1 a.2) hQc hp
  have hNc:Tendsto (actualHistVecNormSq432 (I:=I)) (𝓝 z) (𝓝 (actualHistVecNormSq432 z)):=
    actualHistVecNormSqContinuous432.continuousAt
  have hN:Tendsto (fun t=>m*actualHistVecNormSq432 (v t)) l (𝓝 (m*actualHistVecNormSq432 z)):=
    tendsto_const_nhds.mul (Filter.Tendsto.comp (f:=v) (g:=actualHistVecNormSq432) hNc hv)
  exact le_of_tendsto_of_tendsto hN hQ hRange

theorem actualHistC3HarmonicRangeCompletion432
    (F:HistMomentum→Matrix HistTwo HistTwo ℂ)(m:ℝ)
    (hContinuous:ContinuousAt (actualC3FromDefect F 0) 0)
    (hRange:∀p,(∀i,(p i).im=0 ∧ |(p i).re|≤Real.pi)→p≠0→∀u:HistTwo→ℂ,
        m*actualHistVecNormSq432 (histDnext 2 p *ᵥ u)≤
          actualHistVecQuad432 (actualC3FromDefect F 0 p) (histDnext 2 p *ᵥ u)):
    ∀z:HistThree→ℂ,m*actualHistVecNormSq432 z≤
      actualHistVecQuad432 (actualC3FromDefect F 0 0) z:=by
  intro z
  obtain ⟨n,hn,u,hu⟩:=actualOldThreeFormHarmonicApproximation432 z
  let p:=actualOldRealMomentumLine432 n
  let v:=fun t:ℝ=>histDnext 2 (p t) *ᵥ ((t:ℂ)⁻¹ • u)
  have hp:Tendsto p (𝓝[≠] (0:ℝ)) (𝓝 (0:HistMomentum)):=by
    have h:ContinuousAt p 0:=(actualHistRealMomentumLineContinuous432 n).continuousAt
    change Tendsto p (𝓝 (0:ℝ)) (𝓝 (p 0)) at h
    rw [show p 0=0 from actualHistRealMomentumLineZero432 n] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hv:Tendsto v (𝓝[≠] (0:ℝ)) (𝓝 z):=hu
  have hC:Tendsto (fun t=>actualC3FromDefect F 0 (p t)) (𝓝[≠] (0:ℝ))
      (𝓝 (actualC3FromDefect F 0 0)):=Filter.Tendsto.comp hContinuous hp
  apply actualHistGenericThreeFormLimit432 (𝓝[≠] (0:ℝ))
    (fun t=>actualC3FromDefect F 0 (p t)) v (actualC3FromDefect F 0 0) z m hC hv
  filter_upwards [actualHistRealMomentumLineEventuallyCube432 n hn] with t ht
  exact hRange (p t) ht.1 ht.2 ((t:ℂ)⁻¹ • u)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistC3HarmonicRangeCompletion432
