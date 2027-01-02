import ActualOldNativeLiteralT0NoiseDQConstants432
import ActualOldNativeAnnularTaylorLimits432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Filter Topology
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000

/-- Uniform fixed-stage T0 same-Borel price and all physical smallness
inequalities of the actual noise sine Taylor receiver. Select the
radius and price before any lattice period or field; only the original
comparable band and true coarse threshold are used to make the
required physical arcs small. -/
theorem actualOldNativeLiteralT0NoiseStageAdmissions432
    (step:ActualOrdinaryHistoryStep)(t tc:ℝ→ℝ)(Ct δF δQ cchart cfrozen:ℝ)
    (hCt:0≤Ct)(hF:0<δF)(hQ:0<δQ)
    (ht:∀ᶠ s in atTop,0≤t s∧t s≤Ct*Real.exp (-s/2)*Real.exp ((Real.log s)^2))
    (htc:∀ᶠ s in atTop,0≤tc s∧tc s≤2*t s):
    let Kroute:=step.L+8*actualOldNativeT0Radius432 step.L step.J
    let Dn:=2*(Kroute/step.L)+4
    let W0:=2*cchart+cfrozen
    ∃R Cd:ℝ,0<R∧0≤Cd∧
      (∀k:Fin 3,actualOldNativeAnnularSameBorelDQPricePredicate432 (step:=step)
        (actualOldNativeT0Root432 step.L step.J) (actualOldNativeT0Member432 step.L step.J)
        Kroute k R Cd) ∧
      ∀ᶠ s in atTop,
        6*tc s*(2*(Dn:ℝ)+2)≤R ∧
        25*(Kroute:ℝ)*(6*tc s*(2*(Dn:ℝ)+2)+4*W0*t s)<1 ∧
        3*(Kroute:ℝ)*(6*tc s*(2*(Dn:ℝ)+2)+4*W0*t s)<δF ∧
        (25*(Kroute:ℝ)*(6*tc s*(2*(Dn:ℝ)+2)+4*W0*t s))^2/2<δQ ∧
        6*W0*t s≤1 :=by
  intro Kroute Dn W0
  obtain ⟨R,Cd,hR,hCd,hPrice⟩:=actualOldNativeLiteralT0NoiseDQConstants432 step
  refine ⟨R,Cd,hR,hCd,hPrice,?_⟩
  have ht8:=actualOldNativeAnnularTLimit432 t Ct hCt ht
  have ht0:Tendsto t atTop (𝓝 0):=by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht8 ?_ ?_
    · filter_upwards [ht] with s hs
      exact hs.1
    · filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with s hs h1
      have hp:(1:ℝ)≤s^8:=by simpa using pow_le_pow_left₀ (by norm_num : 0≤(1:ℝ)) h1 8
      simpa using mul_le_mul_of_nonneg_right hp hs.1
  have htc0:Tendsto tc atTop (𝓝 0):=by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun s=>2*t s) atTop (𝓝 0) by simpa using ht0.const_mul 2) ?_ ?_
    · filter_upwards [htc] with s hs
      exact hs.1
    · filter_upwards [htc] with s hs
      exact hs.2
  let a:=fun s=>6*tc s*(2*(Dn:ℝ)+2)
  let b:=fun s=>a s+4*W0*t s
  have ha:Tendsto a atTop (𝓝 0):=by
    simpa [a] using (htc0.const_mul 6).mul_const (2*(Dn:ℝ)+2)
  have hb:Tendsto b atTop (𝓝 0):=by
    simpa [b] using ha.add (ht0.const_mul (4*W0))
  have h25:Tendsto (fun s=>25*(Kroute:ℝ)*b s) atTop (𝓝 0):=by
    simpa using hb.const_mul (25*(Kroute:ℝ))
  have h3:Tendsto (fun s=>3*(Kroute:ℝ)*b s) atTop (𝓝 0):=by
    simpa using hb.const_mul (3*(Kroute:ℝ))
  have hQ0:Tendsto (fun s=>(25*(Kroute:ℝ)*b s)^2/2) atTop (𝓝 0):=by
    simpa using (h25.pow 2).div_const 2
  have hDir:Tendsto (fun s=>6*W0*t s) atTop (𝓝 0):=by
    simpa using ht0.const_mul (6*W0)
  filter_upwards [ha.eventually (gt_mem_nhds hR),h25.eventually (gt_mem_nhds (by norm_num:0<(1:ℝ))),
    h3.eventually (gt_mem_nhds hF),hQ0.eventually (gt_mem_nhds hQ),
    hDir.eventually (gt_mem_nhds (by norm_num:0<(1:ℝ)))] with s h1 h2 h3' h4 h5
  exact ⟨h1.le,h2,h3',h4,h5.le⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0NoiseStageAdmissions432
