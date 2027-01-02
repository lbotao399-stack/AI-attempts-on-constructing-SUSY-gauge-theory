import ActualOldNativeDelayedOwnerPriceAbsorption432
namespace Step17Source.Occupied.Marked
open Filter Topology
noncomputable section
set_option maxHeartbeats 1100000
/-- The actual H200 annular normalized price has two distinct square
Taylor terms and the old coarse delayed loss. The fixed per-seed
cardinality polynomials are kept separate; no volume estimate is
replaced by an arbitrary fitted normalization. -/
theorem actualOldNativeAnnularDelayScale432
    (t tc A E V Dm Dg:ℝ→ℝ)(CF CB CC cdc c:ℝ)
    (hCF:0≤CF)(hCB:0≤CB)(hCC:0≤CC)(hcdc:0≤cdc)(hc:0<c)
    (ht:∀ᶠ v in atTop,0<t v)
    (hA:∀ᶠ v in atTop,0≤A v)(hE:∀ᶠ v in atTop,0≤E v)
    (hV:∀ᶠ v in atTop,0≤V v)(hDm:∀ᶠ v in atTop,0≤Dm v)(hDg:∀ᶠ v in atTop,0≤Dg v)
    (hF:Tendsto (fun v=>v^8*(A v*E v/(t v)^2)) atTop (𝓝 0))
    (hC:Tendsto (fun v=>v^8*((cdc*(tc v)^4/8+6*V v*Dm v+3*(V v)^2*Dg v)/(t v)^2)) atTop (𝓝 0)):
    ∀ᶠ v in atTop,∀ NF NB NC nseed:ℝ,
      0≤NF→0≤NB→0≤NC→0≤nseed→
      NF≤CF*v^8*nseed→NB≤CB*v^8*nseed→NC≤CC*v^8*nseed→
      6*A v*E v*NF+3*A v*E v*NB+
        (cdc*(tc v)^4/8+6*V v*Dm v+3*(V v)^2*Dg v)*NC
      ≤c*(t v)^2*nseed/4:=by
  let f:ℝ→ℝ:=fun v=>A v*E v
  let g:ℝ→ℝ:=fun v=>cdc*(tc v)^4/8+6*V v*Dm v+3*(V v)^2*Dg v
  let P:=6*CF+3*CB
  have hf:Tendsto (fun v=>P*(v^8*(f v/(t v)^2))) atTop (𝓝 0):=by simpa [f] using hF.const_mul P
  have hg:Tendsto (fun v=>CC*(v^8*(g v/(t v)^2))) atTop (𝓝 0):=by simpa [g] using hC.const_mul CC
  have hs:Tendsto (fun v=>P*(v^8*(f v/(t v)^2))+CC*(v^8*(g v/(t v)^2))) atTop (𝓝 0):=by simpa using hf.add hg
  filter_upwards [hs.eventually (gt_mem_nhds (show 0<c/4 by positivity)),ht,hA,hE,hV,hDm,hDg] with v hv htv hAv hEv hVv hDmv hDgv
  intro NF NB NC nseed hNF hNB hNC hseed hFcount hBcount hCcount
  have hfv:0≤f v:=mul_nonneg hAv hEv
  have hgv:0≤g v:=by dsimp [g];positivity
  have htv2:0<(t v)^2:=sq_pos_of_pos htv
  calc
    _≤6*f v*(CF*v^8*nseed)+3*f v*(CB*v^8*nseed)+g v*(CC*v^8*nseed):=by
      change 6*A v*E v*NF+3*A v*E v*NB+g v*NC≤_
      have h1:=mul_le_mul_of_nonneg_left hFcount (show 0≤6*A v*E v by positivity)
      have h2:=mul_le_mul_of_nonneg_left hBcount (show 0≤3*A v*E v by positivity)
      have h3:=mul_le_mul_of_nonneg_left hCcount hgv
      dsimp [f]
      nlinarith only [h1,h2,h3]
    _=(P*(v^8*(f v/(t v)^2))+CC*(v^8*(g v/(t v)^2)))*(t v)^2*nseed:=by
      dsimp [P];field_simp [htv.ne'] <;> ring
    _≤(c/4)*(t v)^2*nseed:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv.le htv2.le) hseed
    _=_:=by ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularDelayScale432
