import ActualOldNativeRatioLinearScaleEventually432
/-! Original selected O(t) mean residual has a genuinely rare factor
at a stage with quadratic-log physical radius. The extra t is retained,
not needed to pay the rare radius. No covariance or mark law is altered. -/
namespace Step17Source.Occupied.Marked
open Filter Topology
open scoped Topology
noncomputable section
theorem actualOldNativeSelectedLinearRareRate432
    (r y t:ℝ→ℝ)(σ c q Cy C:ℝ)(hσ:0<σ)(hc:0<c)(hq:0≤q)(hCy:0≤Cy)(hC:0≤C)
    (hr:∀ᶠ s:ℝ in atTop,c*s^2≤r s)
    (hy:∀ᶠ s:ℝ in atTop,0≤y s∧y s≤Cy*Real.exp (q*s))
    (ht:∀ᶠ s:ℝ in atTop,0≤t s∧t s≤1):
    ∀ᶠ s:ℝ in atTop,Real.sqrt (Real.sqrt (y s)*C*t s*Real.exp (-σ*(r s/25)))≤
      Real.exp (-σ*(r s/100)):=by
  have hlim:=actualOldNativeRatioLinearPriceScale432 r y (σ/50) c q Cy C
    (by positivity) hc hq hCy hC hr hy
  have hEventually:∀ᶠ s:ℝ in atTop,Real.sqrt (Real.sqrt (y s)*C*Real.exp (-(σ/50)*r s))<1:=
    hlim.eventually (gt_mem_nhds (by norm_num: (0:ℝ)<1))
  filter_upwards [hEventually,ht] with s hs hts
  have hnon:0≤Real.sqrt (y s)*C*Real.exp (-(σ/50)*r s):=by positivity
  have hle:Real.sqrt (y s)*C*Real.exp (-(σ/50)*r s)≤1:=by
    have hsn:=Real.sqrt_nonneg (Real.sqrt (y s)*C*Real.exp (-(σ/50)*r s))
    nlinarith [Real.sq_sqrt hnon,mul_nonneg (sub_nonneg.mpr hs.le) (add_nonneg (by norm_num : (0:ℝ)≤1) hsn)]
  have hfactor:Real.sqrt (y s)*C*t s*Real.exp (-(σ/50)*r s)≤1:=by
    have he:(Real.sqrt (y s)*C*Real.exp (-(σ/50)*r s))*t s≤1:=
      (mul_le_mul_of_nonneg_left hts.2 hnon).trans (by simpa using hle)
    convert he using 1 <;> ring
  have hprice:Real.sqrt (y s)*C*t s*Real.exp (-σ*(r s/25))≤Real.exp (-σ*(r s/50)):=by
    have hprod:=mul_le_mul_of_nonneg_right hfactor (Real.exp_nonneg (-σ*(r s/50)))
    calc
      _=(Real.sqrt (y s)*C*t s*Real.exp (-(σ/50)*r s))*Real.exp (-σ*(r s/50)):=by
        rw [mul_assoc (Real.sqrt (y s)*C*t s),←Real.exp_add]
        congr 2 <;> ring
      _≤_ := by simpa using hprod
  calc
    _≤Real.sqrt (Real.exp (-σ*(r s/50))):=Real.sqrt_le_sqrt hprice
    _=Real.exp (-σ*(r s/100)):=by
      rw [show -σ*(r s/50)=(-σ*(r s/100))+(-σ*(r s/100)) by ring,Real.exp_add,←sq,Real.sqrt_sq (Real.exp_nonneg _)]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedLinearRareRate432
