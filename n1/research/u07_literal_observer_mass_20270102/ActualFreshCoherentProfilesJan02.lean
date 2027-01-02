import ActualFreshSmoothProfileJan02

/-! Fresh coherent profile pack for every actual §11.1/§12.1
input convention. The previous master selected χowner,χfrozen
and clip, but the C/E/rare/outer numerical worker still takes
separate profiles. These choices close that definitional gap
only at fresh stage creation; actual strict predictor/rare
margin is an independent physical source bound. Source-only. -/
namespace Step17Source.Occupied.Marked
noncomputable section
variable {Link:Type}

/-- Original χhard,e consumes |a|, not its square; its width
covers the entire support of χchart (width cchart*t, zero at
2*cchart*t). The fixed post-L larger support is 4*cchart*t. -/
def actualFreshHardRadiusJan02(cchart t:ℝ):Link→ℝ→ℝ:=
  fun _=>actualFreshSmoothRadiusProfileJan02 (2*cchart*t)

/-- Original χint,i consumes full |Z|. Its plateau is δL S/8
and it vanishes by δL S/4, strictly inside the admitted δL S/2
good chart. This is one allowed original profile support. -/
def actualFreshInteriorRadiusJan02(δL S:ℝ):Link→ℝ→ℝ:=
  fun _=>actualFreshSmoothRadiusProfileJan02 (δL*S/8)

/-- Original common rare central plateau: m is the genuine
minimum positive absolute zero margin across all eligible
default/companion numerical factor lists at this fresh fixed
stage. Radius m/4 and support ≤m/2 leave a strict margin.
Do not manufacture m from mere bounded values. -/
def actualFreshRareRadiusJan02(m:ℝ):Link→ℝ→ℝ:=
  fun _=>actualFreshSmoothRadiusProfileJan02 (m/4)

/-- Current smallProfile callers consume squared dimensionless
radius, while C234 radial outer caller consumes normalized
radius. Keep the two arguments explicit to avoid χ(u^4). -/
def actualFreshOuterSquaredJan02:ℝ→ℝ:=actualFreshSmoothPlateauJan02
def actualFreshOuterRadialJan02:ℝ→ℝ:=fun u=>actualFreshOuterSquaredJan02 (u^2)

/-- Extra hold cutoff leaves all earlier hard supports untouched
and has plateau on their neighborhood. Only inserted on the
actual JΓ union, not as an extra owner/rare penalty. -/
def actualFreshHoldRadiusJan02(cchart t:ℝ):Link→ℝ→ℝ:=
  fun _=>actualFreshSmoothRadiusProfileJan02 (5*cchart*t)

theorem actualFreshHardOnBroadSupportJan02(cchart t:ℝ)(h:0<cchart*t)
    (e:Link)(a:ℝ)(ha:|a|≤2*cchart*t):
    actualFreshHardRadiusJan02 cchart t e a=1:=by
  unfold actualFreshHardRadiusJan02
  apply actualFreshSmoothRadiusOneJan02 <;> nlinarith

theorem actualFreshHardZeroJan02(cchart t:ℝ)(h:0<cchart*t)
    (e:Link)(a:ℝ)(ha:4*cchart*t≤|a|):
    actualFreshHardRadiusJan02 cchart t e a=0:=by
  unfold actualFreshHardRadiusJan02
  apply actualFreshSmoothRadiusZeroJan02 <;> nlinarith

theorem actualFreshHoldOnHardSupportJan02(cchart t:ℝ)(h:0<cchart*t)
    (e:Link)(a:ℝ)(ha:|a|≤4*cchart*t):
    actualFreshHoldRadiusJan02 cchart t e a=1:=by
  unfold actualFreshHoldRadiusJan02
  apply actualFreshSmoothRadiusOneJan02 <;> nlinarith

theorem actualFreshInteriorOneJan02(δL S:ℝ)(h:0<δL*S)
    (e:Link)(a:ℝ)(ha:|a|≤δL*S/8):
    actualFreshInteriorRadiusJan02 δL S e a=1:=by
  unfold actualFreshInteriorRadiusJan02
  exact actualFreshSmoothRadiusOneJan02 _ _ (by positivity) ha

theorem actualFreshInteriorZeroJan02(δL S:ℝ)(h:0<δL*S)
    (e:Link)(a:ℝ)(ha:δL*S/4≤|a|):
    actualFreshInteriorRadiusJan02 δL S e a=0:=by
  unfold actualFreshInteriorRadiusJan02
  apply actualFreshSmoothRadiusZeroJan02 <;> linarith

theorem actualFreshRareOneJan02(m:ℝ)(hm:0<m)(e:Link)(a:ℝ)
    (ha:|a|≤m/4):actualFreshRareRadiusJan02 m e a=1:=by
  unfold actualFreshRareRadiusJan02
  exact actualFreshSmoothRadiusOneJan02 _ _ (by positivity) ha

theorem actualFreshRareZeroJan02(m:ℝ)(hm:0<m)(e:Link)(a:ℝ)
    (ha:m/2≤|a|):actualFreshRareRadiusJan02 m e a=0:=by
  unfold actualFreshRareRadiusJan02
  apply actualFreshSmoothRadiusZeroJan02 <;> linarith

theorem actualFreshHardSmoothJan02(cchart t:ℝ)(e:Link):
    ContDiff ℝ ⊤ (actualFreshHardRadiusJan02 cchart t e):=
  actualFreshSmoothRadiusContDiffJan02 _
theorem actualFreshInteriorSmoothJan02(δL S:ℝ)(e:Link):
    ContDiff ℝ ⊤ (actualFreshInteriorRadiusJan02 δL S e):=
  actualFreshSmoothRadiusContDiffJan02 _
theorem actualFreshRareSmoothJan02(m:ℝ)(e:Link):
    ContDiff ℝ ⊤ (actualFreshRareRadiusJan02 m e):=
  actualFreshSmoothRadiusContDiffJan02 _
theorem actualFreshHoldSmoothJan02(cchart t:ℝ)(e:Link):
    ContDiff ℝ ⊤ (actualFreshHoldRadiusJan02 cchart t e):=
  actualFreshSmoothRadiusContDiffJan02 _

/-- A held whole-color norm is the square root of a nonnegative
quadratic sum. The profile is exactly a smooth polynomial
composition even at zero radius; no derivative of sqrt is used. -/
theorem actualFreshRadiusSqrtPolynomialJan02(w s:ℝ)(hs:0≤s):
    actualFreshSmoothRadiusProfileJan02 w (Real.sqrt s)=
      actualFreshSmoothPlateauJan02 (s/w^2):=by
  unfold actualFreshSmoothRadiusProfileJan02
  rw [div_pow,Real.sq_sqrt hs]

end
end Step17Source.Occupied.Marked
