import Mathlib.Tactic

/-! Elementary actual direct row prices of November (10.9),(10.12),
with scalar real chord radii and actual projected vector cross bound.
The actual quaternion chord supplies k²=r²−r⁴/4; the transported
second row, mismatch, and selector losses are separate. -/
namespace XuGap.NativeSchwartz

/-- r≤t fine direct quadratic branch, with copied vector norm v and
actual cross term bounded by √c r v. The full direct row retains half
square even though the signed cross term can have either sign. -/
theorem originalSeedFineQuadraticPrice851 (r v croot cross δ t : ℝ)
    (_hr:0≤r)(_hv:0≤v)(hc:0≤croot)(hδ:0≤δ)(ht:0≤t)
    (hseed:δ*t≤r)(hsmall:v≤croot*δ*t/2)
    (hcross:cross≤croot*r*v) :
    croot^2*δ^2*t^2/8≤croot^2*r^2/2-cross+v^2/2 := by
  have hdiff : croot*δ*t/2≤croot*r-v := by
    have h := mul_le_mul_of_nonneg_left hseed hc
    nlinarith only [h,hsmall]
  have hnn : 0≤croot*δ*t/2 := by positivity
  have hsq := mul_le_mul hdiff hdiff hnn (hnn.trans hdiff)
  nlinarith only [hsq,hcross]

/-- The actual linear fine direct branch r>t, using the original
copied cross budget croot*v≤b t/4. The positive v²/2 is retained. -/
theorem originalSeedFineLinearPrice851 (r v croot cross b t : ℝ)
    (hr:0≤r)(hsmall:croot*v≤b*t/4)(hcross:cross≤croot*r*v) :
    3*b*t*r/4≤b*t*r-cross+v^2/2 := by
  have h := mul_le_mul_of_nonneg_right hsmall hr
  nlinarith only [h,hcross,sq_nonneg v]

/-- Actual direct coarse low-radius branch: unclipped good value and
unit-normalized chord k²=u²−u⁴/4. -/
theorem originalSeedCoarseLowPrice851 (u ksq c : ℝ)
    (hk:ksq=u^2-u^4/4) : c*(ksq-u^2)/2= -c*u^4/8 := by rw [hk]; ring

/-- Actual middle coarse clamp a=t/u (t<u, chord k²≥3u²/4).
Original coefficient b_c≤c'/8 gives a medium witness linear price. -/
theorem originalSeedCoarseMediumPrice851 (u t ksq c b a : ℝ)
    (ht:0≤t)(hu:0<u)(hta:t≤u)(hc:0≤c)(hb:b≤c/8)
    (hk:3*u^2/4≤ksq)(ha:a=t/u):
    c*t*u/4≤c*(a-a^2/2)*ksq-b*t*u := by
  have ha0:0≤a:=ha ▸ div_nonneg ht hu.le
  have ha1:a≤1:=by rw [ha]; exact (div_le_iff₀ hu).2 (by simpa using hta)
  have hhalf : a/2≤a-a^2/2 := by nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
  have hk0:0≤ksq:=by nlinarith [sq_nonneg u]
  have h1:=mul_le_mul_of_nonneg_right hhalf hk0
  have h2:=mul_le_mul_of_nonneg_left hk (show 0≤a/2 by positivity)
  have h3:=mul_le_mul_of_nonneg_left (h2.trans h1) hc
  have hatau:a*u=t:=by rw [ha]; field_simp
  have h4:=mul_le_mul_of_nonneg_right hb (mul_nonneg ht hu.le)
  calc
    _ = c*(3*t*u/8)-c*t*u/8 := by ring
    _ ≤ c*((a/2)*(3*u^2/4))-b*t*u := by rw [show (a/2)*(3*u^2/4)=3*t*u/8 by nlinarith only [congrArg (fun x:ℝ=>3*x*u/8) hatau]]; nlinarith only [h4]
    _ ≤ _ := by nlinarith only [h3]

/-- Actual third-range coarse row, nonnegative clamp coefficient and
true positive k², retains only its physical linear negative loss. -/
theorem originalSeedCoarseHighPrice851 (u t ksq c b a : ℝ)
    (ha0:0≤a)(ha1:a≤1)(hc:0≤c)(hk:0≤ksq):
    -b*t*u≤c*(a-a^2/2)*ksq-b*t*u := by
  have h:0≤a-a^2/2:=by nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
  linarith [mul_nonneg (mul_nonneg hc h) hk]

#print axioms originalSeedFineQuadraticPrice851
#print axioms originalSeedFineLinearPrice851
#print axioms originalSeedCoarseLowPrice851
#print axioms originalSeedCoarseMediumPrice851
#print axioms originalSeedCoarseHighPrice851
end XuGap.NativeSchwartz
