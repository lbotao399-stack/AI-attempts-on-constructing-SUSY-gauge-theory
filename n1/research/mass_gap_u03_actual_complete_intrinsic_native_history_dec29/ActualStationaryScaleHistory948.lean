import XuGap.ActualStationaryHistoryProvider948

/-! Original stationary recurrence is paid in site-block norm.
At the final native flattening convert to 12 spin-color slot budget
ONCE; do not multiply the RG inheritance at every scale. -/
noncomputable section
namespace XuGap.ActualStationaryScaleHistory948
open XuGap.ActualStationaryHistoryProvider948
open XuGap.NativeStationaryGraphHistory947
variable {Hist:Type*}

def scaleHistory (r:OriginalHistory Hist) (q:ℝ) (hq:0<q):OriginalHistory Hist where
  valid:=r.valid
  depth:=r.depth
  m1:=fun h t=>q*r.m1 h t
  m2:=fun h t=>q*r.m2 h t
  B1:=q*r.B1
  B2:=q*r.B2
  hB1:=mul_nonneg hq.le r.hB1
  hB2:=mul_nonneg hq.le r.hB2
  init1:=fun h hh=>by rw [r.init1 h hh,mul_zero]
  init2:=fun h hh=>by rw [r.init2 h hh,mul_zero]
  step1:=fun h hv t ht=>by nlinarith [mul_le_mul_of_nonneg_left (r.step1 h hv t ht) hq.le]
  step2:=fun h hv t ht hs hs' =>by
    have e1:r.m1 h t≤2*r.B1:=by apply (mul_le_mul_left hq).mp; nlinarith only [hs]
    have e2:r.m1 h (t+1)≤2*r.B1:=by apply (mul_le_mul_left hq).mp; nlinarith only [hs']
    nlinarith [mul_le_mul_of_nonneg_left (r.step2 h hv t ht e1 e2) hq.le]
  a:=r.a
  ha:=r.ha

theorem terminal_scaled (r:OriginalHistory Hist) (q:ℝ) (hq:0<q) (h:Hist) :
    (scaleHistory r q hq).terminalCost h=q*r.terminalCost h := by
  unfold OriginalHistory.terminalCost combinedMajorant scaleHistory
  ring

theorem ceiling_scaled (r:OriginalHistory Hist) (q:ℝ) (hq:0<q) :
    (scaleHistory r q hq).ceiling=q*r.ceiling := by
  unfold OriginalHistory.ceiling scaleHistory
  ring

end XuGap.ActualStationaryScaleHistory948
end

#print axioms XuGap.ActualStationaryScaleHistory948.terminal_scaled
#print axioms XuGap.ActualStationaryScaleHistory948.ceiling_scaled
