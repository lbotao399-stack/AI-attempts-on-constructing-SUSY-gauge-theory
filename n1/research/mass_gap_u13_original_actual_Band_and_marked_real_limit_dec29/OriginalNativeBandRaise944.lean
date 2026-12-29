import BandData

/-! Uniform original chart price for a genuine countable generated Band.
Only inequality price B is enlarged, never H,C₀,F,width or the raw field. -/
namespace XuGap.MagneticGrid
noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 (Config)
variable {n:ℕ} [NeZero n] {U:Config n} {B B':ℝ}
set_option maxHeartbeats 1200000

def originalNativeBandRaise944 (d:Band U B) (h:B ≤ B'):Band U B' where
  H:=d.H
  C₀:=d.C₀
  w:=d.w
  hw:=d.hw
  hd:=d.hd
  ht:=d.ht
  hs:=d.hs
  hh:=d.hh
  hH:=d.hH
  hc:=d.hc
  ch:=d.ch
  A:=d.A
  b:=d.b
  ha:=d.ha
  hb:=d.hb
  hb':=d.hb'
  hHr:=d.hHr
  hHc:=d.hHc
  hCr:=d.hCr
  hCc:=d.hCc
  small:=d.small.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  transport:=d.transport
  width:=d.width
  comparison:=fun u=>(d.comparison u).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (norm_nonneg _))

theorem originalNativeBandRaiseFields944 (d:Band U B) (h:B ≤ B'):
    let e:=originalNativeBandRaise944 d h
    e.H=d.H ∧ e.C₀=d.C₀ ∧ e.F=d.F ∧ e.width=d.width ∧ e.A=d.A ∧ e.b=d.b:=by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms originalNativeBandRaise944
#print axioms originalNativeBandRaiseFields944
end
end XuGap.MagneticGrid
