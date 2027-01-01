import ActualPaperSU2ConjugationInnerLight432
import YM.CF.Spire.Jot
import YM.CF.Scroll.Loma
/-! On the same physical SU(2) raw field, the pure charge-conjugation
channel (identity space-time shape) is an exact constant gauge
transformation. This is not the Kea flat-torus-only inversion identity. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.SU YM.CF.Spire YM.CF.Scroll YM.Lattice YM.CF.Cube Matrix
noncomputable section
set_option maxHeartbeats 300000

theorem actualPaperPolarTrueInner432(u:E):
    polarT true u=actualPaperSU2InnerJ432*u*actualPaperSU2InnerJ432⁻¹:=by
  apply fund_inj
  change fund (polarX true u)=_
  rw [polar_val,actualPaperSU2ConjInner432]
  ext i j
  rfl

theorem actualPaperPureChargeGauge432(N:Side)(U:Bkg (More N)):
    stir (xtra true) (⟨1,0⟩:Shape) U=gauge (fun _=>actualPaperSU2InnerJ432) U:=by
  funext e
  rcases e with ⟨x,i⟩
  unfold stir Lattice.pull
  simp only [Function.comp_apply,xtra,Step.rotate_one,smul_zero,map_zero,affine,
    Signed.act_one,add_zero,Step.pos_read]
  change polarT true (U (x,i))=_
  rw [actualPaperPolarTrueInner432]
  rfl
end
end Paper
#print axioms Paper.actualPaperPolarTrueInner432
#print axioms Paper.actualPaperPureChargeGauge432
