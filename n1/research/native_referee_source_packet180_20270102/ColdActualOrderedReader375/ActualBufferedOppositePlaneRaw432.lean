import ActualBufferedOppositePlanePhase432
import ActualPortNativePiTurnMirrorLinks432
/-! The old opposite matter-plane AP lift is not a different raw
gauge reflection: doubled lattice translation 2N is precisely its
whole period. Exact literal raw link equality. -/
namespace Paper
open YM YM.CF YM.CF.Buffered YM.CF.Scroll YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.SU YM.Lattice
noncomputable section
set_option maxHeartbeats 500000
theorem actualBufferedOppositePlaneRaw432(N:Side)(i:Axis)(U:Bkg (More N)):
    stir inert (plane i (N.val:ℤ)) U=YM.CF.Fixed.reflConfig N i U:=by
  have h:wrap (More N) (2 • ((N.val:ℤ) • (step i:Cover)))=0:=by
    rw [two_nsmul,←add_smul]
    have hN:((N.val:ℤ)+(N.val:ℤ))=((More N).val:ℤ):=by
      change ((N.val:ℤ)+(N.val:ℤ))=((N.val*2:ℕ):ℤ)
      push_cast
      ring
    rw [hN,actualBufferedPlaneAPOffset432]
  unfold stir plane
  dsimp only
  rw [h]
  rfl
end
end Paper
#print axioms Paper.actualBufferedOppositePlaneRaw432
