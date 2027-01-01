import ActualPortNativeUpperOverlap432
import ActualPortIndexReindex432
import ActualPortRawFirstNativePf432

/-! The raw first-male C*G*D appearing in the original native sea
is the exact original Model quadratic, re-enumerated by helix.
The cut here is literally native northZ = anticut. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix
noncomputable section
set_option maxHeartbeats 900000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{T:Script Male}{Y:Pricing j L ho T}{e:ℝ}

theorem actualPortRawFirstQuadraticReindex432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B):
    let N:=CSide m B
    let B0:=tickA N
    let P0:=spar j firstM U
    let C:=postC X
    let G:=B0-(1-B0)
    let D:=B0*P0+(1-B0)*(1-P0)
    C*G*D =
      actualIndexReindex432 (helix N)
      (Cfield (hook X ∘ node) * spin N Slot grading * (frame matter (links U) (northZ m B)).overlap) := by
  dsimp only
  rw [frame_init P.topB P.baseY (P.couture k firstM) hU]
  let N:=CSide m B
  let q:=actualIndexReindex432 (helix N)
  have hb:tickA N=q (cutM (upperP N)):=rfl
  have hc:postC X=q (Cfield (hook X ∘ node)):=rfl
  have hp:portW (helix N).symm (Phase.lens m B (northZ m B) U)=
      q (projector (frame matter (links U) (northZ m B)).H):=rfl
  rw [hb,hc,hp]
  simp only [←map_one q,←map_sub q,←map_add q,←map_mul q]
  rw [actualPortNativeUpperDiff432,actualPortNativeDFromProjector432]

end
end Paper
#print axioms Paper.actualPortRawFirstQuadraticReindex432
