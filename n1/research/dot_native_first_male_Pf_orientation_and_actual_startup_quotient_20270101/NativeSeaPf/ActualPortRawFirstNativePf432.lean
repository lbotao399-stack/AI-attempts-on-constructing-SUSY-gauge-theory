import ActualPortRawFirstFilled432
import ActualPortNativeSeaChargePf432
/-! Actual first-male startup Fock amplitude in the native Single frame.
The exact same physical C, B and P appear in the target-charge Pfaffian;
equal rank retained for this unmarked comparison. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 700000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{T:Script Male}{Y:Pricing j L ho T}{e:ℝ}

theorem actualPortRawFirstNativePf432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B)
    (ht:(spar j firstM U).trace=(Tset (CSide m B)).card):
    let N:=CSide m B
    let B0:=tickA N
    let P0:=spar j firstM U
    let C:=postC X
    let G:=B0-(1-B0)
    let D:=B0*P0+(1-B0)*(1-P0)
    pf (C*G*D) Finset.univ=pf (C*G) Finset.univ*star (inner ℂ (mateK N) (actualPortChangeMLight432 P U firstM)):=by
  dsimp only
  rw [actualPortRawFirstFilled432 P k U hU X]
  let N:=CSide m B
  let s:=Tset N
  let C:=postC X
  rw [touchP]
  have hc: Cᵀ= -C:=starC (hook X ∘ node) (fun i=>hookN X (node i))
  have hCReal:cc C=C:=actualPortPostCReal432 N X
  have hP:=frame_first P.topB P.baseY (P.couture k firstM) hU
  have hBC:Commute (cutM s) C:=stoneQ X
  have href:‖pf C s‖=1:=pf_unit s ⟨C,LxxX X⟩ hc hBC
  have he:filled (cutM s) C=mateK N:=by
    rw [←touchP N]
    exact constB (hook X ∘ node) (fun i=>hookN X (node i))
  have h:=actualPortNativeSeaChargePf432 (spar j firstM U) C hP s ht hc hCReal (actualPortSparFirstPairExact432 P k U hU X) hBC href
  dsimp only at h
  rw [he] at h
  exact h
end
end Paper
#print axioms Paper.actualPortRawFirstNativePf432
