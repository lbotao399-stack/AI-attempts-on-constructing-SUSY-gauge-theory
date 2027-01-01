import ActualPortMarkedStrength432
import YM.CF.Fixed.Geometry
/-! Genuine original time reflection acts on the physical square by
the signed rotation of every directed step, at the actual reflected
matter node. This is not identified with a new forward square; a
temporal step is reversed exactly. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.Lattice Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 500000

def actualPortPhysicalSignedStrength432 {N:Side}(U:Bkg (More N))(x:Site N)(w:Walk)(a:Fin 3):ℂ:=
  Matrix.trace (actualPortTargetPauli432 a*YM.CF.SU.fund (travel U (node x) w))/(2*Complex.I)

theorem actualPortPhysicalReflectedStrengthPath432 {N:Side}(U:Bkg (More N))(i:Axis)
    (x:Site N)(rho sigma:Axis)(a:Fin 3):
    actualPortTargetStrengthLight432 (actualPortNativeGaugeField432 (YM.CF.Fixed.reflConfig N i U)) x rho sigma a=
      actualPortPhysicalSignedStrength432 U (YM.CF.Fixed.partnerSite N i x)
        ((square rho sigma).map (·.rotate (Signed.mirror i))) a:=by
  rw [actualPortMarkedStrengthGeometry432]
  unfold actualPortNativeStrengthPauli432 actualPortPhysicalSignedStrength432
  rw [show YM.CF.Fixed.reflConfig N i U=pull (Signed.mirror i) 0 U from rfl,travel_pull]
  rw [show affine (Signed.mirror i) 0 (node x)=node (YM.CF.Fixed.partnerSite N i x) from by
    rw [YM.CF.Fixed.node_partner];simp [affine]]

theorem actualPortPhysicalReflectedStrengthClosed432 {N:Side}(i:Axis)(x:Site N)(rho sigma:Axis):
    stop (node (YM.CF.Fixed.partnerSite N i x)) ((square rho sigma).map (·.rotate (Signed.mirror i)))=
      node (YM.CF.Fixed.partnerSite N i x):=by
  have h:∀(s:Signed)(w:Walk)(z:Site (More N)),
    stop (s.act z) (w.map (·.rotate s))=s.act (stop z w):=by
    intro s w
    induction w with
    | nil=>intro z;rfl
    | cons d w ih=>
      intro z
      simp only [List.map_cons,stop,Step.vec_rotate]
      rw [←Signed.act_add,ih]
  rw [YM.CF.Fixed.node_partner,h,square_stop]
end
end Paper
#print axioms Paper.actualPortPhysicalReflectedStrengthPath432
#print axioms Paper.actualPortPhysicalReflectedStrengthClosed432
