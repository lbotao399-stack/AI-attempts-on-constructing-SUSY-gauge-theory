import ActualPortDoubledNativeLinks432

/-! Native gauge transformation and each ordered plaquette are carried
to the target's literal gauge transformations and plaquettes, using the
same positively oriented links and true group inverse. -/
namespace Paper
open YM YM.Lattice
noncomputable section
set_option maxHeartbeats 400000

def actualPortTargetUnitStep432 {N:ℕ+}(i:Fin 4):Site N:=Pi.single i 1
def actualPortTargetPlaquette432 {N:ℕ+}(U:TargetNativeGaugeField N)(x:Site N)(i j:Fin 4):TargetMatrixSU2 :=
  U (x,i)*U (x+actualPortTargetUnitStep432 i,j)*(U (x,j)*U (x+actualPortTargetUnitStep432 j,i))⁻¹

theorem actualPortNativeLightGauge432 {N : ℕ+}
    (U : YM.Wilson.Config YM.CF.SU.group N) (g : Site N → YM.CF.SU.E) :
    actualPortNativeGaugeField432 (YM.Lattice.gauge g U) =
      (fun e => actualPortSU2MatrixEquiv432 (g e.1) *
        actualPortNativeGaugeField432 U e *
        (actualPortSU2MatrixEquiv432 (g (e.1 + actualPortTargetUnitStep432 e.2)))⁻¹) := by
  funext e
  unfold actualPortNativeGaugeField432 YM.Lattice.gauge
  rw [map_mul,map_mul,map_inv]
  rfl

theorem actualPortNativeLightPlaquette432 {N:ℕ+}
    (U:YM.Wilson.Config YM.CF.SU.group N)(x:Site N)(i j:Fin 4) :
    actualPortSU2MatrixEquiv432 (YM.Lattice.travel U x (YM.Lattice.square i j)) =
      actualPortTargetPlaquette432 (actualPortNativeGaugeField432 U) x i j := by
  simp only [YM.Lattice.square,YM.Lattice.travel,YM.Lattice.Step.pos_read,YM.Lattice.Step.neg_read,
    YM.Lattice.Step.vec_pos,YM.Lattice.Step.vec_neg, map_mul,map_inv,map_one,mul_one]
  rw [show x+YM.Lattice.step i+YM.Lattice.step j-YM.Lattice.step i=x+YM.Lattice.step j by abel,
    show x+YM.Lattice.step i+YM.Lattice.step j+-YM.Lattice.step i-YM.Lattice.step j=x by abel]
  simp only [actualPortTargetPlaquette432,_root_.mul_inv_rev,mul_assoc]
  rfl

theorem actualPortNativeLightFaceTrace432 {N:ℕ+}
    (U:YM.Wilson.Config YM.CF.SU.group N)(p:YM.Lattice.Face (ZMod N.val)) :
    (YM.CF.SU.group.mat (YM.Lattice.faceValue U p)).trace.re =
      (actualPortTargetPlaquette432 (actualPortNativeGaugeField432 U) p.1 p.2.val.1 p.2.val.2).val.trace.re := by
  rw [← actualPortNativeLightPlaquette432 U p.1 p.2.val.1 p.2.val.2]
  rfl

end
end Paper
#print axioms Paper.actualPortNativeLightGauge432
#print axioms Paper.actualPortNativeLightPlaquette432
#print axioms Paper.actualPortNativeLightFaceTrace432
