import ActualPortTargetNativePackedSeedThermal432
import ActualPortTargetPackedNegativeMassNativeOrdered432
/-! Literal actual negative-J seedR/filled reference, native dg H
kinetic exp at u/2 and original packed analytic mass before mark.
Same physical common i phase maps this original native state read
to actual positive PRE Gaussian mark. No independent heat source. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset NormedSpace
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1300000
section RawRead
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
def actualPortPackedNegativeWaveRead432(s:Finset n)(J C:Op n)(r:ℂ)
    (hSupport:∀i j,j∉s→(J*cutM s) i j=0)(O:actualPortGrass432 n)(w:Wave n):ℂ:=
  let B:=cutM sᶜ
  actualPortMarkedNativeFiber432 s (-J) B []*
    star (inner ℂ (filled B (-J))
      (acts (actualPortPackedNegativeMark432 s J hSupport O)
        (acts (exp (star r • actualPortPackedMassB432 s (-J) C)) w)))
end RawRead
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
local instance : DecidableEq (Tx N (Fin 3)) := LinearOrder.toDecidableEq

def actualPortTargetNegativeNativeSeedToPackedRead432(U:Bkg (More N))(d:Site N)(u:ℝ)(r:ℂ)
    (O:actualPortGrass432 (Tx N (Fin 3))) :=
  let h:=actualPortTargetNativePackedSeedThermal432 U d u
  congrArg (actualPortPackedNegativeWaveRead432 (actualPortTargetLowerCut432 N)
    (spin N (Fin 3) spinJ) (spin N (Fin 3) actualPortTargetChargeLight432) r
    (actualPortTargetPhysicalCutSupportOrdered432 N) O) h

def actualPortTargetNegativeNativeSeedMassRead432(U:Bkg (More N))(d:Site N)(u:ℝ)(r:ℂ)
    (O:actualPortGrass432 (Tx N (Fin 3))) :=
  (actualPortTargetNegativeNativeSeedToPackedRead432 U d u r O).trans
    (actualPortTargetPackedNegativeMassNativeOrdered432 U d u r O)

end
end Paper
#print axioms Paper.actualPortTargetNegativeNativeSeedToPackedRead432
#print axioms Paper.actualPortTargetNegativeNativeSeedMassRead432
