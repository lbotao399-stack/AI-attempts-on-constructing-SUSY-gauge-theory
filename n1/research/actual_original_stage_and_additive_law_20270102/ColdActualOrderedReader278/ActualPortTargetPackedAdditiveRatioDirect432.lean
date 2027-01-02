import ActualPortTargetPackedCenteredRatioDirect432
import ActualPortTargetAdditiveMatrixHeatRatio432
/-! Direct finite actual packed heat/mass marked law to the literal
additive matrix CFC target. Same raw doubled U, physical Wilson
weight, scalar mass and inverse source contact map; EMPTY undergoes
the identical mass law. No separate coefficient fit, no per-fibre
normalization, no interacting nonzero or continuum assumption. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
local instance : DecidableEq (Tx N (Fin 3)) := LinearOrder.toDecidableEq
def actualPortPackedAdditivePreSource432(b:ℂ)
    (w:Bkg (More N)→List (Site N×ActualPortLocalConstCoeff432))(U:Bkg (More N)):
    actualPortGrass432 (Tx N (Fin 3)):=
  (((actualPortGeneralScaledRoster432 b (w U)).map
    fun e=>actualPortGeneralConstPre432 e.1 e.2).prod)
theorem actualPortTargetPackedAdditiveRatioDirect432(β rCut:ℝ)(d:Site N)(u mu:ℝ)(hmu: -1<mu)
    (w:Bkg (More N)→List (Site N×ActualPortLocalConstCoeff432))(hw:∀U,((w U).map Prod.fst).Nodup):
    let r:ℂ:=(mu/(1+mu):ℝ)
    let a:ℂ:=(Real.sqrt (1+mu):ℝ)
    let b:ℂ:=a⁻¹
    actualPortNativePackedAffineHeatIntegral432 β rCut d (u/2)
      (actualPortCenteredPackedSource432 r b (actualPortPackedAdditivePreSource432 b w))/
      actualPortNativePackedAffineHeatIntegral432 β rCut d (u/2)
        (actualPortCenteredPackedSource432 r b (fun _=>1))=
    actualPortTargetAdditiveMatrixHeatIntegral432 β rCut d u mu w/
      actualPortTargetAdditiveMatrixHeatIntegral432 β rCut d u mu (fun _=>[]):=by
  intro r a b
  obtain ⟨ha,hb,hqa,hqb,hab⟩:=actualPortCenteredAdditiveRoot432 mu hmu
  have hac:a≠0:=by unfold a;exact_mod_cast ha.ne'
  have hq:a*a*(1-r)=1:=by unfold a r;exact_mod_cast hqa
  have hbc:a*b=1:=by unfold b;exact mul_inv_cancel₀ hac
  have hbb:b*b=1-r:=by
    apply mul_left_cancel₀ (mul_ne_zero hac hac)
    calc
      _=(a*b)*(a*b):=by ring
      _=1:=by rw [hbc,one_mul]
      _=_:=hq.symm
  have h1:=actualPortTargetPackedCenteredRatioDirect432 β rCut d u r a b hq hbb hbc
    (actualPortPackedAdditivePreSource432 b w)
  have h2:=actualPortTargetCenteredAdditiveRatio432 β rCut d u mu hmu w hw
  have h3:=actualPortTargetAdditiveMatrixHeatRatio432 β rCut d u mu w
  rw [h1,h3]
  change actualPortTargetCenteredPreHeatIntegral432 β rCut d u mu w/
      actualPortTargetCenteredPreHeatIntegral432 β rCut d u mu (fun _=>[])=_
  exact h2
end
end Paper
#print axioms Paper.actualPortTargetPackedAdditiveRatioDirect432
