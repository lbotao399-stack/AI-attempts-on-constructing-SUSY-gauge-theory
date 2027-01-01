import ActualPortRawFirstModelBerezin432
import ActualPortRawFirstNativePfAll432

/-! Same original re-enumeration with all actual spectral ranks. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

theorem actualPortRawFirstReindexBerezinAll432 {n:Type*}[Fintype n][LinearOrder n]
    (P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B)
    (q:Single (CSide m B)≃n):
    let N:=CSide m B
    let B0:=tickA N
    let P0:=spar j firstM U
    let C0:=postC X
    let G0:=B0-(1-B0)
    let D0:=B0*P0+(1-B0)*(1-P0)
    actualPortBerezinLight432 (actualPortGrassGaussian432 (portW q (C0*G0*D0)))=
      actualPortBerezinLight432 (actualPortGrassGaussian432 (portW q (C0*G0)))*
        star (inner ℂ (mateK N) (changeM P U firstM)) := by
  dsimp only
  let N:=CSide m B
  let B0:=tickA N
  let P0:=spar j firstM U
  let C0:=postC X
  let G0:=B0-(1-B0)
  let D0:=B0*P0+(1-B0)*(1-P0)
  let A0:=C0*G0*D0
  let R0:=C0*G0
  let z:=star (inner ℂ (mateK N) (changeM P U firstM))
  have hp:pf A0 Finset.univ=pf R0 Finset.univ*z:=by
    dsimp [A0,R0,z,G0,D0,B0,C0,P0,N]
    exact actualPortRawFirstNativePfAll432 P k U hU X
  have hskew:A0ᵀ= -A0 ∧ R0ᵀ= -R0:=by
    have hC:C0ᵀ= -C0:=starC (hook X ∘ node) (fun i=>hookN X (node i))
    have hCr:cc C0=C0:=actualPortPostCReal432 N X
    have hP:=frame_first P.topB P.baseY (P.couture k firstM) hU
    have hBC:Commute (cutM (Tset N)) C0:=stoneQ X
    simpa only [←touchP N] using actualPortNativeChargeSkew432 _ _ hP _
      hC hCr (actualPortSparFirstPairExact432 P k U hU X) hBC
  exact actualPortBerezinRelativeReindex432 q A0 R0 z hskew.1 hskew.2 hp

theorem actualPortRawFirstModelBerezinAll432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B)
    :
    let N:=CSide m B
    let C:=Cfield (hook X ∘ node)*spin N Slot grading
    let D:=(frame matter (links U) (northZ m B)).overlap
    actualPortBerezinLight432 (actualPortGrassGaussian432 (C*D))=
      actualPortBerezinLight432 (actualPortGrassGaussian432 C)*
        star (inner ℂ (mateK N) (changeM P U firstM)) := by
  dsimp only
  let N:=CSide m B
  let B0:=tickA N
  let P0:=spar j firstM U
  let C0:=postC X
  let G0:=B0-(1-B0)
  let D0:=B0*P0+(1-B0)*(1-P0)
  let A0:=C0*G0*D0
  let R0:=C0*G0
  let z:=star (inner ℂ (mateK N) (changeM P U firstM))
  have he:=actualPortRawFirstReindexBerezinAll432 P k U hU X (helix N)
  have Aeq:A0=actualIndexReindex432 (helix N)
    (Cfield (hook X ∘ node)*spin N Slot grading*(frame matter (links U) (northZ m B)).overlap):=
    actualPortRawFirstQuadraticReindex432 P k U hU X
  have Req:R0=actualIndexReindex432 (helix N)
    (Cfield (hook X ∘ node)*spin N Slot grading):=actualPortRawFirstReferenceReindex432 X
  have inv:∀ M:Op (Model N),portW (helix N) (actualIndexReindex432 (helix N) M)=M:=by
    intro M; ext i j
    change M ((helix N) ((helix N).symm i)) ((helix N) ((helix N).symm j))=M i j
    simp
  change actualPortBerezinLight432 (actualPortGrassGaussian432 (portW (helix N) A0))=
    actualPortBerezinLight432 (actualPortGrassGaussian432 (portW (helix N) R0))*z at he
  rw [Aeq,Req,inv,inv] at he
  exact he

end
end Paper
#print axioms Paper.actualPortRawFirstReindexBerezinAll432
#print axioms Paper.actualPortRawFirstModelBerezinAll432
