import ActualPortRawFirstModelBerezin432
import ActualPortNativeTargetGaussian432

/-! One undivided equality from literal original Elys first-male
amplitude to the target finite unmarked ordinary Gaussian, with
reference charge and physical cutoff links unchanged. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

theorem actualPortRawFirstTargetCoordBerezin432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B)
    (ht:(spar j firstM U).trace=(Tset (CSide m B)).card)
    [LinearOrder (Tx (CSide m B) (Fin 3))]:
    let N:=CSide m B
    let C:=Cfield (hook X ∘ node)*spin N Slot grading
    let D:=(frame matter (links U) (northZ m B)).overlap
    let f:=actualPortMatterFieldEquiv432 N
    actualPortBerezinLight432 (actualPortGrassGaussian432 (actualIndexReindex432 f (C*D)))=
      actualPortBerezinLight432 (actualPortGrassGaussian432 (actualIndexReindex432 f C))*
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
  let f:=actualPortMatterFieldEquiv432 N
  let q:=(helix N).trans f.symm
  have he:=actualPortRawFirstReindexBerezin432 P k U hU X ht q
  have Aeq:A0=actualIndexReindex432 (helix N)
    (Cfield (hook X ∘ node)*spin N Slot grading*(frame matter (links U) (northZ m B)).overlap):=
    actualPortRawFirstQuadraticReindex432 P k U hU X
  have Req:R0=actualIndexReindex432 (helix N)
    (Cfield (hook X ∘ node)*spin N Slot grading):=actualPortRawFirstReferenceReindex432 X
  have inv:∀ M:Op (Model N),portW q (actualIndexReindex432 (helix N) M)=actualIndexReindex432 f M:=by
    intro M; ext i j
    change M ((helix N) ((helix N).symm (f i))) ((helix N) ((helix N).symm (f j)))=M (f i) (f j)
    simp
  change actualPortBerezinLight432 (actualPortGrassGaussian432 (portW q A0))=
    actualPortBerezinLight432 (actualPortGrassGaussian432 (portW q R0))*z at he
  rw [Aeq,Req,inv,inv] at he
  exact he

theorem actualPortRawFirstTargetUnmarked432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B)
    (ht:(spar j firstM U).trace=(Tset (CSide m B)).card)
    [LinearOrder (Tx (CSide m B) (Fin 3))]:
    let N:=CSide m B
    let C:=spin N (Fin 3) actualPortTargetChargeLight432
    let D:=(frame actualPortRealColorHom432 (links U) (northZ m B)).overlap
    actualPortBerezinLight432 (actualPortGrassGaussian432 (C*D))=
      actualPortBerezinLight432 (actualPortGrassGaussian432 C)*
        star (inner ℂ (mateK N) (changeM P U firstM)) := by
  dsimp only
  let N:=CSide m B
  let v:=hook X ∘ node
  have hSafe:Safe (frame matter (links U) (northZ m B)).H:=
    band matter (links U) (northZ m B) (plaq_lens P.baseY hU)
  have h:=actualPortRawFirstTargetCoordBerezin432 P k U hU X ht
  have hA:=actualPortNativeTargetGauss432 (links U) (northZ m B) v hSafe (1:actualPortGrass432 (Tx N (Fin 3)))
  simp only [map_one,mul_one] at hA
  have hC:=actualPortMajoranaFieldBerezin432 N
    (actualPortGrassGaussian432 (spin N (Fin 3) actualPortTargetChargeLight432))
  have hg:=actualPortGrassMapGaussian432
    ((actualPortColorChange432 N actualPortMajoranaColorUnit432).valᵀ)
    (spin N (Fin 3) actualPortTargetChargeLight432)
  rw [transpose_transpose,
    show (actualPortColorChange432 N actualPortMajoranaColorUnit432).val=actualPortMajoranaFieldRaw432 N from rfl,
    actualPortFullChiralCongruence432 N v] at hg
  have hC' : actualPortBerezinLight432
      (actualPortGrassGaussian432 (actualIndexReindex432 (actualPortMatterFieldEquiv432 N)
       (Cfield v*spin N Slot grading)))=
      actualPortBerezinLight432 (actualPortGrassGaussian432 (spin N (Fin 3) actualPortTargetChargeLight432)) := by
    rw [←hg]
    convert hC using 1 <;> try congr 1 <;> try exact Subsingleton.elim _ _
  rw [←hA,←hC']
  exact h

end
end Paper
#print axioms Paper.actualPortRawFirstTargetCoordBerezin432
#print axioms Paper.actualPortRawFirstTargetUnmarked432
