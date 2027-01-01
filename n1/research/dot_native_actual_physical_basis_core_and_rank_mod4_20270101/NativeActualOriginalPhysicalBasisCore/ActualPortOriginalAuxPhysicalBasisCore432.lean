import ActualPortAuxBlockBasis432
import ActualPortGrassExteriorReindex432
import ActualPortRawFirstTargetUnmarkedAll432
import ActualPortOriginalMarkedNativeFiber432

/-! Literal doubled physical color basis and actual native Single/helix
enumeration for the full original Elys marked kernel. The fixed
nonzero orientation is independent of gauge field and marked operator.
The same native firstM source is used at its stored antiperiodic cut. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000

theorem actualPortAuxBlockReindex432 {n m:Type*}[Fintype n][LinearOrder n][Fintype m][LinearOrder m]
    (e:n≃m)(A B:Op n):
    (fun i j:(m⊕m)=>actualPortAuxBlockKernel432 A B
        ((e.sumCongr e).symm i) ((e.sumCongr e).symm j))=
      actualPortAuxBlockKernel432 (fun i j=>A (e.symm i) (e.symm j))
        (fun i j=>B (e.symm i) (e.symm j)) :=by
  ext i j
  cases i <;> cases j <;> rfl

variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

def actualPortPhysicalSingleEquiv432 (N:Side):Tx N (Fin 3)≃Single N:=
  (actualPortMatterFieldEquiv432 N).trans (helix N).symm

def actualPortPhysicalToOriginalAux432 (N:Side)
    (O:actualPortGrass432 (Tx N (Fin 3)⊕Tx N (Fin 3))):
    actualPortGrass432 (Single N⊕Single N):=
  actualPortExteriorReindex432
    ((actualPortPhysicalSingleEquiv432 N).sumCongr (actualPortPhysicalSingleEquiv432 N))
    (ExteriorAlgebra.map ((actualPortAuxBlockBasis432
      (actualPortColorChange432 N actualPortMajoranaColorUnit432).val)ᵀ).toLin' O)

theorem actualPortOriginalChargeReindex432 (X:Sheen m B):
    let N:=CSide m B
    let f:=actualPortPhysicalSingleEquiv432 N
    let A0:=actualIndexReindex432 (actualPortMatterFieldEquiv432 N)
      (Cfield (hook X ∘ node)*spin N Slot grading)
    actualIndexReindex432 f.symm A0=
      postC X*(tickA N-((1:Op (Single N))-tickA N)):=by
  dsimp only
  rw [actualPortRawFirstReferenceReindex432 X]
  ext i j
  change (Cfield (hook X ∘ node)*spin (CSide m B) Slot grading)
    ((actualPortMatterFieldEquiv432 (CSide m B)) ((actualPortPhysicalSingleEquiv432 (CSide m B)).symm i))
    ((actualPortMatterFieldEquiv432 (CSide m B)) ((actualPortPhysicalSingleEquiv432 (CSide m B)).symm j))=
    (Cfield (hook X ∘ node)*spin (CSide m B) Slot grading) ((helix (CSide m B)) i) ((helix (CSide m B)) j)
  simp [actualPortPhysicalSingleEquiv432]

theorem actualPortOriginalQuadraticReindex432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B):
    let N:=CSide m B
    let f:=actualPortPhysicalSingleEquiv432 N
    let B0:=actualIndexReindex432 (actualPortMatterFieldEquiv432 N)
      (Cfield (hook X ∘ node)*spin N Slot grading*(frame matter (links U) (northZ m B)).overlap)
    actualIndexReindex432 f.symm B0=
      postC X*(tickA N-((1:Op (Single N))-tickA N))*
        (tickA N*spar j firstM U+((1:Op (Single N))-tickA N)*((1:Op (Single N))-spar j firstM U)):=by
  dsimp only
  rw [actualPortRawFirstQuadraticReindex432 P k U hU X]
  ext i j
  change (Cfield (hook X ∘ node)*spin (CSide m B) Slot grading*(frame matter (links U) (northZ m B)).overlap)
    ((actualPortMatterFieldEquiv432 (CSide m B)) ((actualPortPhysicalSingleEquiv432 (CSide m B)).symm i))
    ((actualPortMatterFieldEquiv432 (CSide m B)) ((actualPortPhysicalSingleEquiv432 (CSide m B)).symm j))=
    (Cfield (hook X ∘ node)*spin (CSide m B) Slot grading*(frame matter (links U) (northZ m B)).overlap)
    ((helix (CSide m B)) i) ((helix (CSide m B)) j)
  simp [actualPortPhysicalSingleEquiv432]

theorem actualPortMarkedNativeKernelBlock432 {n:Type*}[Fintype n][LinearOrder n](C G D:Op n):
    actualPortMarkedNativeKernel432 C G D=actualPortAuxBlockKernel432 (C*G) (C*G*D):=by
  unfold actualPortMarkedNativeKernel432 actualPortAuxBlockKernel432
  congr 1 <;> noncomm_ring

end
end Paper
#print axioms Paper.actualPortAuxBlockReindex432
#print axioms Paper.actualPortOriginalChargeReindex432
#print axioms Paper.actualPortOriginalQuadraticReindex432
#print axioms Paper.actualPortMarkedNativeKernelBlock432
