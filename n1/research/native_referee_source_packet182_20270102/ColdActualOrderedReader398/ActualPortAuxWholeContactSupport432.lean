import ActualPortScaleGrassGeneric432
import ActualPortTargetHeatOrderedCut432
import ActualPortAuxSupportedContactPoly432
import ActualPortTargetRawPastWord432
/-! The actual full fixed auxiliary contraction and mass source
scale preserve the true target past subalgebra. The extracted
whole-word operator can have arbitrary finite degree and need
not be a product of local marks. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix Finset Module
noncomputable section
set_option maxHeartbeats 1000000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
local notation "n"=>Tx N (Fin 3)
def actualPortTargetPastIndex432:Set n:={i|(i.1 3).valMinAbs<0}
theorem actualPortTargetPastSupported432:
    actualPortTargetPastGrass432 N≤actualPortContactSupportedAlg432 (actualPortTargetPastIndex432 (N:=N)):=by
  unfold actualPortTargetPastGrass432
  apply Algebra.adjoin_le
  rintro g ⟨x,b,a,hx,rfl⟩
  exact actualPortContactSupportedGen432 _ _ hx
theorem actualPortAuxWholeContactPast432(A:Op n)(O:actualPortGrass432 n)
    (hO:O∈actualPortTargetPastGrass432 N):
    actualPortAuxWholeContactPoly432 A O∈actualPortTargetPastGrass432 N:=by
  have hs:=actualPortTargetPastSupported432 (N:=N) hO
  change O∈Submodule.span ℂ (actualPortContactSupportedBasis432 (actualPortTargetPastIndex432 (N:=N))) at hs
  change actualPortAuxWholeContactLinear432 A O∈actualPortTargetPastGrass432 N
  clear hO
  induction hs using Submodule.span_induction with
  | mem O hO=>
    rcases hO with ⟨s,hs,rfl⟩
    rw [actualPortAuxWholeContactBasis432]
    exact actualPortCenteredContactPastSupport432 A 1 1 _
      (fun i hi=>hs i ((actualPortContactBasisWordMem432 s i).mp hi))
  | zero=>rw [map_zero];exact Subalgebra.zero_mem _
  | add x y hx hy h1 h2=>rw [map_add];exact Subalgebra.add_mem _ h1 h2
  | smul a x hx h1=>rw [map_smul];exact Subalgebra.smul_mem _ h1 _
local instance : DecidableEq (Tx N (Fin 3)):=LinearOrder.toDecidableEq
theorem actualPortPhysicalScalarPast432(a:ℂ)(O:actualPortGrass432 n)
    (hO:O∈actualPortTargetPastGrass432 N):
    ExteriorAlgebra.map (a • (1:Op n)).toLin' O∈actualPortTargetPastGrass432 N:=by
  let f:=ExteriorAlgebra.map (a • (1:Op n)).toLin'
  have h:actualPortTargetPastGrass432 N≤(actualPortTargetPastGrass432 N).comap f:=by
    unfold actualPortTargetPastGrass432
    apply Algebra.adjoin_le
    rintro x ⟨y,b,c,hy,rfl⟩
    change f (actualPortGrassGen432 (y,b,c))∈actualPortTargetPastGrass432 N
    have he:f (actualPortGrassGen432 (y,b,c))=a • actualPortGrassGen432 (y,b,c):=by
      unfold f
      exact @actualPortScaleGrassGenGeneric432 n _ _ a (y,b,c)
    rw [he]
    exact Subalgebra.smul_mem _ (actualPortTargetRawPastGenerator432 y hy b c) _
  exact h hO
end
end Paper
#print axioms Paper.actualPortTargetPastSupported432
#print axioms Paper.actualPortAuxWholeContactPast432
#print axioms Paper.actualPortPhysicalScalarPast432
