import ActualPortAuxPhysicalMassCoeffScale432
import ActualPortCenteredAdditiveScale432
/-! Actual whole separated ordinary physical source, exact centered
PRE and additive ordinary Gaussian. Same local coefficients, inverse
source scale and contact adjustment, ONE auxiliary reference scalar.
No division by any interacting field configuration. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {N:Side}[LinearOrder (AuxTx432 N)][LinearOrder (AuxTx432 N⊕AuxTx432 N)]
def actualPortGeneralScaledRoster432(b:ℂ)(w:List (Site N×ActualPortLocalConstCoeff432)):=
  w.map fun e=>(e.1,actualPortGeneralScaledConstCoeff432 b e.1 e.2)
theorem actualPortScalarExteriorInverse432(a b:ℂ)(hab:a*b=1)(O:actualPortGrass432 (AuxTx432 N)):
    ExteriorAlgebra.map (a • (1:Op (AuxTx432 N))).toLin'
      (ExteriorAlgebra.map (b • (1:Op (AuxTx432 N))).toLin' O)=O:=by
  change ((ExteriorAlgebra.map (a • (1:Op (AuxTx432 N))).toLin').comp
    (ExteriorAlgebra.map (b • (1:Op (AuxTx432 N))).toLin')) O=_
  rw [ExteriorAlgebra.map_comp_map,←Matrix.toLin'_mul,smul_mul_smul_comm,one_mul,hab,one_smul,
    Matrix.toLin'_one,ExteriorAlgebra.map_id]
  rfl

theorem actualPortAuxCenteredAdditiveOrdinary432:
    ∃ρ:ℂ,ρ≠0 ∧ ∀(K:Op (AuxTx432 N))(q a b:ℂ)(ha:a≠0)(hq:a*a*q=1)(hab:a*b=1)
      (w:List (Site N×ActualPortLocalConstCoeff432)),(w.map Prod.fst).Nodup→
      actualPortBerezinLight432 (actualPortGrassGaussian432
        (actualPortAuxPreKernel432 (actualPortAuxPhysicalCharge432 N) (q • K))*
          actualPortAuxFirstAlg432 (((actualPortGeneralScaledRoster432 b w).map
            fun e=>actualPortGeneralConstPre432 e.1 e.2).prod))=
      (ρ*(a^Fintype.card (AuxTx432 N))⁻¹)*actualPortBerezinLight432
        (actualPortGrassGaussian432 K*((w.map fun e=>actualPortGeneralConstOrdinary432 e.1 e.2).prod)):=by
  obtain ⟨ρ,hρ,h⟩:=actualPortGeneralConstPhysicalOrdinarySeparated432 (N:=N)
  refine ⟨ρ,hρ,fun K q a b ha hq hab w hw=>?_⟩
  let w' :=actualPortGeneralScaledRoster432 b w
  have hw':(w'.map Prod.fst).Nodup:=by simpa [w',actualPortGeneralScaledRoster432,List.map_map,Function.comp_def] using hw
  rw [h (q • K) w' hw']
  have hm:((w'.map fun e=>actualPortGeneralConstOrdinary432 e.1 e.2).prod)=
      ExteriorAlgebra.map (b • (1:Op (AuxTx432 N))).toLin'
        ((w.map fun e=>actualPortGeneralConstOrdinary432 e.1 e.2).prod):=by
    unfold w' actualPortGeneralScaledRoster432
    rw [List.map_map]
    exact (actualPortGeneralConstOrdinaryWordScale432 b w).symm
  rw [hm,actualPortCenteredAdditiveScale432 K q a ha hq]
  have hde:(fun x y:AuxTx432 N=>LinearOrder.toDecidableEq x y)=
      (fun x y:AuxTx432 N=>instDecidableEqProd x y):=by
    funext x y;exact Subsingleton.elim _ _
  try rw [hde]
  rw [actualPortScalarExteriorInverse432 a b hab]
  ring
end
end Paper
#print axioms Paper.actualPortScalarExteriorInverse432
#print axioms Paper.actualPortAuxCenteredAdditiveOrdinary432
