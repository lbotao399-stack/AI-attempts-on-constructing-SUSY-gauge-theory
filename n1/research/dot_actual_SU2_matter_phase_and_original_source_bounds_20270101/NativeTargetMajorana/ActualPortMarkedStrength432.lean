import ActualPortNativeLightGaugePlaquette432
import ActualPortAdjointLightIntertwiner432
import ActualPortMajoranaFieldBerezin432
import ActualPortGrassmannCongruence432

/-! Literal doubled physical plaquette F and marked Fλ in the same
constant Majorana change of field basis, preserving the generator
location, spin and numerical factor 2i. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 800000

def actualPortTargetStrengthLight432 {N:Side}(U:TargetNativeGaugeField (N*2))
    (x:Site N)(rho sigma:Fin 4)(a:Fin 3):ℂ :=
  Matrix.trace (actualPortTargetPauli432 a *
    (actualPortTargetPlaquette432 U
      (fun i=>((2*(x i).val+1:ℕ):ZMod (N*2:ℕ+).val)) rho sigma).val) /
    (2*Complex.I)

def actualPortNativeStrengthPauli432 {N:Side}
    (U:YM.Wilson.Config YM.CF.SU.group (YM.CF.Cube.More N))
    (x:Site N)(rho sigma:Fin 4)(a:Fin 3):ℂ :=
  Matrix.trace (actualPortTargetPauli432 a *
    YM.CF.SU.fund
      (YM.Lattice.travel U (YM.CF.Cube.node x) (YM.Lattice.square rho sigma))) /
    (2*Complex.I)

theorem actualPortMarkedStrengthGeometry432 {N:Side}
    (U:YM.Wilson.Config YM.CF.SU.group (YM.CF.Cube.More N))
    (x:Site N)(rho sigma:Fin 4)(a:Fin 3):
    actualPortTargetStrengthLight432 (actualPortNativeGaugeField432 U) x rho sigma a =
      actualPortNativeStrengthPauli432 U x rho sigma a := by
  unfold actualPortTargetStrengthLight432 actualPortNativeStrengthPauli432
  rw [←actualPortDoubledNativeNode432,←actualPortNativeLightPlaquette432,actualPortSU2MatrixValue432]

theorem actualPortMarkedGeneratorTransport432 (N:Side)[LinearOrder (Tx N (Fin 3))]
    (x:Site N)(s:SpinIdx)(a:Fin 3):
    ExteriorAlgebra.map ((actualPortColorChange432 N actualPortMajoranaColorUnit432).valᵀ).toLin'
      (actualPortGrassGen432 (x,s,a)) =
      ∑ b:Fin 3,actualPortAdjointLightMajoranaIntertwiner432 a b •
       actualPortGrassGen432 (x,s,b) := by
  unfold actualPortGrassGen432
  rw [ExteriorAlgebra.map_apply_ι]
  have h : ((actualPortColorChange432 N actualPortMajoranaColorUnit432).valᵀ).toLin'
    (Pi.single (x,s,a) 1) = ∑ b:Fin 3,
      actualPortAdjointLightMajoranaIntertwiner432 a b •
       (Pi.single (x,s,b) 1:Tx N (Fin 3)→ℂ) := by
    ext ⟨y,t,b⟩
    rw [Matrix.toLin'_apply,Matrix.mulVec_single_one]
    by_cases hs:x=y
    · subst y
      by_cases ht:s=t
      · subst t
        simp [actualPortColorChange432,actualPortMajoranaColorUnit432,Matrix.transpose_apply,
          jump_apply,Matrix.kronecker_apply,Pi.single_apply]
      · simp [actualPortColorChange432,actualPortMajoranaColorUnit432,Matrix.transpose_apply,
          jump_apply,Matrix.kronecker_apply,Pi.single_apply,ht,Ne.symm ht]
    · simp [actualPortColorChange432,actualPortMajoranaColorUnit432,Matrix.transpose_apply,
        jump_apply,Matrix.kronecker_apply,Pi.single_apply,hs,Ne.symm hs]
  have hi := congrArg (ExteriorAlgebra.ι ℂ) h
  simp only [map_sum,map_smul] at hi
  convert hi using 1 <;> try congr 1 <;> try exact Subsingleton.elim _ _
  · ext i
    simp [Matrix.toLin'_apply,Pi.single_apply]
  · funext b
    congr 2
    ext i
    simp [Pi.single_apply]

theorem actualPortMarkedStrengthTransport432 (N:Side)[LinearOrder (Tx N (Fin 3))]
    (x:Site N)(s:SpinIdx)(F:Fin 3→ℂ):
    ExteriorAlgebra.map ((actualPortColorChange432 N actualPortMajoranaColorUnit432).valᵀ).toLin'
      (∑ a:Fin 3,F a • actualPortGrassGen432 (x,s,a)) =
      ∑ b:Fin 3,(∑ a:Fin 3,F a*actualPortAdjointLightMajoranaIntertwiner432 a b) •
        actualPortGrassGen432 (x,s,b) := by
  simp only [map_sum,map_smul,actualPortMarkedGeneratorTransport432,Finset.smul_sum,
    smul_smul,Finset.sum_smul]
  exact Finset.sum_comm

end
end Paper
#print axioms Paper.actualPortMarkedStrengthGeometry432
#print axioms Paper.actualPortMarkedGeneratorTransport432
#print axioms Paper.actualPortMarkedStrengthTransport432
