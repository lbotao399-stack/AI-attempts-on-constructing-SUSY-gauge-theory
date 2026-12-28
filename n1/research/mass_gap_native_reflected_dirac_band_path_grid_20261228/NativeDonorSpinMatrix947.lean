import XuGap.NativeDonorSpinBridge947
namespace XuGap.NativeDonorSpinMatrix947
noncomputable section
open Complex
open scoped Matrix BigOperators
open XuGap.MagneticSpin947 XuGap.NativeDonorSpinBridge947
abbrev Mat:=Matrix (Fin 4) (Fin 4) ℂ

/-- Literal upstream gammaOp, grading, spinJ from
OpenAI-chiral-20261115 commit 986dd35e0c0c930b90b0cd5886fb066ff7126be0,
YM/CF/Lattice/Cliff.lean. Here matrix action on EuclideanSpace is
proved equal to the explicit kernel bridge rows. -/
def donorGammaMat : Fin 4→Mat:=![
  !![0,0,0,-I;0,0,-I,0;0,I,0,0;I,0,0,0],
  !![0,0,0,-1;0,0,1,0;0,1,0,0;-1,0,0,0],
  !![0,0,-I,0;0,0,0,I;I,0,0,0;0,-I,0,0],
  !![0,0,1,0;0,0,0,1;1,0,0,0;0,1,0,0]]
def donorGradeMat:Mat:=!![1,0,0,0;0,1,0,0;0,0,-1,0;0,0,0,-1]
def donorJMat:Mat:=!![0,1,0,0;-1,0,0,0;0,0,0,1;0,0,-1,0]

theorem donorGammaMat_action (i j:Fin 4) (v:Spin):
    (donorGammaMat i *ᵥ (fun l=>v l)) j=donorGamma i v j:=by
  fin_cases i <;> fin_cases j <;>
    simp [donorGammaMat,donorGamma,Matrix.mulVec, dotProduct,Fin.sum_univ_four]

theorem donorGradeMat_action (j:Fin 4) (v:Spin):
    (donorGradeMat *ᵥ (fun l=>v l)) j=donorGrading v j:=by
  fin_cases j <;> simp [donorGradeMat,donorGrading,Matrix.mulVec,dotProduct,Fin.sum_univ_four]

theorem donorJMat_action (j:Fin 4) (v:Spin):
    (donorJMat *ᵥ (fun l=>star (v l))) j=donorJ v j:=by
  fin_cases j <;> simp [donorJMat,donorJ,Matrix.mulVec,dotProduct,Fin.sum_univ_four]

end
end XuGap.NativeDonorSpinMatrix947
#print axioms XuGap.NativeDonorSpinMatrix947.donorGammaMat_action
#print axioms XuGap.NativeDonorSpinMatrix947.donorGradeMat_action
#print axioms XuGap.NativeDonorSpinMatrix947.donorJMat_action
