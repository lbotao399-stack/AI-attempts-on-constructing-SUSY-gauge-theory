import B7ActualOldPhysicalColorGaugeDet432

/-! Exact finite block-matrix transport: external physical endpoint
determines the entire intermediate site/spin, while all three colors sum.
No pointwise resolved color coefficient covariance. -/
noncomputable section
namespace B7ActualOldPhysicalColorGauge
open scoped Matrix BigOperators
variable {J:Type*}[Fintype J][DecidableEq J]

def blockTransport (p:J→J)(F:J→Matrix (Fin 3) (Fin 3) ℂ):
    Matrix (Fin 3×J) (Fin 3×J) ℂ:=
  fun i j=>if j.2=p i.2 then F i.2 i.1 j.1 else 0

theorem blockDiagonal_mul_transport (p:J→J)(G F:J→Matrix (Fin 3) (Fin 3) ℂ):
    Matrix.blockDiagonal G*blockTransport p F=
      blockTransport p (fun x=>G x*F x):=by
  classical
  ext i j
  simp only [Matrix.mul_apply,Matrix.blockDiagonal_apply,blockTransport,Fintype.sum_prod_type,ite_mul,zero_mul]
  by_cases h:j.2=p i.2
  · simp [h]
  · simp [h]

theorem transport_mul_blockDiagonal (p:J→J)(G F:J→Matrix (Fin 3) (Fin 3) ℂ):
    blockTransport p F*Matrix.blockDiagonal G=
      blockTransport p (fun x=>F x*G (p x)):=by
  classical
  ext i j
  simp only [Matrix.mul_apply,Matrix.blockDiagonal_apply,blockTransport,Fintype.sum_prod_type,ite_mul,zero_mul]
  by_cases h:j.2=p i.2
  · simp [h]
  · simp [h,Ne.symm h]

theorem block_transport_congr (p:J→J)(G F H:J→Matrix (Fin 3) (Fin 3) ℂ):
    Matrix.blockDiagonal G*blockTransport p F*Matrix.blockDiagonal H=
      blockTransport p (fun x=>G x*F x*H (p x)):=by
  rw [blockDiagonal_mul_transport,transport_mul_blockDiagonal]

end B7ActualOldPhysicalColorGauge
#print axioms B7ActualOldPhysicalColorGauge.block_transport_congr
