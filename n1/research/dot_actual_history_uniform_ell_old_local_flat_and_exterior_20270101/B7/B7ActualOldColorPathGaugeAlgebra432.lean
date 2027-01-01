import ActualOccupiedCountableColourPath432
import ActualNonlinearSameRootTreeGauge432

/-! Actual full color path gauge action. On literal geometric
path labels local endpoints transform by real orthogonal
adjoint matrices. Products retain true intermediate spin/site,
not an individual intermediate color. This closes the algebra
of the actual compression/KT/graph source conditional primitive
label covariance. Source-only. -/
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix
noncomputable section
variable {I J K Read:Type}

def actualOldColorPathGauge432 (R:I→ActualColorBlock)(S:J→ActualColorBlock)
    (A:ActualCountableColorPath I J Read):ActualCountableColorPath I J Read where
  Path:=A.Path
  coeff i j p:=R i*A.coeff i j p*(S j)ᴴ
  lift:=A.lift
  reads:=A.reads
  weight:=A.weight
  weight_nonneg:=A.weight_nonneg

theorem actualOldColorPathGaugeMul432
    (R:I→ActualColorBlock)(S:J→ActualColorBlock)(T:K→ActualColorBlock)
    (hS:∀j,(S j)ᴴ*S j=1)
    (A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (i:I)(k:K)(p:(A.mul B).Path i k):
    ((actualOldColorPathGauge432 R S A).mul
      (actualOldColorPathGauge432 S T B)).coeff i k p=
    (actualOldColorPathGauge432 R T (A.mul B)).coeff i k p:=by
  change (R i*A.coeff i p.1 p.2.1*(S p.1)ᴴ)*
    (S p.1*B.coeff p.1 k p.2.2*(T k)ᴴ)=_
  simp only [actualOldColorPathGauge432,ActualCountableColorPath.mul]
  rw [Matrix.mul_assoc,←Matrix.mul_assoc ((S p.1)ᴴ),hS,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem actualOldColorPathGaugeAdj432
    (R:I→ActualColorBlock)(S:J→ActualColorBlock)
    (A:ActualCountableColorPath I J Read)(j:J)(i:I)(p:A.Path i j):
    (actualOldColorPathGauge432 R S A).adj.coeff j i p=
      (actualOldColorPathGauge432 S R A.adj).coeff j i p:=by
  simp [actualOldColorPathGauge432,ActualCountableColorPath.adj,
    Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem actualOldColorPathGaugeAdd432
    (R:I→ActualColorBlock)(S:J→ActualColorBlock)
    (A B:ActualCountableColorPath I J Read)(i:I)(j:J)(p:(A.add B).Path i j):
    ((actualOldColorPathGauge432 R S A).add
      (actualOldColorPathGauge432 R S B)).coeff i j p=
      (actualOldColorPathGauge432 R S (A.add B)).coeff i j p:=by
  cases p <;> rfl

theorem actualOldColorPathGaugeScale432
    (R:I→ActualColorBlock)(S:J→ActualColorBlock)
    (A:ActualCountableColorPath I J Read)(c:ℂ)(i:I)(j:J)(p:A.Path i j):
    ((actualOldColorPathGauge432 R S A).scale c).coeff i j p=
      (actualOldColorPathGauge432 R S (A.scale c)).coeff i j p:=by
  simp [actualOldColorPathGauge432,ActualCountableColorPath.scale,
    Matrix.smul_mul,Matrix.mul_smul]

theorem actualOldColorPathGaugeTrace432
    (R:I→ActualColorBlock)(hR:∀i,(R i)ᴴ*R i=1)
    (A:ActualCountableColorPath I I Read)(i:I)(p:A.Path i i):
    Matrix.trace ((actualOldColorPathGauge432 R R A).coeff i i p)=
      Matrix.trace (A.coeff i i p):=by
  change Matrix.trace (R i*A.coeff i i p*(R i)ᴴ)=_
  rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,hR,Matrix.one_mul]

end
end Step17Source.Occupied.Marked
