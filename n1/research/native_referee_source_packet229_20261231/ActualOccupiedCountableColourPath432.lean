import ActualOccupiedPhysicalChartCompression432
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Actual countable occupied physical path polynomial. Keep the
COMPLETE adjoint colour block before subtracting flat covariance
products; individual intermediate colour entries need not be
small even on a flat pure-gauge configuration. The primitive
endpoints below exclude color; it is expanded only at the final
ordered W. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open Matrix
open scoped BigOperators Matrix

abbrev ActualColorBlock:=Matrix (Fin 3) (Fin 3) ℂ

structure ActualCountableColorPath (I J Read:Type) where
  Path:I→J→Type
  coeff:∀i j,Path i j→ActualColorBlock
  lift:∀i j,Path i j→LiftVector
  reads:∀i j,Path i j→List Read
  weight:∀i j,Path i j→ℝ
  weight_nonneg:∀i j p,0≤weight i j p

namespace ActualCountableColorPath
variable {I J K Read:Type}

def signed (A:ActualCountableColorPath I J Read):
    Matrix (I×Fin 3) (J×Fin 3) ℂ:=
  fun i j=>∑'p:A.Path i.1 j.1,A.coeff i.1 j.1 p i.2 j.2

def zero:ActualCountableColorPath I J Read where
  Path _ _:=Empty
  coeff _ _ p:=Empty.elim p
  lift _ _ p:=Empty.elim p
  reads _ _ p:=Empty.elim p
  weight _ _ p:=Empty.elim p
  weight_nonneg _ _ p:=Empty.elim p

def one [DecidableEq I]:ActualCountableColorPath I I Read where
  Path _ _:=Unit
  coeff i j _:=if i=j then 1 else 0
  lift _ _ _:=0
  reads _ _ _:=[]
  weight _ _ _:=1
  weight_nonneg _ _ _:=by norm_num

def add (A B:ActualCountableColorPath I J Read):ActualCountableColorPath I J Read where
  Path i j:=A.Path i j⊕B.Path i j
  coeff i j p:=Sum.elim (A.coeff i j) (B.coeff i j) p
  lift i j p:=Sum.elim (A.lift i j) (B.lift i j) p
  reads i j p:=Sum.elim (A.reads i j) (B.reads i j) p
  weight i j p:=Sum.elim (A.weight i j) (B.weight i j) p
  weight_nonneg i j p:=by cases p with
    | inl a=>exact A.weight_nonneg i j a
    | inr b=>exact B.weight_nonneg i j b

def scale (c:ℂ)(A:ActualCountableColorPath I J Read):ActualCountableColorPath I J Read where
  Path:=A.Path
  coeff i j p:=c • A.coeff i j p
  lift:=A.lift
  reads:=A.reads
  weight:=A.weight
  weight_nonneg:=A.weight_nonneg

def adj (A:ActualCountableColorPath I J Read):ActualCountableColorPath J I Read where
  Path i j:=A.Path j i
  coeff i j p:=(A.coeff j i p)ᴴ
  lift i j p:=-(A.lift j i p)
  reads i j p:=(A.reads j i p).reverse
  weight i j p:=A.weight j i p
  weight_nonneg i j p:=A.weight_nonneg j i p

/-- Product with actual intermediate spin/site and the full color
matrix product. Selected path occurrences and true support are
not collapsed on equal physical endpoints. -/
def mul (A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read):
    ActualCountableColorPath I K Read where
  Path i k:=Σ j:J,A.Path i j×B.Path j k
  coeff i k p:=A.coeff i p.1 p.2.1*B.coeff p.1 k p.2.2
  lift i k p:=A.lift i p.1 p.2.1+B.lift p.1 k p.2.2
  reads i k p:=A.reads i p.1 p.2.1++B.reads p.1 k p.2.2
  weight i k p:=A.weight i p.1 p.2.1*B.weight p.1 k p.2.2
  weight_nonneg i k p:=mul_nonneg (A.weight_nonneg i p.1 p.2.1) (B.weight_nonneg p.1 k p.2.2)

def pow [DecidableEq I](A:ActualCountableColorPath I I Read):ℕ→ActualCountableColorPath I I Read
  | 0=>one
  | n+1=>mul A (pow A n)

def series (c:ℕ→ℂ)(A:ℕ→ActualCountableColorPath I J Read):ActualCountableColorPath I J Read where
  Path i j:=Σ n:ℕ,(A n).Path i j
  coeff i j p:=c p.1 • (A p.1).coeff i j p.2
  lift i j p:=(A p.1).lift i j p.2
  reads i j p:=(A p.1).reads i j p.2
  weight i j p:=(A p.1).weight i j p.2
  weight_nonneg i j p:=(A p.1).weight_nonneg i j p.2

/-- Actual signed regrouping of the complete series; this is a
genuine theorem using summability, not a finite inverse equality. -/
theorem series_signed (c:ℕ→ℂ)(A:ℕ→ActualCountableColorPath I J Read)
    (i:I×Fin 3)(j:J×Fin 3)
    (hs:Summable (fun p:(series c A).Path i.1 j.1=>
      (series c A).coeff i.1 j.1 p i.2 j.2)):
    signed (series c A) i j=∑'n,c n*signed (A n) i j:=by
  unfold signed
  rw [hs.tsum_sigma]
  apply tsum_congr
  intro n
  simp only [series,Matrix.smul_apply,smul_eq_mul,tsum_mul_left]

/-- Exact signed color product after absolute summability. The
assumptions are on true constituent path terms, not norms of
cancelled signed matrices. -/
theorem mul_signed [Fintype J]
    (A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (i:I×Fin 3)(k:K×Fin 3)
    (hA:∀j:J,∀c:Fin 3,Summable (fun p:A.Path i.1 j=>‖A.coeff i.1 j p i.2 c‖))
    (hB:∀j:J,∀c:Fin 3,Summable (fun p:B.Path j k.1=>‖B.coeff j k.1 p c k.2‖))
    (hprod:Summable (fun p:(mul A B).Path i.1 k.1=>
      (mul A B).coeff i.1 k.1 p i.2 k.2)):
    signed (mul A B) i k=(signed A*signed B) i k:=by
  unfold signed
  rw [hprod.tsum_sigma,tsum_fintype,Matrix.mul_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul,Matrix.mul_apply]
  rw [tsum_sum]
  · apply Finset.sum_congr rfl
    intro c _
    exact (tsum_mul_tsum_of_summable_norm (hA j c) (hB j c)).symm
  · intro c _
    exact (summable_mul_of_summable_norm (hA j c) (hB j c))

end ActualCountableColorPath
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.mul_signed
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.series_signed
