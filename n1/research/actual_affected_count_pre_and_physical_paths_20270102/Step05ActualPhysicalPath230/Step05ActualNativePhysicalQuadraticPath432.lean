import Step05ActualNativeRawPhysicalCoefficientsHomogeneous432
import Step05ActualRawTopPhysicalCurvatureFirstBianchi432
import Step05ActualRawTopPhysicalCurvatureZero432

/-! Actual physical ordered degree-two coefficient is the diagonal
of a real bilinear read on the SAME numbered native signed path.
The quadratic transported face uses its own third actual factors;
no Abelian or commuting-path approximation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]
local notation "V" => RawTopPhysicalPotential432 n

theorem rawTopNativePhysicalStoredAdd432(A B:V)(e:Link n):
    rawTopPhysicalStoredMatrix432 (A+B) e=
      rawTopPhysicalStoredMatrix432 A e+rawTopPhysicalStoredMatrix432 B e:=by
  unfold rawTopPhysicalStoredMatrix432
  simp [Pi.add_apply,Complex.ofReal_add,add_smul,Finset.sum_add_distrib]

theorem rawTopNativePhysicalSignedAdd432(A B:V)(x:Site n)(t:Step):
    rawTopPhysicalSignedMatrix432 (A+B) x t=
      rawTopPhysicalSignedMatrix432 A x t+rawTopPhysicalSignedMatrix432 B x t:=by
  cases t <;> simp [rawTopPhysicalSignedMatrix432,rawTopNativePhysicalStoredAdd432,neg_add,add_comm]

theorem rawTopNativePhysicalPathOneAdd432(A B:V)(x:Site n)(p:List Step):
    rawTopPhysicalPathCoeff432 (A+B) x p 1=
      rawTopPhysicalPathCoeff432 A x p 1+rawTopPhysicalPathCoeff432 B x p 1:=by
  induction p generalizing x with
  | nil=>simp [rawTopPhysicalPathCoeff432]
  | cons t p ih=>
    simp only [rawTopPhysicalPathCoeffOneCons432,rawTopNativePhysicalSignedAdd432,ih]
    abel

def rawTopNativePhysicalPathTwoCross432(A B:V):Site n→List Step→Mat2
  | _,[]=>0
  | x,t::p=>
    (1/2:ℂ) • (rawTopPhysicalSignedMatrix432 A x t*rawTopPhysicalSignedMatrix432 B x t)+
      rawTopPhysicalSignedMatrix432 A x t*rawTopPhysicalPathCoeff432 B (stepEnd x t) p 1+
      rawTopNativePhysicalPathTwoCross432 A B (stepEnd x t) p

theorem rawTopNativePhysicalPathTwoDiagonal432(A:V)(x:Site n)(p:List Step):
    rawTopNativePhysicalPathTwoCross432 A A x p=rawTopPhysicalPathCoeff432 A x p 2:=by
  induction p generalizing x with
  | nil=>simp [rawTopNativePhysicalPathTwoCross432,rawTopPhysicalPathCoeff432]
  | cons t p ih=>
    rw [rawTopNativePhysicalPathTwoCross432,rawTopPhysicalPathCoeff432]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub,zero_add,rawTopPhysicalExpCoeff432,rawTopPhysicalPathCoeffZero432,pow_zero,pow_one,pow_two,Nat.factorial, Nat.cast_one,Nat.cast_ofNat,one_div,inv_one,one_smul,Matrix.one_mul,Matrix.mul_one,ih]
    norm_num [Nat.cast_ofNat]
    abel

theorem rawTopNativePhysicalPathTwoCrossAddL432(A B C:V)(x:Site n)(p:List Step):
    rawTopNativePhysicalPathTwoCross432 (A+B) C x p=
      rawTopNativePhysicalPathTwoCross432 A C x p+rawTopNativePhysicalPathTwoCross432 B C x p:=by
  induction p generalizing x with
  | nil=>simp [rawTopNativePhysicalPathTwoCross432]
  | cons t p ih=>
    simp only [rawTopNativePhysicalPathTwoCross432,rawTopNativePhysicalSignedAdd432,Matrix.add_mul,smul_add,ih]
    abel

theorem rawTopNativePhysicalPathTwoCrossAddR432(A B C:V)(x:Site n)(p:List Step):
    rawTopNativePhysicalPathTwoCross432 A (B+C) x p=
      rawTopNativePhysicalPathTwoCross432 A B x p+rawTopNativePhysicalPathTwoCross432 A C x p:=by
  induction p generalizing x with
  | nil=>simp [rawTopNativePhysicalPathTwoCross432]
  | cons t p ih=>
    simp only [rawTopNativePhysicalPathTwoCross432,rawTopNativePhysicalSignedAdd432,
      rawTopNativePhysicalPathOneAdd432,Matrix.mul_add,smul_add,ih]
    abel

theorem rawTopNativePhysicalPathTwoCrossScaleL432(s:ℝ)(A B:V)(x:Site n)(p:List Step):
    rawTopNativePhysicalPathTwoCross432 (s•A) B x p=(s:ℂ)•rawTopNativePhysicalPathTwoCross432 A B x p:=by
  induction p generalizing x with
  | nil=>simp [rawTopNativePhysicalPathTwoCross432]
  | cons t p ih=>
    simp only [rawTopNativePhysicalPathTwoCross432,rawTopNativePhysicalSignedScale432,smul_mul_assoc,ih,smul_add]
    rw [smul_comm (1/2:ℂ) (s:ℂ)]

theorem rawTopNativePhysicalPathTwoCrossScaleR432(s:ℝ)(A B:V)(x:Site n)(p:List Step):
    rawTopNativePhysicalPathTwoCross432 A (s•B) x p=(s:ℂ)•rawTopNativePhysicalPathTwoCross432 A B x p:=by
  induction p generalizing x with
  | nil=>simp [rawTopNativePhysicalPathTwoCross432]
  | cons t p ih=>
    simp only [rawTopNativePhysicalPathTwoCross432,rawTopNativePhysicalSignedScale432,
      rawTopNativePhysicalPathScale432,pow_one,mul_smul_comm,ih,smul_add]
    rw [smul_comm (1/2:ℂ) (s:ℂ)]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalPathTwoDiagonal432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalPathTwoCrossAddL432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalPathTwoCrossAddR432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalPathTwoCrossScaleL432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalPathTwoCrossScaleR432
