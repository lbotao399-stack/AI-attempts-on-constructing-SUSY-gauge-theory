import Step05ActualNativePhysicalQuadraticPath432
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

def rawTopNativePhysicalFaceLieTwoCross432(A B:V)(x:Site n)(i j:Fin 4):Mat2:=
  ∑c:Fin 3,(colorCoeff (rawTopNativePhysicalPathTwoCross432 A B x
    (rawTopPhysicalFaceRoute432 i j)) c:ℂ)•colorBasis c

theorem rawTopNativePhysicalFaceLieTwoDiagonal432(A:V)(x:Site n)(i j:Fin 4):
    rawTopNativePhysicalFaceLieTwoCross432 A A x i j=rawTopPhysicalFaceLieCoeff432 A x i j 2:=by
  unfold rawTopNativePhysicalFaceLieTwoCross432 rawTopPhysicalFaceLieCoeff432 rawTopPhysicalFaceCoeff432
  simp_rw [rawTopNativePhysicalPathTwoDiagonal432]

def rawTopNativePhysicalCovFaceTwoCross432(A B:V)(x:Site n)(p:List Step)(i j:Fin 4)(c:Fin 3):ℝ:=
  colorCoeff (rawTopNativePhysicalFaceLieTwoCross432 A B (endSigned x p) i j+
    rawTopPhysicalPathCoeff432 A x p 1*rawTopPhysicalFaceLieCoeff432 B (endSigned x p) i j 1+
    rawTopPhysicalFaceLieCoeff432 A (endSigned x p) i j 1*star (rawTopPhysicalPathCoeff432 B x p 1)) c

theorem rawTopNativePhysicalCovFaceTwoDiagonal432(A:V)(x:Site n)(p:List Step)(i j:Fin 4)(c:Fin 3):
    rawTopNativePhysicalCovFaceTwoCross432 A A x p i j c=rawTopPhysicalCovFaceCoeff432 A x p i j 2 c:=by
  unfold rawTopNativePhysicalCovFaceTwoCross432 rawTopPhysicalCovFaceCoeff432
  rw [rawTopNativePhysicalFaceLieTwoDiagonal432]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub,zero_add,add_zero,rawTopPhysicalPathCoeffZero432,rawTopPhysicalFaceLieCoeffZero432,Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul,star_one]
  congr 1
  abel

theorem rawTopNativePhysicalFaceLieOneAdd432(A B:V)(x:Site n)(i j:Fin 4):
    rawTopPhysicalFaceLieCoeff432 (A+B) x i j 1=
      rawTopPhysicalFaceLieCoeff432 A x i j 1+rawTopPhysicalFaceLieCoeff432 B x i j 1:=by
  unfold rawTopPhysicalFaceLieCoeff432 rawTopPhysicalFaceCoeff432
  simp only [rawTopNativePhysicalPathOneAdd432,colorCoeff_add,Complex.ofReal_add,add_smul,Finset.sum_add_distrib]

theorem rawTopNativePhysicalFaceLieTwoCrossAddL432(A B C:V)(x:Site n)(i j:Fin 4):
    rawTopNativePhysicalFaceLieTwoCross432 (A+B) C x i j=
      rawTopNativePhysicalFaceLieTwoCross432 A C x i j+rawTopNativePhysicalFaceLieTwoCross432 B C x i j:=by
  unfold rawTopNativePhysicalFaceLieTwoCross432
  simp only [rawTopNativePhysicalPathTwoCrossAddL432,colorCoeff_add,Complex.ofReal_add,add_smul,Finset.sum_add_distrib]

theorem rawTopNativePhysicalFaceLieTwoCrossAddR432(A B C:V)(x:Site n)(i j:Fin 4):
    rawTopNativePhysicalFaceLieTwoCross432 A (B+C) x i j=
      rawTopNativePhysicalFaceLieTwoCross432 A B x i j+rawTopNativePhysicalFaceLieTwoCross432 A C x i j:=by
  unfold rawTopNativePhysicalFaceLieTwoCross432
  simp only [rawTopNativePhysicalPathTwoCrossAddR432,colorCoeff_add,Complex.ofReal_add,add_smul,Finset.sum_add_distrib]

theorem rawTopNativePhysicalFaceLieTwoCrossScaleL432(s:ℝ)(A B:V)(x:Site n)(i j:Fin 4):
    rawTopNativePhysicalFaceLieTwoCross432 (s•A) B x i j=
      (s:ℂ)•rawTopNativePhysicalFaceLieTwoCross432 A B x i j:=by
  unfold rawTopNativePhysicalFaceLieTwoCross432
  simp only [rawTopNativePhysicalPathTwoCrossScaleL432,colorCoeff_smul,Complex.ofReal_mul,Finset.smul_sum,mul_smul]

theorem rawTopNativePhysicalFaceLieTwoCrossScaleR432(s:ℝ)(A B:V)(x:Site n)(i j:Fin 4):
    rawTopNativePhysicalFaceLieTwoCross432 A (s•B) x i j=
      (s:ℂ)•rawTopNativePhysicalFaceLieTwoCross432 A B x i j:=by
  unfold rawTopNativePhysicalFaceLieTwoCross432
  simp only [rawTopNativePhysicalPathTwoCrossScaleR432,colorCoeff_smul,Complex.ofReal_mul,Finset.smul_sum,mul_smul]

theorem rawTopNativePhysicalCovFaceTwoCrossAddL432(A B C:V)(x:Site n)(p:List Step)(i j:Fin 4)(c:Fin 3):
    rawTopNativePhysicalCovFaceTwoCross432 (A+B) C x p i j c=
      rawTopNativePhysicalCovFaceTwoCross432 A C x p i j c+
        rawTopNativePhysicalCovFaceTwoCross432 B C x p i j c:=by
  unfold rawTopNativePhysicalCovFaceTwoCross432
  simp only [rawTopNativePhysicalFaceLieTwoCrossAddL432,rawTopNativePhysicalPathOneAdd432,
    rawTopNativePhysicalFaceLieOneAdd432,Matrix.add_mul,colorCoeff_add]
  ring

theorem rawTopNativePhysicalCovFaceTwoCrossAddR432(A B C:V)(x:Site n)(p:List Step)(i j:Fin 4)(c:Fin 3):
    rawTopNativePhysicalCovFaceTwoCross432 A (B+C) x p i j c=
      rawTopNativePhysicalCovFaceTwoCross432 A B x p i j c+
        rawTopNativePhysicalCovFaceTwoCross432 A C x p i j c:=by
  unfold rawTopNativePhysicalCovFaceTwoCross432
  simp only [rawTopNativePhysicalFaceLieTwoCrossAddR432,rawTopNativePhysicalPathOneAdd432,
    rawTopNativePhysicalFaceLieOneAdd432,star_add,Matrix.mul_add,colorCoeff_add]
  ring

theorem rawTopNativePhysicalCovFaceTwoCrossScaleL432(s:ℝ)(A B:V)(x:Site n)(p:List Step)(i j:Fin 4)(c:Fin 3):
    rawTopNativePhysicalCovFaceTwoCross432 (s•A) B x p i j c=
      s*rawTopNativePhysicalCovFaceTwoCross432 A B x p i j c:=by
  unfold rawTopNativePhysicalCovFaceTwoCross432
  simp only [rawTopNativePhysicalFaceLieTwoCrossScaleL432,rawTopNativePhysicalPathScale432,
    rawTopNativePhysicalFaceLieScale432,pow_one,smul_mul_assoc,←smul_add,colorCoeff_smul]

theorem rawTopNativePhysicalCovFaceTwoCrossScaleR432(s:ℝ)(A B:V)(x:Site n)(p:List Step)(i j:Fin 4)(c:Fin 3):
    rawTopNativePhysicalCovFaceTwoCross432 A (s•B) x p i j c=
      s*rawTopNativePhysicalCovFaceTwoCross432 A B x p i j c:=by
  unfold rawTopNativePhysicalCovFaceTwoCross432
  simp only [rawTopNativePhysicalFaceLieTwoCrossScaleR432,rawTopNativePhysicalPathScale432,
    rawTopNativePhysicalFaceLieScale432,pow_one,star_smul,Complex.star_def,Complex.conj_ofReal,
    mul_smul_comm,←smul_add,colorCoeff_smul]

theorem rawTopNativePhysicalCovFaceTwoPolar432(A B:V)(x:Site n)(p:List Step)(i j:Fin 4)(c:Fin 3):
    rawTopPhysicalCovFaceCoeff432 (A+B) x p i j 2 c-
      rawTopPhysicalCovFaceCoeff432 A x p i j 2 c-
      rawTopPhysicalCovFaceCoeff432 B x p i j 2 c=
      rawTopNativePhysicalCovFaceTwoCross432 A B x p i j c+
        rawTopNativePhysicalCovFaceTwoCross432 B A x p i j c:=by
  rw [←rawTopNativePhysicalCovFaceTwoDiagonal432,←rawTopNativePhysicalCovFaceTwoDiagonal432,
    ←rawTopNativePhysicalCovFaceTwoDiagonal432]
  simp only [rawTopNativePhysicalCovFaceTwoCrossAddL432,rawTopNativePhysicalCovFaceTwoCrossAddR432]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalPathTwoDiagonal432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalPathTwoCrossAddL432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalPathTwoCrossAddR432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalCovFaceTwoDiagonal432

#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalCovFaceTwoPolar432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalCovFaceTwoCrossScaleL432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalCovFaceTwoCrossScaleR432
