import Step05ActualRawTopCurvatureInverse432
import Mathlib.Algebra.MvPolynomial.Basic

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCurvatureChord851
open scoped Matrix BigOperators

/-- Polynomial operations use the actual native color order
iσ1,iσ2,iσ3. Their cross term is MINUS the ordinary oriented
cross product. This is not an abstract unrelated matrix bank. -/
structure RawTopQuat432 (A:Type*) where
  scalar:A
  v:Fin 3→A

def rawTopQuatMul432 {A:Type*}[CommRing A](a b:RawTopQuat432 A):RawTopQuat432 A:=
  ⟨a.scalar*b.scalar-(a.v 0*b.v 0+a.v 1*b.v 1+a.v 2*b.v 2),
    ![a.scalar*b.v 0+b.scalar*a.v 0-(a.v 1*b.v 2-a.v 2*b.v 1),
      a.scalar*b.v 1+b.scalar*a.v 1-(a.v 2*b.v 0-a.v 0*b.v 2),
      a.scalar*b.v 2+b.scalar*a.v 2-(a.v 0*b.v 1-a.v 1*b.v 0)]⟩

def rawTopQuatConj432 {A:Type*}[Neg A](a:RawTopQuat432 A):RawTopQuat432 A:=
  ⟨a.scalar,fun i=>-a.v i⟩

def rawTopQuatMatrix432 (a:RawTopQuat432 ℝ):Mat2:=
  a.scalar • (1:Mat2)+∑ j:Fin 3,(a.v j:ℂ) • colorBasis j

theorem rawTopQuatMatrixMul432(a b:RawTopQuat432 ℝ):
    rawTopQuatMatrix432 (rawTopQuatMul432 a b)=rawTopQuatMatrix432 a*rawTopQuatMatrix432 b:=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rawTopQuatMatrix432,rawTopQuatMul432,colorBasis,Fin.sum_univ_three,
      Fin.sum_univ_two,Matrix.mul_apply,Complex.ext_iff] <;> ring_nf <;> trivial

theorem rawTopQuatMatrixConj432(a:RawTopQuat432 ℝ):
    rawTopQuatMatrix432 (rawTopQuatConj432 a)=star (rawTopQuatMatrix432 a):=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rawTopQuatMatrix432,rawTopQuatConj432,colorBasis,Fin.sum_univ_three,
      Complex.ext_iff] <;> ring

def rawTopQuatOfCurvature432(U:SU2):RawTopQuat432 ℝ:=
  ⟨Real.sqrt (1-∑ a:Fin 3,(curvature U a)^2),curvature U⟩

theorem rawTopQuatOfCurvatureMatrix432(U:SU2)(hw:chord U^2<2):
    rawTopQuatMatrix432 (rawTopQuatOfCurvature432 U)=fundamental U:=
  (actualRawTopCurvaturePositiveInverse432 U hw).symm

/-- One genuine path-tagged plaquette is represented by its
three real native curvature coordinates in the polynomial
generator. Only those tags arising from the actual axial
swap factorization are used by the later emitted product. -/
def rawTopCurvaturePoly432 {P:Type*}(p:P) (positive:Bool):
    RawTopQuat432 (MvPolynomial (P×Fin 3) ℝ):=
  let v:Fin 3→MvPolynomial (P×Fin 3) ℝ:=fun i=>MvPolynomial.X (p,i)
  let r2:=v 0^2+v 1^2+v 2^2
  ⟨1-MvPolynomial.C (1/2:ℝ)*r2-MvPolynomial.C (1/8:ℝ)*r2^2,
    fun i=>if positive then v i else -v i⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopQuatMatrixMul432
#print axioms Step17Source.Occupied.Marked.rawTopQuatMatrixConj432
#print axioms Step17Source.Occupied.Marked.rawTopQuatOfCurvatureMatrix432
