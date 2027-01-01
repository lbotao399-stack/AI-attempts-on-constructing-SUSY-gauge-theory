import Step05ActualRawTopCurvatureInverse432
import OriginalActualNativePathEdit948

/-! NEW direct physical raw top Taylor coefficient source from
the literal actual native signed stored routes. This is not a
reconstruction of missing old actualOrdinaryStationaryF1/F2/F3
definitions. It may replace that missing initializer input only
by proving the true physical source matching. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativePathEdit948
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]
abbrev RawTopPhysicalPotential432(n:ℕ):Type:=Link n→Fin 3→ℝ

def rawTopPhysicalStoredMatrix432(A:RawTopPhysicalPotential432 n)(e:Link n):Mat2:=
  ∑ a:Fin 3,(A e a:ℂ) • colorBasis a

def rawTopPhysicalSignedMatrix432(A:RawTopPhysicalPotential432 n)(x:Site n):Step→Mat2
  | .inl i=>rawTopPhysicalStoredMatrix432 A (x,i)
  | .inr i=>-rawTopPhysicalStoredMatrix432 A (retreat x i,i)

/-- Exact one signed exp coefficient in ordinary λ power,
NOT its kth derivative. Each physical occurrence appears
in its original path order. -/
def rawTopPhysicalExpCoeff432(B:Mat2)(k:ℕ):Mat2:=
  ((Nat.factorial k:ℂ)⁻¹) • B^k

def rawTopPhysicalPathCoeff432(A:RawTopPhysicalPotential432 n):
    Site n→List Step→ℕ→Mat2
  | _,[],k=>if k=0 then 1 else 0
  | x,s::p,k=>∑ a∈Finset.range (k+1),
      rawTopPhysicalExpCoeff432 (rawTopPhysicalSignedMatrix432 A x s) a*
        rawTopPhysicalPathCoeff432 A (stepEnd x s) p (k-a)

def rawTopPhysicalFaceRoute432(i j:Fin 4):List Step:=
  [.inl i,.inl j,.inr i,.inr j]

def rawTopPhysicalFaceCoeff432(A:RawTopPhysicalPotential432 n)
    (x:Site n)(i j:Fin 4)(k:ℕ)(a:Fin 3):ℝ:=
  colorCoeff (rawTopPhysicalPathCoeff432 A x (rawTopPhysicalFaceRoute432 i j) k) a

def rawTopPhysicalFaceLieCoeff432(A:RawTopPhysicalPotential432 n)
    (x:Site n)(i j:Fin 4)(k:ℕ):Mat2:=
  ∑ a:Fin 3,(rawTopPhysicalFaceCoeff432 A x i j k a:ℂ) • colorBasis a

/-- Literal W(λ) k(U_face(λ)) W(λ)^* coefficient
with SAME true leaf endpoint, each ordered triple a+b+c=k.
No inferred centered history or approximate path equality. -/
def rawTopPhysicalCovFaceCoeff432(A:RawTopPhysicalPotential432 n)(x:Site n)
    (p:List Step)(i j:Fin 4)(k:ℕ)(color:Fin 3):ℝ:=
  colorCoeff (∑ a∈Finset.range (k+1),∑ b∈Finset.range (k-a+1),
    rawTopPhysicalPathCoeff432 A x p a*
      rawTopPhysicalFaceLieCoeff432 A (endSigned x p) i j b*
      star (rawTopPhysicalPathCoeff432 A x p (k-a-b))) color

theorem rawTopPhysicalPathCoeffZero432(A:RawTopPhysicalPotential432 n)
    (x:Site n)(p:List Step):rawTopPhysicalPathCoeff432 A x p 0=1:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp [rawTopPhysicalPathCoeff432,rawTopPhysicalExpCoeff432,ih]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalPathCoeffZero432
