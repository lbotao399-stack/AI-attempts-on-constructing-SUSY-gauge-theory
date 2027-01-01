import Step05ActualRawTopCanonicalSquareTags432
import Step05ActualRawTopCurvaturePolyCut432

/-! Actual original axial loop polynomial from the generated
canonical positive square path tags, not a separately sampled
curvature bank. Keep the complete ordered list prior to collecting
polynomial exponents. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeCurvatureChord851
open scoped BigOperators

structure RawTopPathCurvatureArg432 where
  route:List Step
  i:Fin 4
  j:Fin 4
  ordered:i<j

def RawTopCanonicalSquareTag432.arg(f:RawTopCanonicalSquareTag432):RawTopPathCurvatureArg432:=
  ⟨f.route,f.i,f.j,f.ordered⟩

variable {n:ℕ}[NeZero n]

def rawTopPathCurvatureGroup432(U:Config n)(x:Site n)(p:RawTopPathCurvatureArg432):SU2:=
  let a:=signedTransport U x p.route
  a*rawTopPositiveSquareGroup432 U (endSigned x p.route) p.i p.j*a⁻¹

def rawTopPathCurvatureValues432(U:Config n)(x:Site n)(p:RawTopPathCurvatureArg432×Fin 3):ℝ:=
  curvature (rawTopPathCurvatureGroup432 U x p.1) p.2

/-- Same canonical physical curvature tag for both orientations.
Negative square sign changes the vector only. Degenerate square
is omitted as exact identity, not deleted nonzero coefficient. -/
def rawTopPathCurvatureFactorPoly432:
    Option RawTopCanonicalSquareTag432→RawTopQuat432
      (MvPolynomial (RawTopPathCurvatureArg432×Fin 3) ℝ)
  | none=>⟨1,fun _=>0⟩
  | some f=>rawTopCurvaturePoly432 f.arg f.positive

def rawTopPathTaggedSameLiftPoly432(p q:List Step)(h:SameLift p q):
    RawTopQuat432 (MvPolynomial (RawTopPathCurvatureArg432×Fin 3) ℝ):=
  rawTopQuatPolyCutProd432
    (((rawTopAxialChainFactors432 (rawTopSameLiftChain432 p q h)).map rawTopCanonicalSquareTag432).map
      rawTopPathCurvatureFactorPoly432)

def rawTopPathTaggedAxialLinkPoly432(p q:List Step)(j:Fin 4)
    (h:SameLift (p++[.inl j]) q):
    RawTopQuat432 (MvPolynomial (RawTopPathCurvatureArg432×Fin 3) ℝ):=
  rawTopPathTaggedSameLiftPoly432 _ _ h

/-- Exact actual holonomy represented by the SAME sequence of
generated tags. It is the literal axial group link when p is
the root path to the stored base and q to its endpoint. -/
theorem rawTopPathTaggedAxialLinkExact432(U:Config n)(x:Site n)
    (p q:List Step)(j:Fin 4)(h:SameLift (p++[.inl j]) q):
    (((rawTopAxialChainFactors432 (rawTopSameLiftChain432 (p++[.inl j]) q h)).map
      rawTopCanonicalSquareTag432).map (rawTopCanonicalSquareValue432 U x)).prod=
      signedTransport U x p*U (endSigned x p,j)*(signedTransport U x q)⁻¹:=by
  rw [rawTopSameLiftFactorProduct432,signedTransport_append]
  simp [signedTransport,stepUnit,mul_assoc]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopPathTaggedAxialLinkExact432
