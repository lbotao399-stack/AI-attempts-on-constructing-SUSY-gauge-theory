import Step05ActualFirstRawTopAxialLinkPolyRoster432
import ActualClassicalFullHPositiveFaceRecord432
import B7ActualOldTopShortC3C4NullConversion432

/-! Actual short source: combine original F polynomial with
the literal generated raw C records, exact repeated-position
polarization, whole color tensor, same-lift route correction.
No numerical mask callback is used to cancel distinct domains.
Source candidate pending original imported alias closure. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {M:ℕ+}

/-- Actual based C3 path variable on common physical origin.
The prefix reaches the genuine record root in the original lifted hull. -/
def actualRawTopC3Arg432 (pre:List Step)(r:ActualOrdinaryClassicalC3Record M)
    (j:Fin 3):RawTopPathCurvatureArg432:=
  ⟨pre++r.route j,(r.plane j).val.1,(r.plane j).val.2,(r.plane j).property⟩
def actualRawTopC4Arg432 (pre:List Step)(r:ActualOrdinaryClassicalC4Record M)
    (j:Fin 4):RawTopPathCurvatureArg432:=
  ⟨pre++r.route j,(r.plane j).val.1,(r.plane j).val.2,(r.plane j).property⟩

/-- Exact invariant whole scalar polynomial, including its
already signed and H-normalized coefficient. Minus sign belongs
to the true residual bank F−C3−C4, applied once by caller. -/
def actualRawTopC3Poly432 (pre:List Step)(r:ActualOrdinaryClassicalC3Record M):RawTopP432:=
  ∑c:Fin 3→Fin 3,MvPolynomial.C (r.coeff*r.tint c)*
    ∏j:Fin 3,MvPolynomial.X (actualRawTopC3Arg432 pre r j,c j)
def actualRawTopC4Poly432 (pre:List Step)(r:ActualOrdinaryClassicalC4Record M):RawTopP432:=
  ∑c:Fin 4→Fin 3,MvPolynomial.C (r.coeff*r.tint c)*
    ∏j:Fin 4,MvPolynomial.X (actualRawTopC4Arg432 pre r j,c j)

/-- Literal numbered multiplicity exponent (never a set of
atomic arguments). This is the exponent of the whole raw term. -/
def actualRawTopNumberedExponent432 {d:ℕ}(g:Fin d→RawTopPathCurvatureArg432)
    (c:Fin d→Fin 3):(RawTopPathCurvatureArg432×Fin 3)→₀ℕ:=
  ∑j:Fin d,Finsupp.single (g j,c j) 1

/-- Symmetric ordered coefficient: c_m * product_a m_a! / d!.
Summing over every numbered tuple therefore reproduces c_m
even with repeated geometric and color arguments. No later d! factor. -/
def actualRawTopNumberedTensor432 {d:ℕ}(P:RawTopP432)
    (g:Fin d→RawTopPathCurvatureArg432)(c:Fin d→Fin 3):ℝ:=
  let m:=actualRawTopNumberedExponent432 g c
  MvPolynomial.coeff m P*(∏a∈m.support,(Nat.factorial (m a):ℝ))/(Nat.factorial d:ℝ)

/-- Actual stored inverse step, not inverse of a periodic
endpoint. Reverse complete route retains every seam read. -/
def actualRawTopInverseStep432:Step→Step
  | .inl i=>.inr i
  | .inr i=>.inl i
def actualRawTopInvertRoute432(p:List Step):List Step:=
  p.reverse.map actualRawTopInverseStep432

def actualRawTopReRootRoute432 {k:ℕ}
    (g:Fin(k+1)→RawTopPathCurvatureArg432)(j:Fin(k+1)):List Step:=
  actualRawTopInvertRoute432 (g (Fin.last k)).route ++ (g j).route

/-- True canonical lower-face atom at the supplied same INTEGER
lift. This lift must equal the signed complete rerooted route,
not only its modular endpoint. -/
def actualRawTopCanonicalArg432 {k:ℕ}(g:Fin(k+1)→RawTopPathCurvatureArg432)
    (z:Fin(k+1)→LiftVector)(j:Fin(k+1)):RawTopPathCurvatureArg432:=
  ⟨canonicalRoute (z j),(g j).i,(g j).j,(g j).ordered⟩

/-- Exact finite list of generated path-word corrections through
degree four; uses original strict same-lift chain. The caller's
hLift is the true signedNet equality from the reordered input geometry. -/
def actualRawTopCanonicalizedSlot432 {k:ℕ}(g:Fin(k+1)→RawTopPathCurvatureArg432)
    (z:Fin(k+1)→LiftVector)(hLift:∀j,SameLift (actualRawTopReRootRoute432 g j)
      (canonicalRoute (z j)))(j:Fin(k+1)):RawTopQ432:=
  let Q:=rawTopPathTaggedSameLiftPoly432 (actualRawTopReRootRoute432 g j)
    (canonicalRoute (z j)) (hLift j)
  let K:=rawTopPlie432 (rawTopCurvaturePoly432 (actualRawTopCanonicalArg432 g z j) true)
  rawTopPad432 Q K

/-- Whole invariant color tensor at one ordered geometry. By
actual common-root covariance this polynomial keeps every path
correction through total degree four. Input degree3 emits its
actual degree4 pieces as well; input degree4 has no surviving
route correction beyond canonical leading product. -/
def actualRawTopCanonicalizedTensor432 {k:ℕ}(P:RawTopP432)
    (g:Fin(k+1)→RawTopPathCurvatureArg432)(z:Fin(k+1)→LiftVector)
    (hLift:∀j,SameLift (actualRawTopReRootRoute432 g j) (canonicalRoute (z j))):RawTopP432:=
  rawTopPolyCut432 (∑c:Fin(k+1)→Fin 3,
    MvPolynomial.C (actualRawTopNumberedTensor432 P g c)*
      ∏j:Fin(k+1),(actualRawTopCanonicalizedSlot432 g z hLift j).v (c j))

/-- Actual relative lift computed from the complete rerooted
path itself, not a shortest torus representative. -/
def actualRawTopReRootLift432 {k:ℕ}
    (g:Fin(k+1)→RawTopPathCurvatureArg432)(j:Fin(k+1)):LiftVector:=
  signedNet (actualRawTopReRootRoute432 g j)

theorem actualRawTopReRootSameLift432 {k:ℕ}
    (g:Fin(k+1)→RawTopPathCurvatureArg432)(j:Fin(k+1)):
    SameLift (actualRawTopReRootRoute432 g j)
      (canonicalRoute (actualRawTopReRootLift432 g j)):=by
  intro μ
  have h:=canonicalRoute_net (actualRawTopReRootLift432 g j) μ
  unfold actualRawTopReRootLift432 signedNet at h
  omega

def actualRawTopCanonicalizedCompleteTensor432 {k:ℕ}(P:RawTopP432)
    (g:Fin(k+1)→RawTopPathCurvatureArg432):RawTopP432:=
  actualRawTopCanonicalizedTensor432 P g (actualRawTopReRootLift432 g)
    (actualRawTopReRootSameLift432 g)

/-- Finite actual geometry roster of a literal polynomial,
before any numerical field evaluation. -/
def actualRawTopGeometrySet432(P:RawTopP432):Finset RawTopPathCurvatureArg432:=by
  classical exact P.vars.image Prod.fst

def actualRawTopNumberedGeometries432(d:ℕ)(P:RawTopP432):
    Finset (Fin d→RawTopPathCurvatureArg432):=by
  classical
  exact (Finset.univ : Finset (Fin d→{g // g∈actualRawTopGeometrySet432 P})).image
    (fun g j=>(g j).val)

/-- One true ordered source contribution to the canonical
rooted exterior degree-two numbered coefficient. Last slot
defines the reindexed translated origin; no volume factor. -/
def actualRawTopCanonicalCoefficient432 {k:ℕ}(P:RawTopP432)
    (g:Fin(k+1)→RawTopPathCurvatureArg432)
    (z:ActualStationaryLaurentExponent432 k)(S:Fin(k+1)→Finset(Fin 4))
    (c:Fin(k+1)→Fin 3):ℝ:=by
  classical
  exact if (∀i:Fin k,∀μ,actualRawTopReRootLift432 g (Fin.castSucc i) μ=z (i,μ)) ∧
      (∀j,S j={(g j).i,(g j).j}) then actualRawTopNumberedTensor432 P g c else 0

/-- Complete finite collection after true physical root move.
For translation-invariant labelled templates, each one has
one anchored occurrence after shifting the last physical slot.
The original mask/read registration is separate and must
retain the whole translated source footprint. -/
def actualRawTopCollectedCanonical432 {k:ℕ}(P:RawTopP432)
    (c:Fin(k+1)→Fin 3):ActualStationaryTensorExterior432 k:=
  fun z S=>∑g∈actualRawTopNumberedGeometries432 (k+1) P,
    actualRawTopCanonicalCoefficient432 P g z S c

/-- Cubic geometry item produces a concrete degree4 polynomial
at its re-rooted last face. It must subsequently be polarized
and re-rooted again as degree4, retaining the old source and
this actual origin. -/
def actualRawTopCubicRouteRaisedPoly432(P:RawTopP432)
    (g:Fin 3→RawTopPathCurvatureArg432):RawTopP432:=
  MvPolynomial.homogeneousComponent 4
    (actualRawTopCanonicalizedCompleteTensor432 (k:=2) P g)

end Step17Source.Occupied.Marked
