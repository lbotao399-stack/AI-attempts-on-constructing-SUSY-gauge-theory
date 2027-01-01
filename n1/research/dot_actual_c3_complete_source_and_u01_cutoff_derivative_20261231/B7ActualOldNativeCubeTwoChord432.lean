import ActualNativeCollarCompensatedStartup
import OriginalActualNativeCurvatureChord851
import Mathlib.Tactic.NoncommRing

/-! Literal original primary (15.5) positive cube identity on
the actual old single-grid native raw links, and exact finite
two-chord expansion of its matrix linear difference. No weak
field, no division, no Taylor approximation. True ordered
physical paths; actual root/cube support is not discarded.
Source-only. -/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851
open scoped Matrix
variable {n:ℕ}[NeZero n]

theorem actualOldCubeAdvanceComm432(x:Site n)(i j:Fin 4):
    advance (advance x i) j=advance (advance x j) i:=by
  fin_cases i <;> fin_cases j <;> simp [advance]

/-- Literal group plaquette on the same native positive stored
links as the physical Mat2 plaquette. -/
def actualOldCubePlaquetteGroup432(U:Config n)(x:Site n)(i j:Fin 4):SU2:=
  U (x,i)*U (advance x i,j)*(U (advance x j,i))⁻¹*(U (x,j))⁻¹

theorem actualOldCubePlaquetteMatrix432(U:Config n)(x:Site n)(i j:Fin 4):
    fundamental (actualOldCubePlaquetteGroup432 U x i j)=plaquette U x i j:=by
  simp [actualOldCubePlaquetteGroup432,plaquette,fund_mul,fund_inv]

def actualOldCubeTransportGroup432(U:Config n)(x:Site n)(i j k:Fin 4):SU2:=
  U (x,i)*actualOldCubePlaquetteGroup432 U (advance x i) j k*(U (x,i))⁻¹

/-- Original (15.5). Compare two adjacent-exchange paths 123→321,
relocating each face by its actual single-edge prefix. -/
theorem actualOldCubeBianchiGroup432(U:Config n)(x:Site n)(i j k:Fin 4):
    actualOldCubePlaquetteGroup432 U x i j*
      actualOldCubeTransportGroup432 U x j i k*
      actualOldCubePlaquetteGroup432 U x j k=
    actualOldCubeTransportGroup432 U x i j k*
      actualOldCubePlaquetteGroup432 U x i k*
      actualOldCubeTransportGroup432 U x k i j:=by
  unfold actualOldCubeTransportGroup432 actualOldCubePlaquetteGroup432
  rw [actualOldCubeAdvanceComm432 x j i,
    actualOldCubeAdvanceComm432 x k i,
    actualOldCubeAdvanceComm432 x k j]
  group

/-- Six actual based matrix plaquettes, three on each side
of the same physical cube. Stored signed prefixes and their
own complete coordinate support are recorded separately. -/
def actualOldCubeLeftA432(U:Config n)(x:Site n)(i j k:Fin 4):Mat2:=
  fundamental (actualOldCubePlaquetteGroup432 U x i j)
def actualOldCubeLeftB432(U:Config n)(x:Site n)(i j k:Fin 4):Mat2:=
  fundamental (actualOldCubeTransportGroup432 U x j i k)
def actualOldCubeLeftC432(U:Config n)(x:Site n)(i j k:Fin 4):Mat2:=
  fundamental (actualOldCubePlaquetteGroup432 U x j k)
def actualOldCubeRightA432(U:Config n)(x:Site n)(i j k:Fin 4):Mat2:=
  fundamental (actualOldCubeTransportGroup432 U x i j k)
def actualOldCubeRightB432(U:Config n)(x:Site n)(i j k:Fin 4):Mat2:=
  fundamental (actualOldCubePlaquetteGroup432 U x i k)
def actualOldCubeRightC432(U:Config n)(x:Site n)(i j k:Fin 4):Mat2:=
  fundamental (actualOldCubeTransportGroup432 U x k i j)

theorem actualOldCubeBianchiMatrix432(U:Config n)(x:Site n)(i j k:Fin 4):
    actualOldCubeLeftA432 U x i j k*actualOldCubeLeftB432 U x i j k*
      actualOldCubeLeftC432 U x i j k=
    actualOldCubeRightA432 U x i j k*actualOldCubeRightB432 U x i j k*
      actualOldCubeRightC432 U x i j k:=by
  simpa [actualOldCubeLeftA432,actualOldCubeLeftB432,actualOldCubeLeftC432,
    actualOldCubeRightA432,actualOldCubeRightB432,actualOldCubeRightC432,fund_mul]
    using congrArg fundamental (actualOldCubeBianchiGroup432 U x i j k)

/-- FOUR explicit ordered monomials with ≥2 true chord
factors. This finite list is the actual cube correction
tree, not a matrix square chosen after cancellation. -/
def actualOldCubeHigher432(A B C:Mat2):Mat2:=
  (A-1)*(B-1)+(A-1)*(C-1)+(B-1)*(C-1)+(A-1)*(B-1)*(C-1)

theorem actualOldCubeHigherExpansion432(A B C:Mat2):
    A*B*C-1=(A-1)+(B-1)+(C-1)+actualOldCubeHigher432 A B C:=by
  unfold actualOldCubeHigher432
  noncomm_ring

/-- Exact matrix linear difference of actual cube faces is
a signed EIGHT-term higher chord roster. Apply the original
real-linear Lie projection/color coordinate to this identity
before absolute values; it gives actual alternating (15.4).
All conjugating prefixes remain actual physical reads. -/
theorem actualOldCubeTwoChord432(U:Config n)(x:Site n)(i j k:Fin 4):
    ((actualOldCubeRightA432 U x i j k-1)+
      (actualOldCubeRightB432 U x i j k-1)+
      (actualOldCubeRightC432 U x i j k-1))-
    ((actualOldCubeLeftA432 U x i j k-1)+
      (actualOldCubeLeftB432 U x i j k-1)+
      (actualOldCubeLeftC432 U x i j k-1))=
    actualOldCubeHigher432 (actualOldCubeLeftA432 U x i j k)
      (actualOldCubeLeftB432 U x i j k) (actualOldCubeLeftC432 U x i j k)-
    actualOldCubeHigher432 (actualOldCubeRightA432 U x i j k)
      (actualOldCubeRightB432 U x i j k) (actualOldCubeRightC432 U x i j k):=by
  have h:=congrArg (fun W:Mat2=>W-1) (actualOldCubeBianchiMatrix432 U x i j k)
  simp only [actualOldCubeHigherExpansion432] at h
  let L:Mat2:=(actualOldCubeLeftA432 U x i j k-1)+
    (actualOldCubeLeftB432 U x i j k-1)+(actualOldCubeLeftC432 U x i j k-1)
  let R:Mat2:=(actualOldCubeRightA432 U x i j k-1)+
    (actualOldCubeRightB432 U x i j k-1)+(actualOldCubeRightC432 U x i j k-1)
  let HL:=actualOldCubeHigher432 (actualOldCubeLeftA432 U x i j k)
    (actualOldCubeLeftB432 U x i j k) (actualOldCubeLeftC432 U x i j k)
  let HR:=actualOldCubeHigher432 (actualOldCubeRightA432 U x i j k)
    (actualOldCubeRightB432 U x i j k) (actualOldCubeRightC432 U x i j k)
  have h0:L+HL=R+HR:=h
  change R-L=HL-HR
  calc
    R-L=(R+HR)-HR-L:=by abel
    _=(L+HL)-HR-L:=by rw [h0]
    _=HL-HR:=by abel

theorem actualOldCubeColorOne432(a:Fin 3):colorCoeff (1:Mat2) a=0:=by
  fin_cases a <;> norm_num [colorCoeff,traceReal,colorBasis,Matrix.trace,
    Matrix.mul_apply,Fin.sum_univ_two,Complex.add_re,Complex.mul_re]

theorem actualOldCubeColorSub432(A B:Mat2)(a:Fin 3):
    colorCoeff (A-B) a=colorCoeff A a-colorCoeff B a:=by
  have h:=colorCoeff_add (A-B) B a
  rw [sub_add_cancel] at h
  linarith

/-- Literal original native iPauli coordinate of the actual
cube alternating covariant curvature. This consumes the
existing actual native color projection, not artificial
component-wise matrix scalar. Transported plaquette group
is the one actual conjugated raw field. -/
theorem actualOldCubeNativeCurvatureTwoChord432
    (U:Config n)(x:Site n)(i j k:Fin 4)(a:Fin 3):
    curvature (actualOldCubeTransportGroup432 U x i j k) a+
      curvature (actualOldCubePlaquetteGroup432 U x i k) a+
      curvature (actualOldCubeTransportGroup432 U x k i j) a-
    (curvature (actualOldCubePlaquetteGroup432 U x i j) a+
      curvature (actualOldCubeTransportGroup432 U x j i k) a+
      curvature (actualOldCubePlaquetteGroup432 U x j k) a)=
    colorCoeff (actualOldCubeHigher432 (actualOldCubeLeftA432 U x i j k)
       (actualOldCubeLeftB432 U x i j k) (actualOldCubeLeftC432 U x i j k)) a-
    colorCoeff (actualOldCubeHigher432 (actualOldCubeRightA432 U x i j k)
       (actualOldCubeRightB432 U x i j k) (actualOldCubeRightC432 U x i j k)) a:=by
  have h:=congrArg (fun M:Mat2=>colorCoeff M a) (actualOldCubeTwoChord432 U x i j k)
  simpa [actualOldCubeColorSub432,actualOldCubeColorOne432,colorCoeff_add,curvature,
    actualOldCubeLeftA432,actualOldCubeLeftB432,actualOldCubeLeftC432,
    actualOldCubeRightA432,actualOldCubeRightB432,actualOldCubeRightC432] using h

/-- Eight actual distinct local numerical correction tickets.
The boolean encodes original side (false=left positive,
true=right negative), Fin4 encodes the ordered pair/triple;
these are not factored or merged by equal numerical value. -/
abbrev ActualOldCubeCorrectionKey432:=Bool×Fin 4

def actualOldCubeHigherTerm432(A B C:Mat2)(j:Fin 4):Mat2:=
  ![(A-1)*(B-1),(A-1)*(C-1),(B-1)*(C-1),(A-1)*(B-1)*(C-1)] j

theorem actualOldCubeHigherTermSum432(A B C:Mat2):
    (∑ j:Fin 4,actualOldCubeHigherTerm432 A B C j)=actualOldCubeHigher432 A B C:=by
  simp [actualOldCubeHigherTerm432,actualOldCubeHigher432,Fin.sum_univ_four]

def actualOldCubeCorrectionTerm432
    (U:Config n)(x:Site n)(i j k:Fin 4)(a:Fin 3)
    (q:ActualOldCubeCorrectionKey432):ℝ:=
  if q.1 then
    -colorCoeff (actualOldCubeHigherTerm432 (actualOldCubeRightA432 U x i j k)
      (actualOldCubeRightB432 U x i j k) (actualOldCubeRightC432 U x i j k) q.2) a
  else
    colorCoeff (actualOldCubeHigherTerm432 (actualOldCubeLeftA432 U x i j k)
      (actualOldCubeLeftB432 U x i j k) (actualOldCubeLeftC432 U x i j k) q.2) a

/-- The complete finite signed actual correction roster
recovers the native physical curvature row. The original
full cube support/negative reads remain on every ticket. -/
theorem actualOldCubeCorrectionTermSum432
    (U:Config n)(x:Site n)(i j k:Fin 4)(a:Fin 3):
    (∑ q:ActualOldCubeCorrectionKey432,actualOldCubeCorrectionTerm432 U x i j k a q)=
    curvature (actualOldCubeTransportGroup432 U x i j k) a+
      curvature (actualOldCubePlaquetteGroup432 U x i k) a+
      curvature (actualOldCubeTransportGroup432 U x k i j) a-
    (curvature (actualOldCubePlaquetteGroup432 U x i j) a+
      curvature (actualOldCubeTransportGroup432 U x j i k) a+
      curvature (actualOldCubePlaquetteGroup432 U x j k) a):=by
  rw [actualOldCubeNativeCurvatureTwoChord432 U x i j k a]
  rw [Fintype.sum_prod_type]
  simp only [actualOldCubeCorrectionTerm432,Fintype.sum_bool,if_false,if_true,
    Finset.sum_neg_distrib,←colorCoeff_sum,actualOldCubeHigherTermSum432]
  ring

/-- Original direct local fourth-curvature source reuses
the already proved actual compact native chord theorem. -/
theorem actualOldTopChordQuarticExact432(U:SU2):
    chord U^2-(∑ a:Fin 3,(curvature U a)^2)=chord U^4/4:=by
  rw [curvature_chord_exact]
  ring

/-- Complete true stored positive link support of the
ordered cube exchange. Include all twelve potential edge
reads of its three-dimensional elementary cube (not merely
face endpoints or the final reduced group product). -/
def actualOldCubeLinkReadRoster432(x:Site n)(i j k:Fin 4):Finset (Link n):=
  {(x,i),(advance x j,i),(advance x k,i),(advance (advance x j) k,i),
   (x,j),(advance x i,j),(advance x k,j),(advance (advance x i) k,j),
   (x,k),(advance x i,k),(advance x j,k),(advance (advance x i) j,k)}

/-- Same complete cube read roster for each of the eight
signed numerical tickets. Conservative full cube support
retains all original intermediate prefix/test links. -/
def actualOldCubeCorrectionReadRoster432(x:Site n)(i j k:Fin 4)
    (_:ActualOldCubeCorrectionKey432):Finset (Link n):=
  actualOldCubeLinkReadRoster432 x i j k

theorem actualOldCubeCorrection_readEq432
    (U V:Config n)(x:Site n)(i j k:Fin 4)(a:Fin 3)
    (q:ActualOldCubeCorrectionKey432)
    (h:∀e∈actualOldCubeCorrectionReadRoster432 x i j k q,U e=V e):
    actualOldCubeCorrectionTerm432 U x i j k a q=
      actualOldCubeCorrectionTerm432 V x i j k a q:=by
  have h0:=h (x,i) (by simp [actualOldCubeCorrectionReadRoster432,actualOldCubeLinkReadRoster432])
  have h1:=h (advance x j,i) (by simp [actualOldCubeCorrectionReadRoster432,actualOldCubeLinkReadRoster432])
  have h2:=h (advance x k,i) (by simp [actualOldCubeCorrectionReadRoster432,actualOldCubeLinkReadRoster432])
  have h3:=h (advance (advance x j) k,i) (by simp [actualOldCubeCorrectionReadRoster432,actualOldCubeLinkReadRoster432])
  have h4:=h (x,j) (by simp [actualOldCubeCorrectionReadRoster432,actualOldCubeLinkReadRoster432])
  have h5:=h (advance x i,j) (by simp [actualOldCubeCorrectionReadRoster432,actualOldCubeLinkReadRoster432])
  have h6:=h (advance x k,j) (by simp [actualOldCubeCorrectionReadRoster432,actualOldCubeLinkReadRoster432])
  have h7:=h (advance (advance x i) k,j) (by simp [actualOldCubeCorrectionReadRoster432,actualOldCubeLinkReadRoster432])
  have h8:=h (x,k) (by simp [actualOldCubeCorrectionReadRoster432,actualOldCubeLinkReadRoster432])
  have h9:=h (advance x i,k) (by simp [actualOldCubeCorrectionReadRoster432,actualOldCubeLinkReadRoster432])
  have h10:=h (advance x j,k) (by simp [actualOldCubeCorrectionReadRoster432,actualOldCubeLinkReadRoster432])
  have h11:=h (advance (advance x i) j,k) (by simp [actualOldCubeCorrectionReadRoster432,actualOldCubeLinkReadRoster432])
  simp only [actualOldCubeCorrectionTerm432,actualOldCubeLeftA432,actualOldCubeLeftB432,
    actualOldCubeLeftC432,actualOldCubeRightA432,actualOldCubeRightB432,
    actualOldCubeRightC432,actualOldCubeTransportGroup432,actualOldCubePlaquetteGroup432,
    actualOldCubeAdvanceComm432 x j i,actualOldCubeAdvanceComm432 x k i,
    actualOldCubeAdvanceComm432 x k j,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]

end XuGap.ActualMicroscopicRowsU01
