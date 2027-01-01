import OriginalActualNativeCurvatureChord851
import OriginalActualNativeAdditiveAxialCurl851
import Mathlib.Tactic

/-! Original (15.5)/(16.2) physical cube identity and a literal
finite two-chord matrix correction. All six plaquettes and three
conjugating links use the same original physical Config. No small
field, no logarithm required for the two-chord exact identity. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeAdditiveAxialCurl851

variable {n:ℕ}[NeZero n]
def actualStartupCubeLeft432 (U:Config n)(x:Site n)(i j k:Fin 4):
    SU2×SU2×SU2:=
  (plaquetteGroup U x i j,
   U (x,j)*plaquetteGroup U (advance x j) i k*(U (x,j))⁻¹,
   plaquetteGroup U x j k)

def actualStartupCubeRight432 (U:Config n)(x:Site n)(i j k:Fin 4):
    SU2×SU2×SU2:=
  (U (x,i)*plaquetteGroup U (advance x i) j k*(U (x,i))⁻¹,
   plaquetteGroup U x i k,
   U (x,k)*plaquetteGroup U (advance x k) i j*(U (x,k))⁻¹)

theorem actualStartupCubeProduct_eq432 (U:Config n)(x:Site n)(i j k:Fin 4):
    let L:=actualStartupCubeLeft432 U x i j k
    let R:=actualStartupCubeRight432 U x i j k
    L.1*L.2.1*L.2.2=R.1*R.2.1*R.2.2:=by
  dsimp [actualStartupCubeLeft432,actualStartupCubeRight432,plaquetteGroup]
  simp only [advance_comm x j i,advance_comm x j k,advance_comm x k i]
  group

/-- Four literal noncommuting monomials, each at least two factors
of actual group matrix minus identity. No arbitrary remainder. -/
def actualStartupCubeHigher432 (A B C:Mat2):Mat2:=
  (A-1)*(B-1)+(A-1)*(C-1)+(B-1)*(C-1)+(A-1)*(B-1)*(C-1)

theorem actualStartupCubeHigher_expand432 (A B C:Mat2):
    A*B*C=1+(A-1)+(B-1)+(C-1)+actualStartupCubeHigher432 A B C:=by
  unfold actualStartupCubeHigher432
  noncomm_ring

def actualStartupCubeMatrixHigher432 (M:SU2×SU2×SU2):Mat2:=
  actualStartupCubeHigher432 (fundamental M.1) (fundamental M.2.1) (fundamental M.2.2)

/-- Actual cube linear matrix defect equals the difference of the
two explicit four-term quadratic/cubic banks. -/
theorem actualStartupCubeLinearMatrix432 (U:Config n)(x:Site n)(i j k:Fin 4):
    let L:=actualStartupCubeLeft432 U x i j k
    let R:=actualStartupCubeRight432 U x i j k
    (fundamental R.1-1)+(fundamental R.2.1-1)+(fundamental R.2.2-1)-
      ((fundamental L.1-1)+(fundamental L.2.1-1)+(fundamental L.2.2-1))=
      actualStartupCubeMatrixHigher432 L-actualStartupCubeMatrixHigher432 R:=by
  dsimp
  let L:=actualStartupCubeLeft432 U x i j k
  let R:=actualStartupCubeRight432 U x i j k
  have h:=congrArg fundamental (actualStartupCubeProduct_eq432 U x i j k)
  change fundamental (L.1*L.2.1*L.2.2)=fundamental (R.1*R.2.1*R.2.2) at h
  simp only [fund_mul] at h
  rw [actualStartupCubeHigher_expand432,actualStartupCubeHigher_expand432] at h
  let sL:Mat2:=(fundamental L.1-1)+(fundamental L.2.1-1)+(fundamental L.2.2-1)
  let sR:Mat2:=(fundamental R.1-1)+(fundamental R.2.1-1)+(fundamental R.2.2-1)
  let hL:=actualStartupCubeMatrixHigher432 L
  let hR:=actualStartupCubeMatrixHigher432 R
  have he:1+sL+hL=1+sR+hR:=by
    simpa [sL,sR,hL,hR,actualStartupCubeMatrixHigher432,add_assoc] using h
  change sR-sL=hL-hR
  calc
    _=(1+sR+hR-(1+sL+hL))+(hL-hR):=by abel
    _=hL-hR:=by rw [he,sub_self,zero_add]

/-- Actual projected two-chord correction coefficient in native iPauli
color convention. The matrix identity fixes its literal source, and
linearity of colorCoeff supplies the Bianchi curvature defect. -/
def actualStartupCubeColorCorrection432 (U:Config n)(x:Site n)
    (i j k:Fin 4)(a:Fin 3):ℝ:=
  colorCoeff (actualStartupCubeMatrixHigher432 (actualStartupCubeLeft432 U x i j k)-
    actualStartupCubeMatrixHigher432 (actualStartupCubeRight432 U x i j k)) a

theorem actualStartupCubeColorCorrection_eq432 (U:Config n)(x:Site n)
    (i j k:Fin 4)(a:Fin 3):
    let L:=actualStartupCubeLeft432 U x i j k
    let R:=actualStartupCubeRight432 U x i j k
    colorCoeff ((fundamental R.1-1)+(fundamental R.2.1-1)+(fundamental R.2.2-1)-
      ((fundamental L.1-1)+(fundamental L.2.1-1)+(fundamental L.2.2-1))) a=
    actualStartupCubeColorCorrection432 U x i j k a:=by
  dsimp [actualStartupCubeColorCorrection432]
  rw [actualStartupCubeLinearMatrix432]

theorem actualStartupColorCoeffOne432 (a:Fin 3):colorCoeff (1:Mat2) a=0:=by
  simp [colorCoeff,traceReal,colorBasis_trace]

theorem actualStartupColorCoeffSub432 (A B:Mat2)(a:Fin 3):
    colorCoeff (A-B) a=colorCoeff A a-colorCoeff B a:=by
  have he:A-B=A+((-1:ℂ) • B):=by simp [sub_eq_add_neg]
  rw [he,colorCoeff_add]
  have hh:=colorCoeff_smul (-1) B a
  norm_num at hh
  rw [hh]
  ring

/-- Literal projected alternating d2 curvature sum of the six actual
transported plaquettes. This is precisely the (15.4) defect, with
the whole-frame conjugations retained in actual Left/Right. -/
theorem actualStartupCubeCurvatureDefect432 (U:Config n)(x:Site n)
    (i j k:Fin 4)(a:Fin 3):
    let L:=actualStartupCubeLeft432 U x i j k
    let R:=actualStartupCubeRight432 U x i j k
    curvature R.1 a+curvature R.2.1 a+curvature R.2.2 a-
      (curvature L.1 a+curvature L.2.1 a+curvature L.2.2 a)=
      actualStartupCubeColorCorrection432 U x i j k a:=by
  simpa [actualStartupColorCoeffSub432,colorCoeff_add,actualStartupColorCoeffOne432,
    curvature] using actualStartupCubeColorCorrection_eq432 U x i j k a

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualStartupCubeProduct_eq432
#print axioms Step17Source.Occupied.Marked.actualStartupCubeLinearMatrix432
