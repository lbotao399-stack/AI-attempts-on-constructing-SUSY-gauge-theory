import OriginalActualPhysicalRowPriceBinding851
import ActualPhysicalRowMatrixRegistration432
import Mathlib.Tactic

/-! Original Lemma16.1 (16.4), exact numerical kept row of the
actual registered raw hard-fine initial Wilson Input. This is the
pre-conversion residual, not the grouped short E bank. The local
curvature-square defect has exact degree-4 term and explicit
degree≥6 remainder; canonical C4 registration still separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
variable {F B C K:Type*}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq C]
variable (X:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))

def actualStartupWilsonKrem432 (p:F)(a:Fin 3):ℝ:=
  X.eval.fine (p,1,a)-Real.sqrt (1-X.cd)*curvature (X.fineGroup p) a

def actualStartupWilsonKeptResidual432 (p:F):ℝ:=
  (1-X.cd)/2*(chord (X.fineGroup p)^2-
    ∑a:Fin 3,(curvature (X.fineGroup p) a)^2)-
  Real.sqrt (1-X.cd)*(∑a:Fin 3,
    curvature (X.fineGroup p) a*actualStartupWilsonKrem432 X p a)-
  (∑a:Fin 3,(actualStartupWilsonKrem432 X p a)^2)/2

/-- Exact actual kept row difference A_W−A_base, no bare determinant
or pull/affine terms. The latter occur at the later RG step. -/
theorem actualStartupWilsonKeptResidual_eq432 (p:F)
    (hcd:X.cd≤1)(hgood:chord (X.fineGroup p)≤X.t)
    (hmask:X.eval.mask p=true):
    chord (X.fineGroup p)^2/2-fineBase X.eval p=
      actualStartupWilsonKeptResidual432 X p:=by
  have hc:(Real.sqrt (1-X.cd))^2=1-X.cd:=Real.sq_sqrt (by linarith)
  unfold fineBase clipped actualStartupWilsonKeptResidual432 actualStartupWilsonKrem432
  rw [show X.eval.cd=X.cd from rfl,show X.eval.bf=X.bf from rfl,
    show X.eval.t=X.t from rfl,show X.eval.r p=chord (X.fineGroup p) from rfl,
    if_pos hgood,hmask,if_true]
  simp only [Fin.sum_univ_three]
  linear_combination -(hc/2) * ((curvature (X.fineGroup p) 0)^2+
    (curvature (X.fineGroup p) 1)^2+(curvature (X.fineGroup p) 2)^2)

/-- Actual exact native SU2 relation fixes the strictly local
quartic curvature polynomial and the higher valuation remainder. -/
def actualStartupWilsonLocalQuartic432 (p:F):ℝ:=
  (1-X.cd)/8*(∑a:Fin 3,(curvature (X.fineGroup p) a)^2)^2

def actualStartupWilsonLocalHigher432 (p:F):ℝ:=
  (1-X.cd)/8*(chord (X.fineGroup p)^6/2-chord (X.fineGroup p)^8/16)

theorem actualStartupWilsonLocalSplit432 (p:F):
    (1-X.cd)/2*(chord (X.fineGroup p)^2-
      ∑a:Fin 3,(curvature (X.fineGroup p) a)^2)=
      actualStartupWilsonLocalQuartic432 X p+
      actualStartupWilsonLocalHigher432 X p:=by
  unfold actualStartupWilsonLocalQuartic432 actualStartupWilsonLocalHigher432
  rw [curvature_chord_exact]
  ring

/-- Negative sign of Wilson residual in the original positive E
exponent. This particular explicit higher local leaf is separate
from the actual canonical C4 registration and mixed path residual. -/
def actualStartupWilsonLocalHigherE432 (ζ:ℂ)(p:F):ℂ:=
  -ζ*(actualStartupWilsonLocalHigher432 X p:ℂ)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualStartupWilsonLocalSplit432
