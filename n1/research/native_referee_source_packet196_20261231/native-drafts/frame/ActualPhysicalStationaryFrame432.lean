import OriginalActualFrameCompletedProjector851
import OriginalActualFrameRowMinimizer851
import OriginalActualPhysicalFlatSymbolEntry851
import ActualCompoundSelectedCurvatureJet432
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! Literal finite original rooted-frame objective in entire real
coordinates, signed actual physical paths including preliminary
gauge undo. Completed Y and H/B are derivatives of THIS objective,
not supplied arbitrary matrices. The actual protected-branch IFT,
analytic exp identities and chain-rule source remain mathematical
supplier tasks. Source only, no replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualPhysicalFlatSymbolEntry851
 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix

def actualFrameCosSeries (s:ℝ):ℝ:=
  ∑'j:ℕ,((-1:ℝ)^j*s^j)/(Nat.factorial (2*j):ℝ)

def actualFrameSincSeries (s:ℝ):ℝ:=
  ∑'j:ℕ,((-1:ℝ)^j*s^j)/(Nat.factorial (2*j+1):ℝ)

def actualFrameLie (v:Fin 3→ℝ):Mat2:=∑c,(v c:ℂ) • colorBasis c

/-- Entire no-sqrt-singularity exp on actual i-Pauli coordinates:
C(s)I+S(s)X(v), s=Σ v_c². Physical exp identity from the actual
Pauli square and convergent cos/sinc series, not arbitrary matrix. -/
def actualFrameExp (v:Fin 3→ℝ):Mat2:=
  let s:=∑c,v c^2
  (actualFrameCosSeries s:ℂ) • (1:Mat2)+(actualFrameSincSeries s:ℂ) • actualFrameLie v

variable {n:ℕ}[NeZero n]
abbrev ActualFrameInput (n:ℕ):=Link n×Fin 3→ℝ

/-- Actual positive left-coordinate variation and reverse read:
(E(a)Ubar)^-1=Ubar^-1 E(-a), retaining the stored predecessor. -/
def actualFrameStepMatrix (Ubar:Config n)(a:ActualFrameInput n)(x:Site n)(s:Step):Mat2:=
  match s with
  | .inl j=>actualFrameExp (fun c=>a ((x,j),c))*fundamental (Ubar (x,j))
  | .inr j=>fundamental ((Ubar (retreat x j,j))⁻¹)*
      actualFrameExp (fun c=>-a ((retreat x j,j),c))

def actualFramePathMatrix (Ubar:Config n)(a:ActualFrameInput n)(x:Site n)(p:List Step):Mat2:=
  match p with
  | []=>1
  | s::q=>actualFrameStepMatrix Ubar a x s*actualFramePathMatrix Ubar a (stepEnd x s) q

/-- Literal complete actual finite pair-route table on protected
branch. Each preliminary is the prescribed actual axial root path;
pair placement o retains actual signed route, not an abstract
sample covariance. First compound producer supplies expanded
actual hard2 MID path reads, ordinary producer supplies own paths. -/
structure ActualFramePairRoutes (n:ℕ)(I J:Type) where
  root:Site n
  site:I→Site n
  preliminary:I→List Step
  pair:I→I→J→List Step
  weight:J→ℝ

variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
variable (Ubar:Config n)(W:ActualFramePairRoutes n I J)

def actualFramePairMatrix (a:ActualFrameInput n)(x u:I)(o:J):Mat2:=
  actualFramePathMatrix Ubar a W.root (W.preliminary x)*
    actualFramePathMatrix Ubar a (W.site x) (W.pair x u o)*
    actualFramePathMatrix Ubar a (endSigned W.root (W.preliminary u))
      (reverseGaugeRoute (W.preliminary u))

/-- Literal original F=p0^-2 Σ w chord²/2, expressed as the actual
real trace of frame and pair matrices. This has mean-zero flat
quadratic p0^-1 ||Pz||², not a new objective. -/
def actualFrameObjective (a:ActualFrameInput n)(z:FrameVec I):ℝ:=
  ((Fintype.card I:ℝ)^2)⁻¹*
    ∑x:I,∑u:I,∑o:J,W.weight o*
      (1-(1/2:ℝ)*traceReal
        (actualFrameExp (fun c=>z (x,c))*actualFramePairMatrix Ubar W a x u o*
         actualFrameExp (fun c=>-z (u,c))))

/-- The finite coordinate objective equals the actual original
compact-group complete-pair cost once the actual exp/path matrices
are registered as the stated physical group reads. This is an
exact normalization crosswalk, not a replacement objective. -/
theorem actualFrameObjectiveGroupExact
    (a:ActualFrameInput n)(z:FrameVec I)(h:I→SU2)(Q:I→I→J→SU2)
    (hpos:∀x,actualFrameExp (fun c=>z (x,c))=fundamental (h x))
    (hneg:∀u,actualFrameExp (fun c=>-z (u,c))=fundamental (h u)⁻¹)
    (hpair:∀x u o,actualFramePairMatrix Ubar W a x u o=fundamental (Q x u o)):
    actualFrameObjective Ubar W a z=totalCost Q W.weight h/(2*(Fintype.card I:ℝ)^2):=by
  have hscalar:∀g:SU2,1-(1/2:ℝ)*traceReal (fundamental g)=chord g^2/2:=by
    intro g
    rw [chord_sq,traceReal_eq]
    ring
  have hrow:∀x u:I,
      (∑o:J,W.weight o*(1-(1/2:ℝ)*traceReal
        (actualFrameExp (fun c=>z (x,c))*actualFramePairMatrix Ubar W a x u o*
         actualFrameExp (fun c=>-z (u,c)))))=(1/2:ℝ)*pairCost Q W.weight h x u:=by
    intro x u
    unfold pairCost
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    rw [hpos x,hneg u,hpair x u o,←fund_mul,←fund_mul,hscalar]
    ring
  unfold actualFrameObjective totalCost
  simp_rw [hrow,←Finset.mul_sum]
  ring

def actualFrameGradient (a:ActualFrameInput n)(z:FrameVec I):FrameVec I:=
  fun i=>fderiv ℝ (fun z'=>actualFrameObjective Ubar W a z') z (Pi.single i 1)

/-- Actual original normalized full-coordinate stationary equation.
Identity on uniform-mean completion only; physical frame is mean
zero at any actual root, not an extra group penalty. -/
def actualFrameY (a:ActualFrameInput n)(z:FrameVec I):FrameVec I:=
  (Fintype.card I:ℝ) •
    (frameP *ᵥ actualFrameGradient Ubar W a (frameP *ᵥ z))+
      (1-frameP)*ᵥz

/-- The artificial identity completion touches only the actual
uniform mean: (I-P)Y=(I-P)z exactly. -/
theorem actualFrameYMeanPart (a:ActualFrameInput n)(z:FrameVec I):
    (1-frameP)*ᵥactualFrameY Ubar W a z=(1-frameP)*ᵥz:=by
  unfold actualFrameY
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
    frameComplementMulP,Matrix.zero_mulVec,smul_zero,zero_add,
    Matrix.mulVec_mulVec,frameComplementIdem]

theorem actualFrameRootCentered (a:ActualFrameInput n)(z:FrameVec I)
    (hz:actualFrameY Ubar W a z=0):frameP*ᵥz=z:=by
  have h:=actualFrameYMeanPart Ubar W a z
  rw [hz,Matrix.mulVec_zero,Matrix.sub_mulVec,Matrix.one_mulVec] at h
  exact (sub_eq_zero.mp h.symm).symm

/-- Literal Jacobian and input derivative of the actual finite Y.
No independently supplied H,B array. They may be evaluated on
the actual protected root; IFT source still required. -/
def actualFrameJacobian (a:ActualFrameInput n)(z:FrameVec I):
    Matrix (FrameSlot I) (FrameSlot I) ℝ:=
  fun i j=>(fderiv ℝ (fun z'=>actualFrameY Ubar W a z') z (Pi.single j 1)) i

def actualFrameInputDerivative (a:ActualFrameInput n)(z:FrameVec I):
    Matrix (FrameSlot I) (Link n×Fin 3) ℝ:=
  fun i j=>(fderiv ℝ (fun a'=>actualFrameY Ubar W a' z) a (Pi.single j 1)) i

/-- Exact finite linear solve for the actual branch derivative.
The chain-rule equation is a named obligation of the ACTUAL
protected implicit branch; this receiver only pays the unique
inverse step and does not claim analytic IFT or arbitrary Y. -/
theorem actualFrameImplicitLinearReceiver
    (a:ActualFrameInput n)(z:FrameVec I)(b:ActualFrameInput n)(u:FrameVec I)
    (Hinv:Matrix (FrameSlot I) (FrameSlot I) ℝ)
    (hinv:Hinv*actualFrameJacobian Ubar W a z=1)
    (hchain:actualFrameJacobian Ubar W a z*ᵥu+
        actualFrameInputDerivative Ubar W a z*ᵥb=0):
    u=-(Hinv*ᵥ(actualFrameInputDerivative Ubar W a z*ᵥb)):=by
  have h:=congrArg (fun v:FrameVec I=>Hinv*ᵥv) hchain
  rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,hinv,Matrix.one_mulVec,Matrix.mulVec_zero] at h
  calc
    u=(u+Hinv*ᵥ(actualFrameInputDerivative Ubar W a z*ᵥb))-
      Hinv*ᵥ(actualFrameInputDerivative Ubar W a z*ᵥb):=by abel
    _=_:=by rw [h,zero_sub]

#print axioms actualFrameObjectiveGroupExact
#print axioms actualFrameYMeanPart
#print axioms actualFrameRootCentered
#print axioms actualFrameImplicitLinearReceiver
end Step17Source.Occupied.HardTwo
