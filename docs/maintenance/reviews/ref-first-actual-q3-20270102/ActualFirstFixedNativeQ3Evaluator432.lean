import ActualFirstFixedNativeQ2Evaluator432

/-! Exact third physical log jet on the SAME literal native fixed
patch. Definitions use ordered BCH, physical absolute mean-zero
frame stationarity, actual root frames and normalized quaternion
mean. The analytic identification to the minimizing branch is
proved in the companion source note, not inferred from this leaf. -/
noncomputable section
namespace ActualFirstExactQ2Core432
open Step17Source.Occupied.Marked
open scoped BigOperators

structure PhysicalLieJet3 where
  one : Lie3
  two : Lie3
  three : Lie3

theorem PhysicalLieJet3.eq_fields (x y:PhysicalLieJet3)
    (h1:x.one=y.one)(h2:x.two=y.two)(h3:x.three=y.three):x=y:=by
  cases x
  cases y
  cases h1
  cases h2
  cases h3
  rfl

def jetZero : PhysicalLieJet3:=⟨0,0,0⟩
def jetNeg (x:PhysicalLieJet3):PhysicalLieJet3:=⟨-x.one,-x.two,-x.three⟩

def jetBCH (x y:PhysicalLieJet3):PhysicalLieJet3 :=
  ⟨x.one+y.one,
   x.two+y.two+(1/2:ℝ) • colorBracket x.one y.one,
   x.three+y.three+
      (1/2:ℝ) • (colorBracket x.one y.two+colorBracket x.two y.one)+
      (1/12:ℝ) • (colorBracket x.one (colorBracket x.one y.one)+
        colorBracket y.one (colorBracket y.one x.one))⟩

def colorNormSq (v:Lie3):ℝ:=∑c:Fin 3,(v c)^2

def jetSineThird (x:PhysicalLieJet3):Lie3:=
  x.three-(colorNormSq x.one/6) • x.one

theorem jetBCH_zero_left (x:PhysicalLieJet3):jetBCH jetZero x=x:=by
  cases x
  simp [jetBCH,jetZero,colorBracket]
  constructor <;> funext c <;> fin_cases c <;> rfl

theorem jetBCH_inverse (x:PhysicalLieJet3):jetBCH x (jetNeg x)=jetZero:=by
  apply PhysicalLieJet3.eq_fields
  all_goals
    funext c
    fin_cases c <;>
      simp [jetBCH,jetNeg,jetZero,colorBracket,Pi.add_apply,Pi.neg_apply,Pi.smul_apply]
      <;> ring

variable {n:ℕ}[NeZero n]
def physicalStepJet3 (A B C:ColorCochain n)(x:Site n)(s:Step):PhysicalLieJet3:=
  ⟨stepColor A x s,stepColor B x s,stepColor C x s⟩

def physicalPathJet3 (A B C:ColorCochain n)(x:Site n):List Step→PhysicalLieJet3
  | []=>jetZero
  | s::p=>jetBCH (physicalStepJet3 A B C x s) (physicalPathJet3 A B C (stepEnd x s) p)

theorem physicalPathJet3_one (A B C:ColorCochain n)(x:Site n)(p:List Step):
    (physicalPathJet3 A B C x p).one=pathOne A x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    rw [physicalPathJet3, pathOne_cons]
    change stepColor A x s+(physicalPathJet3 A B C (stepEnd x s) p).one=_
    rw [ih]

theorem physicalPathJet3_two (A B C:ColorCochain n)(x:Site n)(p:List Step):
    (physicalPathJet3 A B C x p).two=pathTwo A B x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    change stepColor B x s+(physicalPathJet3 A B C (stepEnd x s) p).two+
      (1/2:ℝ) • colorBracket (stepColor A x s)
        (physicalPathJet3 A B C (stepEnd x s) p).one=_
    rw [ih,physicalPathJet3_one]
    rfl

variable {I O:Type}[Fintype I][Fintype O]

def physicalFrameZeroThird (W:FrameRoutes n I O)(A B:ColorCochain n)(x:I):PhysicalLieJet3:=
  ⟨frameOne W A x,frameTwo W A B x,0⟩

def physicalFrameThirdResponse (W:FrameRoutes n I O)(A B C:ColorCochain n)(x:I):Lie3:=
  fun k=>-(∑y:I,∑o:O,W.weight o*
    jetSineThird (jetBCH
      (jetBCH (physicalFrameZeroThird W A B x)
        (physicalPathJet3 A B C (W.site x) (W.pair x y o)))
      (jetNeg (physicalFrameZeroThird W A B y))) k)/(Fintype.card I:ℝ)

def physicalFrameJet3 (W:FrameRoutes n I O)(A B C:ColorCochain n)(x:I):PhysicalLieJet3:=
  ⟨frameOne W A x,frameTwo W A B x,physicalFrameThirdResponse W A B C x⟩

def physicalRootJet3 (W:FrameRoutes n I O)(A B C:ColorCochain n)(r x:I):PhysicalLieJet3:=
  jetBCH (jetNeg (physicalFrameJet3 W A B C r)) (physicalFrameJet3 W A B C x)

def physicalMeanLogThird (mu1 mu3 cubicMoment:Lie3)(squareMoment:ℝ):Lie3:=
  mu3-(1/6:ℝ) • cubicMoment+(squareMoment/2) • mu1-
    (colorNormSq mu1/3) • mu1

/-- Single identical sample: the original quaternion cubic
normalization correction vanishes for the LOG coefficient. -/
theorem physicalMeanLogThird_constant (v w:Lie3):
    physicalMeanLogThird v w (colorNormSq v • v) (colorNormSq v)=w:=by
  funext k
  simp [physicalMeanLogThird,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable {D:Type}[Fintype D]
def physicalNormalizeMeanJet3 (ell:D→PhysicalLieJet3)(w:D→ℝ):PhysicalLieJet3:=
  let mu1:=∑d:D,w d • (ell d).one
  let mu2:=∑d:D,w d • (ell d).two
  let mu3:=∑d:D,w d • (ell d).three
  let sq:=∑d:D,w d*colorNormSq (ell d).one
  let cu:=∑d:D,(w d*colorNormSq (ell d).one) • (ell d).one
  ⟨mu1,mu2,physicalMeanLogThird mu1 mu3 cu sq⟩

/-- Literal fixed same-radius patch and ordered J-fold member.
Both endpoint frames and connector use the exact native geometry
already compiled in ActualFirstFixedNativeQ2Evaluator432. -/
def physicalFixedPredictorJet3 (L J:ℕ)(p:ActualFixedPredictorPatchChoice L J)
    (rL rR:Site n)(axis:Fin 4)(A B C:ColorCochain n):PhysicalLieJet3:=
  let WL:=physicalFixedFrame p.radius rL
  let WR:=physicalFixedFrame p.radius rR
  let rt:=actualFixedPatchRoot p.radius
  let ell:=fun d:OffsetChoice L J=>
    let x:=p.member d
    jetBCH
      (jetBCH (physicalRootJet3 WL A B C rt x)
        (physicalPathJet3 A B C (WL.site x) (List.replicate L (.inl axis))))
      (jetNeg (physicalRootJet3 WR A B C rt x))
  physicalNormalizeMeanJet3 ell (fun _=>1/(L:ℝ)^(4*J))

def physicalActualFirstPredictorJet3 (L J:ℕ)(hL:0<L)(rL rR:Site n)(axis:Fin 4)
    (A B C:ColorCochain n):PhysicalLieJet3:=
  physicalFixedPredictorJet3 L J (physicalActualOlderPatch L J hL) rL rR axis A B C

/-- The full relative soft noise sine third coefficient from the
actual predictor LOG jet. This is what enters the E3 row. -/
def physicalNoiseSineThird (coarse:Lie3)(Q:PhysicalLieJet3):Lie3:=
  jetSineThird (jetBCH ⟨coarse,0,0⟩ (jetNeg Q))

end ActualFirstExactQ2Core432
#print axioms ActualFirstExactQ2Core432.jetBCH_zero_left
#print axioms ActualFirstExactQ2Core432.jetBCH_inverse
#print axioms ActualFirstExactQ2Core432.physicalPathJet3_one
#print axioms ActualFirstExactQ2Core432.physicalPathJet3_two
#print axioms ActualFirstExactQ2Core432.physicalMeanLogThird_constant
