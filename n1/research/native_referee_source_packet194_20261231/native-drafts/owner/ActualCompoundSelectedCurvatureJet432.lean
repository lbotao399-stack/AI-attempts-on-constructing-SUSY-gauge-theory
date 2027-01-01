import ActualCompoundSelectedRowsWindows432
import ActualHardTwoOrientedRowPath432
import OriginalActualNativePathJetPrice851

/-! Literal selected (10.15) fine curvature derivative coefficient,
using the strict native signed path exponential jet on the same X.U
and actual FineCol. This supplies the finite coefficient of the true
left-coordinate product derivative, with repeats and reverse signs.
Actual stationary soft predictor implicit derivative remains separate.
Source only; no Lean replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeAdjointPathLipschitz851 XuGap.ActualPhysicalRowPriceBinding851
open scoped Matrix BigOperators Matrix.Norms.L2Operator

variable {n:ℕ}[NeZero n]

def oneStoredColor (e:Link n)(c:Fin 3)(l:Link n):Mat2:=
  if l=e then colorBasis c else 0

def routeStoredLink (x:Site n)(s:Step):Link n:=
  match s with
  | .inl j=>(x,j)
  | .inr j=>(retreat x j,j)

def routeStoredLinks (x:Site n)(p:List Step):List (Link n):=
  match p with
  | []=>[]
  | s::q=>routeStoredLink x s::routeStoredLinks (stepEnd x s) q

theorem nativeFirstJetCons (U:Config n)(A:Link n→Mat2)(x:Site n)(s:Step)(p:List Step):
    pathJet U A x (s::p) 1=
      stepJet U A x s 0*pathJet U A (stepEnd x s) p 1+
      stepJet U A x s 1*pathJet U A (stepEnd x s) p 0:=by
  norm_num [pathJet,Finset.sum_range_succ]

theorem nativeFirstStrikeOutside (U:Config n)(e:Link n)(c:Fin 3)(x:Site n)(s:Step)
    (he:routeStoredLink x s≠e):stepJet U (oneStoredColor e c) x s 1=0:=by
  cases s <;> simp [routeStoredLink] at he
  all_goals simp [stepJet,oneStoredColor,he]

theorem nativeFirstPathJetOutside (U:Config n)(e:Link n)(c:Fin 3)(x:Site n)(p:List Step)
    (he:e∉routeStoredLinks x p):pathJet U (oneStoredColor e c) x p 1=0:=by
  induction p generalizing x with
  | nil=>simp [pathJet]
  | cons s p ih=>
      simp only [routeStoredLinks,List.mem_cons,not_or] at he
      rw [nativeFirstJetCons,ih _ he.2,nativeFirstStrikeOutside U e c x s (Ne.symm he.1)]
      simp

def nativeSelectedFaceRoute (μ ν:Fin 4):List Step:=
  [.inl μ,.inl ν,.inr μ,.inr ν]

/-- EXACT finite linear curvature coefficient for the actual selected
native physical face. Left exponential strike positive, inverse
strike on the right; color extraction real-linear as curvature. -/
def actualNativeCurvatureJet (U:Config n)(x:Site n)(μ ν:Fin 4)(e:Link n)(c c':Fin 3):ℝ:=
  colorCoeff (pathJet U (oneStoredColor e c) x (nativeSelectedFaceRoute μ ν) 1) c'

theorem actualNativeCurvatureJetOutside (U:Config n)(x:Site n)(μ ν:Fin 4)(e:Link n)(c c':Fin 3)
    (he:e∉routeStoredLinks x (nativeSelectedFaceRoute μ ν)):
    actualNativeCurvatureJet U x μ ν e c c'=0:=by
  unfold actualNativeCurvatureJet
  rw [nativeFirstPathJetOutside U e c x _ he]
  fin_cases c' <;> simp [colorCoeff]

theorem actualNativeFaceJetPrice (U:Config n)(x:Site n)(μ ν:Fin 4)(e:Link n)(c:Fin 3):
    ‖pathJet U (oneStoredColor e c) x (nativeSelectedFaceRoute μ ν) 1‖≤4:=by
  have hX:∀l,‖oneStoredColor e c l‖≤(1:ℝ):=by
    intro l
    by_cases he:l=e <;> simp [oneStoredColor,he,physicalColorBasisNorm]
  have hh:=actualPathJetPrice U (oneStoredColor e c) x
    (nativeSelectedFaceRoute μ ν) 1 1 (by norm_num) hX
  simpa [nativeSelectedFaceRoute] using hh

variable (N M:ℕ+)
variable {F B C K H:Type}[Fintype F][Fintype B][Fintype C][Fintype K][Fintype H]
  [DecidableEq F][DecidableEq C]

/-- Actual first compound dF at the same selected copied physical
chart, in the common positive FineCol coordinates. -/
def compoundActualCurvatureDerivative
    (cutFine:Paper.Lattice (N*2))
    (X:H→Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
    (h:H)(p:F)(c':Fin 3)(q:FineCol N):ℝ:=
  actualNativeCurvatureJet (X h).U ((X h).fx p) ((X h).fμ p) ((X h).fν p)
    ((siteEquiv (N*2) cutFine).symm q.1.1,q.1.2) q.2 c'

/-- Actual hard-mid left-coordinate first product tangent, reduced
right-trivialization. No independent midpoint Lie variation. -/
theorem actualHardMidRightTangent (u v:SU2)(a b:Mat2):
    (a*fundamental u*fundamental v+fundamental u*b*fundamental v)*
        fundamental (u*v)⁻¹=
      a+fundamental u*b*fundamental u⁻¹:=by
  have hu:fundamental u*fundamental u⁻¹=1:=by rw [fund_inv,fund_unitaryR]
  have hv:fundamental v*fundamental v⁻¹=1:=by rw [fund_inv,fund_unitaryR]
  rw [mul_inv_rev,fund_mul,add_mul]
  calc
    _=a*(fundamental u*(fundamental v*fundamental v⁻¹)*fundamental u⁻¹)+
       fundamental u*b*(fundamental v*fundamental v⁻¹)*fundamental u⁻¹:=by noncomm_ring
    _=_:=by simp [hv,hu]

/-- Actual designated hard two stored links from the true Paper
physical path; this is the native right-trivialized fine-color input. -/
def actualHardMidTangent (U:Paper.GaugeField (N*2))(a:FineLink N→Mat2)
    (j:CoarseLink N):Mat2:=
  let u:=sourceLink (U (firstLink N j))
  a (firstLink N j)+fundamental u*a (secondLink N j)*fundamental u⁻¹

theorem actualHardMidTangentRead (U:Paper.GaugeField (N*2))(a:FineLink N→Mat2)
    (j:CoarseLink N):
    let u:=sourceLink (U (firstLink N j))
    let v:=sourceLink (U (secondLink N j))
    (a (firstLink N j)*fundamental u*fundamental v+
      fundamental u*a (secondLink N j)*fundamental v)*fundamental (u*v)⁻¹
      =actualHardMidTangent N U a j:=by
  exact actualHardMidRightTangent _ _ _ _

#print axioms nativeFirstJetCons
#print axioms nativeFirstPathJetOutside
#print axioms actualNativeCurvatureJetOutside
#print axioms actualNativeFaceJetPrice
#print axioms actualHardMidRightTangent
#print axioms actualHardMidTangentRead
end Step17Source.Occupied.HardTwo
