import ActualChronologicalSelectedPostWickPaths432
import ActualFullSelectedVectorGuardedMagnitudeIntegrated432

/-! Literal selected chronological coefficient on one fixed physical
chart shape. Path labels/weights and graph membership stay fixed on
the held draw; only their actual numerical coefficients vary. The
complete W and local post-Wick graph/scalar product are produced
from actual old/raw/comparison and primitive rows, not supplied as
an arbitrary output vector. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedComponentIntegrated851
  XuGap.ActualGeneratedOwnerData851 XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators Matrix

/-- Fixed complete physical path shape, same literal labels and
weights for all held arguments of the selected component. -/
structure ActualHeldPathFamily (Z R S:Type) where
  shape:PathMatrix R S
  coeff:Z→∀i j,shape.Path i j→ℂ

def ActualHeldPathFamily.at {Z R S:Type}(A:ActualHeldPathFamily Z R S)(z:Z):PathMatrix R S:=
  {A.shape with coef:=A.coeff z}

variable {Z:Type} {N M:ℕ+}
variable (Graph Log:ActualHeldPathFamily Z (Slot M) (Slot M))
variable {Old Seed K Optional:Type*}[Fintype Old][DecidableEq Old]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
-- These are the actual fixed label types, not path labels chosen
-- anew after seeing the integrated z.
local instance : Fintype (ActualPostGraphKey Graph.shape):=by
  letI:∀i j:Slot M,Fintype (Graph.shape.Path i j):=Graph.shape.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey Log.shape):=by
  letI:∀i:Slot M,Fintype (Log.shape.Path i i):=fun i=>Log.shape.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey Graph.shape):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey Log.shape):=Classical.decEq _
variable (mult:ActualStageExponentKey Graph.shape Log.shape Old→ℕ)
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)

variable (raw:Z→Paper.Grassmann N)(old:Z→InheritedPhysicalExt N)
variable (comparison:Z→List (List (PhysicalComparisonTerm (Slot N))))
variable (Pplus J Pc Pminus P M0 Mc:ActualHeldPathFamily Z (Slot N) (Slot N))
variable (Ep:ActualHeldPathFamily Z (Slot M) (Slot N))
variable (Eh:ActualHeldPathFamily Z (Slot N) (Slot M))

/-- Actual local output graph/trace path product times the complete
primitive path W. Factorial here is the real component first
incidence factorial; any later log/restore divisor is separate. -/
def actualChronologicalHeldW (h:ℝ)(z:Z):GraphExt (Slot M):=
  actualLocalPostWickCoefficient (Graph.at z) (Log.at z) mult N M L cutN
    Bset Kset O read c h
      (actualCompleteWeightedPhysicalPathSource (raw z) (old z) (comparison z)
        (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z)
        (M0.at z) (Mc.at z) (Ep.at z) (Eh.at z) h)

/-- Exact numerical deterministic cost of the actual joined source,
once the true open and pair weighted row rates s,b are supplied. -/
def actualChronologicalHeldWPrice (h s b:ℝ)(z:Z):ℝ:=
  let r:=s+2*(Real.sqrt b/h)
  ‖actualLocalFirstExponentDivisor (Graph.at z) (Log.at z) mult N M L cutN Bset Kset O read c‖*
    actualLocalPostWickPrice (Graph.at z) (Log.at z) mult N M L cutN Bset Kset O read c h*
      (actualInputExteriorRadius (h*r) (actualWholeRawCentered N (raw z))*
        actualInputExteriorRadius (h*r) (old z)*
        actualInputExteriorRadius (h*r) (actualWholeComparisonSymbol (comparison z)))

theorem actualChronologicalHeldW_cap (h s b:ℝ)(z:Z)(hh:0<h)(hb:0<b)(hs:0≤s)
    (wD:XuGap.ActualThreeListCompleteWick851.weightGEOne (Graph.at z))
    (wS:XuGap.ActualThreeListCompleteWick851.weightGEOne (Log.at z))
    (hO:PathRow (OriginalActualThreeListOpenPairPaths851.actualOpenPath
      (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z) (Ep.at z) (Eh.at z)) s)
    (hPair:PathRow (OriginalActualThreeListOpenPairPaths851.actualContinuedPairPath
      (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z) (M0.at z) (Mc.at z)) b)
    (hOw:XuGap.ActualThreeListCompleteWick851.weightGEOne
      (OriginalActualThreeListOpenPairPaths851.actualOpenPath
      (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z) (Ep.at z) (Eh.at z)))
    (hPw:XuGap.ActualThreeListCompleteWick851.weightGEOne
      (OriginalActualThreeListOpenPairPaths851.actualContinuedPairPath
      (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z) (M0.at z) (Mc.at z))):
    actualExteriorL1 (actualChronologicalHeldW Graph Log mult L cutN Bset Kset O read c
      raw old comparison Pplus J Pc Pminus P M0 Mc Ep Eh h z)≤
    actualChronologicalHeldWPrice Graph Log mult L cutN Bset Kset O read c raw old comparison h s b z:=by
  unfold actualChronologicalHeldW actualChronologicalHeldWPrice
  refine (actualLocalPostWickCoefficient_bound (Graph.at z) (Log.at z) mult
    N M L cutN Bset Kset O read c h _ wD wS).trans ?_
  gcongr
  exact actualCompleteWeightedPhysicalPathSource_cap (raw z) (old z) (comparison z)
    (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z) (M0.at z) (Mc.at z)
    (Ep.at z) (Eh.at z) h s b hh hb hs hO hPair hOw hPw

end Step17Source.Occupied.Marked
