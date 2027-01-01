import Step05ActualPhysicalPathReserveAlgebra432

/-! Exact common physical same-side O/C label rebind. A matching
path is transported by an explicit dependent equivalence keeping
coefficient AND weight, not merely equality of absolute prices.
Same side condition is determined only by original actualSide.
The existing held decoded read roster remains the actual one.
-/
noncomputable section
namespace OriginalActualCompletePathMatrix948
open OriginalOffcapInheritedThreeListPair948
open OriginalActualThreeListPhysicalPaths851 OriginalActualThreeListOpenPairPaths851
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators Matrix
variable {l m n:Type*}

structure ActualPhysicalPathLabelEq432 (A B:PathMatrix l m) where
  key:∀i j,A.Path i j≃B.Path i j
  coeff:∀i j p,A.coef i j p=B.coef i j (key i j p)
  weight:∀i j p,A.weight i j p=B.weight i j (key i j p)

theorem ActualPhysicalPathLabelEq432.signed_eq {A B:PathMatrix l m}
    (E:ActualPhysicalPathLabelEq432 A B):signed A=signed B:=by
  ext i j
  letI:=A.finite i j
  letI:=B.finite i j
  unfold signed
  exact Fintype.sum_equiv (E.key i j) _ _ (E.coeff i j)

theorem ActualPhysicalPathLabelEq432.price_eq {A B:PathMatrix l m}
    (E:ActualPhysicalPathLabelEq432 A B):absPrice A=absPrice B:=by
  ext i j
  letI:=A.finite i j
  letI:=B.finite i j
  unfold absPrice
  exact Fintype.sum_equiv (E.key i j) _ _ (fun p=>by rw [E.coeff i j p,E.weight i j p])

namespace ActualPathReserveTriple432

/-- Explicit dependent label equivalence: same-side uses the
original disjoint +half direct / −half reversed labels; mixed-side
is its literal source path. Does not infer labels from price. -/
def continuedPlusKey432(side:n→ActualList)(A:ActualPathReserveTriple432 n n)
    (i j:n):((continued side A).shape.Path i j)≃
      (continuedPath side A.plusPath).Path i j:=by
  by_cases hh:side i=side j
  · simpa [continued,continuedPath,chooseSource,hh,anti,antiPath,add,scale,
      transpose,plusPath] using (Equiv.refl ((anti A).shape.Path i j))
  · simpa [continued,continuedPath,chooseSource,hh,plusPath] using (Equiv.refl (A.shape.Path i j))

def continuedMinusKey432(side:n→ActualList)(A:ActualPathReserveTriple432 n n)
    (i j:n):((continued side A).shape.Path i j)≃
      (continuedPath side A.minusPath).Path i j:=by
  by_cases hh:side i=side j
  · simpa [continued,continuedPath,chooseSource,hh,anti,antiPath,add,scale,
      transpose,minusPath] using (Equiv.refl ((anti A).shape.Path i j))
  · simpa [continued,continuedPath,chooseSource,hh,minusPath] using (Equiv.refl (A.shape.Path i j))

def continuedMajorKey432(side:n→ActualList)(A:ActualPathReserveTriple432 n n)
    (i j:n):((continued side A).shape.Path i j)≃
      (continuedPath side A.majorPath).Path i j:=by
  by_cases hh:side i=side j
  · simpa [continued,continuedPath,chooseSource,hh,anti,antiPath,add,scale,
      transpose,majorPath] using (Equiv.refl ((anti A).shape.Path i j))
  · simpa [continued,continuedPath,chooseSource,hh,majorPath] using (Equiv.refl (A.shape.Path i j))

def continuedPlusLabel432(side:n→ActualList)(A:ActualPathReserveTriple432 n n):
    ActualPhysicalPathLabelEq432 (continued side A).plusPath
      (continuedPath side A.plusPath) where
  key:=continuedPlusKey432 side A
  coeff i j p:=by
    by_cases hh:side i=side j
    · simp [continuedPlusKey432,continued,continuedPath,chooseSource,hh,
        anti,antiPath,add,scale,transpose,plusPath]
    · simp [continuedPlusKey432,continued,continuedPath,chooseSource,hh,plusPath]
  weight i j p:=by
    by_cases hh:side i=side j
    · simp [continuedPlusKey432,continued,continuedPath,chooseSource,hh,
        anti,antiPath,add,scale,transpose,plusPath]
    · simp [continuedPlusKey432,continued,continuedPath,chooseSource,hh,plusPath]

def continuedMinusLabel432(side:n→ActualList)(A:ActualPathReserveTriple432 n n):
    ActualPhysicalPathLabelEq432 (continued side A).minusPath
      (continuedPath side A.minusPath) where
  key:=continuedMinusKey432 side A
  coeff i j p:=by
    by_cases hh:side i=side j
    · simp [continuedMinusKey432,continued,continuedPath,chooseSource,hh,
        anti,antiPath,add,scale,transpose,minusPath]
    · simp [continuedMinusKey432,continued,continuedPath,chooseSource,hh,minusPath]
  weight i j p:=by
    by_cases hh:side i=side j
    · simp [continuedMinusKey432,continued,continuedPath,chooseSource,hh,
        anti,antiPath,add,scale,transpose,minusPath]
    · simp [continuedMinusKey432,continued,continuedPath,chooseSource,hh,minusPath]

def continuedMajorLabel432(side:n→ActualList)(A:ActualPathReserveTriple432 n n):
    ActualPhysicalPathLabelEq432 (continued side A).majorPath
      (continuedPath side A.majorPath) where
  key:=continuedMajorKey432 side A
  coeff i j p:=by
    by_cases hh:side i=side j
    · simp [continuedMajorKey432,continued,continuedPath,chooseSource,hh,
        anti,antiPath,add,scale,transpose,majorPath]
    · simp [continuedMajorKey432,continued,continuedPath,chooseSource,hh,majorPath]
  weight i j p:=by
    by_cases hh:side i=side j
    · simp [continuedMajorKey432,continued,continuedPath,chooseSource,hh,
        anti,antiPath,add,scale,transpose,majorPath]
    · simp [continuedMajorKey432,continued,continuedPath,chooseSource,hh,majorPath]

variable {f:Type*}[Fintype f][DecidableEq f]

def pairReservePlusLabel432(Pplus J Pc Pminus P M Mc:ActualPathReserveTriple432 f f):
    ActualPhysicalPathLabelEq432 (pairReserve Pplus J Pc Pminus P M Mc).plusPath
      (actualContinuedPairPath Pplus.plusPath J.plusPath Pc.plusPath
        Pminus.plusPath P.plusPath M.plusPath Mc.plusPath):=
  continuedPlusLabel432 actualSide (orderedReserve (removal Pminus P) M Mc (creation Pplus J Pc))

def pairReserveMinusLabel432(Pplus J Pc Pminus P M Mc:ActualPathReserveTriple432 f f):
    ActualPhysicalPathLabelEq432 (pairReserve Pplus J Pc Pminus P M Mc).minusPath
      (actualContinuedPairPath Pplus.minusPath J.minusPath Pc.minusPath
        Pminus.minusPath P.minusPath M.minusPath Mc.minusPath):=
  continuedMinusLabel432 actualSide (orderedReserve (removal Pminus P) M Mc (creation Pplus J Pc))

def pairReserveMajorLabel432(Pplus J Pc Pminus P M Mc:ActualPathReserveTriple432 f f):
    ActualPhysicalPathLabelEq432 (pairReserve Pplus J Pc Pminus P M Mc).majorPath
      (actualContinuedPairPath Pplus.majorPath J.majorPath Pc.majorPath
        Pminus.majorPath P.majorPath M.majorPath Mc.majorPath):=
  continuedMajorLabel432 actualSide (orderedReserve (removal Pminus P) M Mc (creation Pplus J Pc))

end ActualPathReserveTriple432
end OriginalActualCompletePathMatrix948

namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualPathMatrixWickRead851 XuGap.ActualWickGeneratedBase851
  XuGap.ActualRecordPathAssignments851 XuGap.ActualExteriorCoefficientRead851
variable {K Out:Type*}[Fintype K][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K)(O O':PathMatrix K Out)(C C':PathMatrix K K)

/-- Exact numerical Wick vector after a LABEL-preserving path
equivalence, not a new path representation with weaker prices.
The true common-label source stays available for Δ estimation. -/
theorem actualWeightedPathVectorLabelRebind432(h:ℝ)
    (hO:ActualPhysicalPathLabelEq432 O O')(hC:ActualPhysicalPathLabelEq432 C C'):
    actualWeightedPathVector key O C h=actualWeightedPathVector key O' C' h:=by
  unfold actualWeightedPathVector
  rw [actualGeneratedFullVectorExact,actualGeneratedFullVectorExact]
  unfold originalActualBaseVector
  have ho:trueOpenKernel (openCoefficient key O) (fun _ p=>p.1)=
      trueOpenKernel (openCoefficient key O') (fun _ p=>p.1):=by
    funext i
    rw [actualPathOpenKernel_signed,actualPathOpenKernel_signed,hO.signed_eq]
  have hc:truePairKernel (fun i j=>pairCoefficient key C i (key j)) h=
      truePairKernel (fun i j=>pairCoefficient key C' i (key j)) h:=by
    funext i j
    rw [actualPathPairKernel_signed,actualPathPairKernel_signed,hC.signed_eq]
  rw [ho,hc]

end Step17Source.Occupied.Marked
