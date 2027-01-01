import ActualOldCompactBorelSelectorComplete432
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Metrizable.Urysohn
import XuGap.ActualSU2HaarU01
import ActualOldNativeRawBasedMinUnique432

/-! Original literal raw frame on the successful based-weak event:
a certified Borel global minimizer of the same raw cost, normalized
by its root value, equals the historical rooted
minimizer by native uniqueness. Failure reads the original axial
tag. No equality of arbitrary rough compact choices. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualFrameCompletedProjector851
open scoped BigOperators
open Set TopologicalSpace
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
local notation "r" y=>fineCenter step.L step.hL hNM y
local notation "W" U y=>actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable (r y) T.lift (T.order y))

theorem actualOldRawPathContinuousDirect432(x:Site N.val)(p:List Step):
    Continuous (fun U:Config N.val=>signedTransport U x p):=by
  induction p generalizing x with
  | nil=>exact continuous_const
  | cons s p ih=>
    change Continuous (fun U:Config N.val=>stepUnit U x s*signedTransport U (stepEnd x s) p)
    apply Continuous.mul _ (ih _)
    cases s with
    | inl j=>exact continuous_apply (x,j)
    | inr j=>exact (continuous_apply (retreat x j,j)).inv

theorem actualOldNativeRawRootContinuous432(y:Site M.val)(i:I)(σ:FrameOrder):
    Continuous (fun U:Config N.val=>rawRoot432 G U y i σ):=
  actualOldRawPathContinuousDirect432 _ _
theorem actualOldNativeRawPairContinuous432(y:Site M.val)(i j:I)(o:FrameOrder):
    Continuous (fun U:Config N.val=>rawPair432 G U y i j o):=
  actualOldRawPathContinuousDirect432 _ _
theorem actualOldNativeRawSiteOKOpen432(y:Site M.val):
    IsOpen {U:Config N.val|rawSiteOK432 G U y}:=by
  have he:{U:Config N.val|rawSiteOK432 G U y}=
    ⋂i:I,⋂j:I,⋂o:FrameOrder,⋂σ:FrameOrder,
      {U:Config N.val|chord (rawRoot432 G U y i σ*rawPair432 G U y i j o*
        (rawRoot432 G U y j σ)⁻¹)<(G).δF}:=by
    ext U
    simp [rawSiteOK432]
  rw [he]
  refine isOpen_iInter_of_finite (fun i=>isOpen_iInter_of_finite (fun j=>
    isOpen_iInter_of_finite (fun o=>isOpen_iInter_of_finite (fun σ=>?_))))
  apply isOpen_lt _ continuous_const
  exact actualOldCompactChordContinuous432.comp
    (((actualOldNativeRawRootContinuous432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y i σ).mul
      (actualOldNativeRawPairContinuous432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y i j o)).mul
      (actualOldNativeRawRootContinuous432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y j σ).inv)

theorem actualOldNativeRawSiteOKBasedWeak432(U:Config N.val)(y:Site M.val)
    (h:rawSiteOK432 G U y):
    ∀i j o,chord (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)) i j o)≤δF:=by
  intro i j o
  rw [actualOldNativeRawBasedPairRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y i j o (T.order y)]
  exact (h i j o (T.order y)).le

theorem actualOldNativeRawCostJointContinuous432(y:Site M.val):
    Continuous (fun p:Config N.val×(I→SU2)=>totalCost
      (rawPair432 G p.1 y) (actualOldUniformReference432 FrameOrder) p.2):=by
  unfold totalCost pairCost
  apply continuous_finset_sum
  intro i hi
  apply continuous_finset_sum
  intro j hj
  apply continuous_finset_sum
  intro o ho
  have hi':Continuous (fun p:Config N.val×(I→SU2)=>p.2 i):=(continuous_apply i).comp continuous_snd
  have hj':Continuous (fun p:Config N.val×(I→SU2)=>p.2 j):=(continuous_apply j).comp continuous_snd
  have hp:Continuous (fun p:Config N.val×(I→SU2)=>rawPair432 G p.1 y i j o):=
    (actualOldNativeRawPairContinuous432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y i j o).comp continuous_fst
  exact continuous_const.mul ((actualOldCompactChordContinuous432.comp ((hi'.mul hp).mul hj'.inv)).pow 2)

theorem actualOldNativeRawBorelMinExists432(y:Site M.val):
    ∃h:Config N.val→I→SU2,Measurable h ∧ ∀U q,
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) (h U)≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q:=by
  letI : MetricSpace (I→SU2):=TopologicalSpace.metrizableSpaceMetric (I→SU2)
  exact actualOldContinuousCompactBorelArgmin432
    (fun (U:Config N.val) (h:I→SU2)=>totalCost
      (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) h)
    (actualOldNativeRawCostJointContinuous432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y)

local notation "H" y=>Classical.choose (actualOldNativeRawBorelMinExists432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y)

def actualOldNativeRawBorelRootMin432(U:Config N.val)(y:Site M.val)(i:I):SU2:=
  ((H y) U T.r0)⁻¹*(H y) U i

theorem actualOldNativeRawBorelRootMinMeasurable432(y:Site M.val)(i:I):
    Measurable (fun U:Config N.val=>actualOldNativeRawBorelRootMin432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y i):=by
  have hM:Measurable (H y):=(Classical.choose_spec
    (actualOldNativeRawBorelMinExists432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y)).1
  exact ((measurable_pi_apply T.r0).comp hM).inv.mul ((measurable_pi_apply i).comp hM)

theorem actualOldNativeRawBorelRootMinRoot432(U:Config N.val)(y:Site M.val):
    actualOldNativeRawBorelRootMin432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y T.r0=1:=by
  exact inv_mul_cancel _

theorem actualOldNativeRawBorelRootMinCost432(U:Config N.val)(y:Site M.val):
    ∀f:I→SU2,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder)
      (actualOldNativeRawBorelRootMin432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y)≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) f:=by
  intro f
  unfold actualOldNativeRawBorelRootMin432
  rw [actualOldCompactCostCommonLeft432]
  exact (Classical.choose_spec
    (actualOldNativeRawBorelMinExists432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y)).2 U f

theorem actualOldNativeRawAxialContinuous432(y:Site M.val)(a:TagA)(i:I):
    Continuous (fun U:Config N.val=>rawAxial432 G U y a i):=
  (actualOldRawPathContinuousDirect432 _ _).inv.mul (actualOldRawPathContinuousDirect432 _ _)

/-- Only actual successful rooted compact minimizers are identified.
Failure uses precisely the historical axial tag. -/
theorem actualOldNativeRawSelectedFrameBorel432(a:Site M.val→TagA)(y:Site M.val)(i:I)
    (hUnique:∀U:Config N.val,rawSiteOK432 G U y→
      ∀h k:I→SU2,h T.r0=1→k T.r0=1→
      (∀q,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) h≤
        totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q)→
      (∀q,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) k≤
        totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q)→h=k):
    Measurable (fun U:Config N.val=>rawSelectedFrame432 G U a y i):=by
  classical
  let S:={U:Config N.val|rawSiteOK432 G U y}
  have hS:MeasurableSet S:=
    (actualOldNativeRawSiteOKOpen432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y).measurableSet
  let q:=fun U:Config N.val=>actualOldNativeRawBorelRootMin432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y
  let f:=fun U:Config N.val=>rawAxial432 G U y (a y) i
  have he:(fun U:Config N.val=>rawSelectedFrame432 G U a y i)=
      fun U=>if U∈S then q U i else f U:=by
    funext U
    by_cases hp:rawSiteOK432 G U y
    · have hu:=hUnique U hp (rawRootedMin432 G U y) (q U)
        (rawRootedMinRoot432 G U y)
        (actualOldNativeRawBorelRootMinRoot432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y)
        (rawRootedMinCost432 G U y)
        (actualOldNativeRawBorelRootMinCost432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y)
      simp only [rawSelectedFrame432,if_pos hp,S,mem_setOf_eq]
      exact congrFun hu i
    · simp [rawSelectedFrame432,S,hp,f]
  rw [he]
  exact Measurable.ite hS
    (actualOldNativeRawBorelRootMinMeasurable432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y i)
    (actualOldNativeRawAxialContinuous432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y (a y) i).measurable
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSiteOKOpen432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawBorelRootMinCost432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSelectedFrameBorel432
