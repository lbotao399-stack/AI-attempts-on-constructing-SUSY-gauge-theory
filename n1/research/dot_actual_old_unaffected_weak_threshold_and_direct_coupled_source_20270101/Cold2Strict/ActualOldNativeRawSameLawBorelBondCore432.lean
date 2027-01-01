import ActualOldNativeRawBasedMinUnique432
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Group.Arithmetic

/-! Literal original raw bond branch: exact normalizedGroupRead
in the physical quaternion coordinates of the same actual
connector average, and same tagged connector on failure. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeQuaternionChord851 XuGap.ActualPredictorTrueMean851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
open Set
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
noncomputable section
local instance : MeasurableSpace QSpace := borel QSpace
local instance : BorelSpace QSpace := ⟨rfl⟩

theorem actualOldRawQvecContinuous432:Continuous (qvec:SU2→QSpace):=by
  unfold qvec
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro i
  have hre:∀a b:Fin 2,Continuous (fun u:SU2=>(fundamental u a b).re):=fun a b=>
    Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp actualOldCompactFundamentalContinuous432))
  have him:∀a b:Fin 2,Continuous (fun u:SU2=>(fundamental u a b).im):=fun a b=>
    Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp actualOldCompactFundamentalContinuous432))
  fin_cases i <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_succ] <;>
    first | exact hre _ _ | exact him _ _

theorem actualOldRawQvecInjective432:Function.Injective (qvec:SU2→QSpace):=by
  intro u v h
  have h0:(fundamental u 0 0).re=(fundamental v 0 0).re:=by
    simpa [qvec] using congrArg (fun z:QSpace=>z 0) h
  have h1:(fundamental u 0 0).im=(fundamental v 0 0).im:=by
    simpa [qvec] using congrArg (fun z:QSpace=>z 1) h
  have h2:(fundamental u 0 1).re=(fundamental v 0 1).re:=by
    simpa [qvec] using congrArg (fun z:QSpace=>z 2) h
  have h3:(fundamental u 0 1).im=(fundamental v 0 1).im:=by
    simpa [qvec] using congrArg (fun z:QSpace=>z 3) h
  have hz:fundamental u 0 0=fundamental v 0 0:=Complex.ext h0 h1
  have hw:fundamental u 0 1=fundamental v 0 1:=Complex.ext h2 h3
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental u=fundamental v
  rw [fundamental_form u,fundamental_form v,hz,hw]

theorem actualOldRawQvecMeasurableEmbedding432:MeasurableEmbedding (qvec:SU2→QSpace):=
  (actualOldRawQvecContinuous432.isClosedEmbedding actualOldRawQvecInjective432).measurableEmbedding

variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)

theorem actualOldRawPathContinuousGen432(x:Site n)(p:List Step):
    Continuous (fun U:Config n=>signedTransport U x p):=by
  induction p generalizing x with
  | nil=>exact continuous_const
  | cons s p ih=>
    change Continuous (fun U:Config n=>stepUnit U x s*signedTransport U (stepEnd x s) p)
    apply Continuous.mul _ (ih _)
    cases s with
    | inl j=>exact continuous_apply (x,j)
    | inr j=>exact (continuous_apply (retreat x j,j)).inv

variable (a:Site m→TagA)
variable (hFrame:∀y i,Measurable (fun U:Config n=>rawSelectedFrame432 G U a y i))
include hFrame

theorem actualOldNativeRawConnectorBorel432(e:Link m)(j:TagB):
    Measurable (fun U:Config n=>rawConnector432 G U a e j):=by
  unfold rawConnector432
  exact ((hFrame e.1 ((G).sampleLeft e j)).mul
    (actualOldRawPathContinuousGen432 _ _).measurable).mul
    (hFrame (advance e.1 e.2) ((G).sampleRight e j)).inv

theorem actualOldNativeRawBondAverageBorel432(e:Link m):
    Measurable (fun U:Config n=>rawBondAverage432 G U a e):=by
  unfold rawBondAverage432 actualAvg
  apply Finset.measurable_sum
  intro j hj
  have hc:Measurable (fun _ : Config n=>rawBondWeight432 G e j):=measurable_const
  have hq:Measurable (fun U : Config n=>qvec (rawConnector432 G U a e j)):=
    actualOldRawQvecContinuous432.measurable.comp (actualOldNativeRawConnectorBorel432 G a hFrame e j)
  exact hc.smul hq

theorem actualOldNativeRawBondOKBorel432(e:Link m):
    MeasurableSet {U:Config n|rawBondOK432 G U a e}:=by
  unfold rawBondOK432
  exact measurableSet_lt
    (measurable_const.sub (actualOldNativeRawBondAverageBorel432 G a hFrame e).norm) measurable_const

theorem actualOldNativeRawSelectedBondBorel432(b:Link m→TagB)(hδ:(G).δQ≤1)(e:Link m):
    Measurable (fun U:Config n=>rawSelectedBond432 G U a b hδ e):=by
  classical
  apply actualOldRawQvecMeasurableEmbedding432.measurable_comp_iff.mp
  let S:={U:Config n|rawBondOK432 G U a e}
  have hS:MeasurableSet S:=actualOldNativeRawBondOKBorel432 G a hFrame e
  let A:=fun U:Config n=>rawBondAverage432 G U a e
  let f:=fun U:Config n=>normalizedVector (A U)
  let g:=fun U:Config n=>qvec (rawConnector432 G U a e (b e))
  have hA:Measurable A:=actualOldNativeRawBondAverageBorel432 G a hFrame e
  have hf:Measurable f:=by unfold f normalizedVector;exact hA.norm.inv.smul hA
  have hg:Measurable g:=actualOldRawQvecContinuous432.measurable.comp
    (actualOldNativeRawConnectorBorel432 G a hFrame e (b e))
  have he:qvec ∘ (fun U:Config n=>rawSelectedBond432 G U a b hδ e)=
      fun U=>if U∈S then f U else g U:=by
    funext U
    by_cases hp:rawBondOK432 G U a e
    · simp [Function.comp_def,rawSelectedBond432,hp,S,f,A,normalizedGroupRead]
    · simp [Function.comp_def,rawSelectedBond432,hp,S,g]
  rw [he]
  exact Measurable.ite hS hf hg

theorem actualOldNativeRawPredictorBorel432(b:Link m→TagB)(hδ:(G).δQ≤1):
    Measurable (fun U:Config n=>rawPredictor432 G U a b hδ):=by
  apply measurable_pi_iff.mpr
  intro e
  exact actualOldNativeRawSelectedBondBorel432 G a hFrame b hδ e

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRawQvecMeasurableEmbedding432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawPredictorBorel432
