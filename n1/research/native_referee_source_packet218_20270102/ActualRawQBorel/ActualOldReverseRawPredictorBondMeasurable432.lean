import ActualOldReverseRawPredictorMinimizerMeasurable432
import OriginalActualPredictorTrueMean851
/-! Actual selected bond and eligibility Borel source.
Compact projection again avoids measurable arbitrary choice
of the normalized physical SU2 quaternion. The actual bond
success predicate forces nonzero norm; no choice of a
numerical value at zero enters a successful branch. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
  ActualNativeCurvatureChord851 ActualNativeSignedRootedPredictor851
  ActualNativeSignedPathStokes948 ActualFrameRowMinimizer851
  ActualNativeQuaternionChord851 ActualRepairClippedField851
  ActualPredictorTrueMean851
open Set MeasureTheory
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

theorem rawQvecInjective432:Function.Injective qvec:=by
  intro u v h
  have hz:chord (u*v⁻¹)=0:=by rw [←relativeChordEuclidean,h,sub_self,norm_zero]
  have hg:=XuGap.ActualRepairClippedField851.chordZero _ hz
  calc
    u=(u*v⁻¹)*v:=by group
    _=v:=by rw [hg,one_mul]

theorem rawQvecContinuous432:Continuous qvec:=by
  unfold qvec
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4=>ℝ)).comp
  apply continuous_pi
  intro i
  have hf:Continuous (fundamental:SU2→Mat2):=by
    unfold fundamental ActualSU2HaarU01.mat
    exact continuous_subtype_val.comp continuous_subtype_val
  have hre:∀a b:Fin 2,Continuous (fun u:SU2=>(fundamental u a b).re):=
    fun a b=>Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp hf))
  have him:∀a b:Fin 2,Continuous (fun u:SU2=>(fundamental u a b).im):=
    fun a b=>Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp hf))
  fin_cases i <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_succ] <;>
    first | exact hre _ _ | exact him _ _

/-- Proof-only extension, never queried at zero by actual
successful bond. -/
def rawNormalizedGroupZero432(z:QSpace):SU2:=by
  classical
  exact if h:z≠0 then normalizedGroup z h else 1

theorem rawNormalizedGroupScale432(z:QSpace)(hz:z≠0):
    ‖z‖ • qvec (normalizedGroup z hz)=z:=by
  rw [normalizedGroupRead,normalizedVector,smul_smul,mul_inv_cancel₀
    (norm_ne_zero_iff.mpr hz),one_smul]

theorem rawNormalizedGroupScaleUnique432(z:QSpace)(hz:z≠0)(u:SU2)
    (hu:‖z‖ • qvec u=z):u=normalizedGroup z hz:=by
  apply rawQvecInjective432
  calc
    qvec u = ‖z‖⁻¹ • (‖z‖ • qvec u) := by rw [smul_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]
    _ = ‖z‖⁻¹ • z := congrArg (fun a:QSpace=>‖z‖⁻¹ • a) hu
    _ = qvec (normalizedGroup z hz) := by rw [normalizedGroupRead,normalizedVector]

local instance : MeasurableSpace QSpace := borel QSpace
local instance : BorelSpace QSpace := ⟨rfl⟩

theorem rawNormalizedGroupMeasurable432:Measurable rawNormalizedGroupZero432:=by
  classical
  apply measurable_of_isClosed
  intro C hc
  let S:={z:QSpace|z≠0}
  let P:=Prod.fst '' ({v:QSpace×SU2|‖v.1‖ • qvec v.2=v.1}∩
    {v:QSpace×SU2|v.2∈C})
  have hp:MeasurableSet P:=by
    apply IsClosed.measurableSet
    apply isClosedMap_fst_of_compactSpace
    exact (isClosed_eq (continuous_fst.norm.smul
      (rawQvecContinuous432.comp continuous_snd)) continuous_fst).inter
      (hc.preimage continuous_snd)
  have hs:MeasurableSet S:=isClosed_singleton.measurableSet.compl
  have he:rawNormalizedGroupZero432 ⁻¹' C=
      (S∩P)∪(Sᶜ∩(fun _ : QSpace=>(1:SU2)) ⁻¹' C):=by
    ext z
    by_cases hz:z≠0
    · have hP:z∈P↔normalizedGroup z hz∈C:=by
        constructor
        · rintro ⟨⟨z',u⟩,⟨hu,hc'⟩,rfl⟩
          rw [←rawNormalizedGroupScaleUnique432 z' hz u hu]
          exact hc'
        · intro hc'
          exact ⟨(z,normalizedGroup z hz),⟨rawNormalizedGroupScale432 z hz,hc'⟩,rfl⟩
      simp [rawNormalizedGroupZero432,hz,S,hP]
    · have hz0:z=0:=not_ne_iff.mp hz
      subst z
      simp [rawNormalizedGroupZero432,S]
  rw [he]
  exact (hs.inter hp).union (hs.compl.inter (measurable_const hc.measurableSet))

variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (hUnique:∀(y:Site m)(U:Config n),rawSiteOK432 G U y→∀f:Patch→SU2,
      (U,f)∈rawMinRelation432 G y→f=rawRootedMin432 G U y)

theorem rawSiteEligibleClosed432(y:Site m)(a:TagA):
    IsClosed {U:Config n|rawSiteEligible432 G U y a}:=by
  unfold rawSiteEligible432
  apply isClosed_le
  · apply continuous_finsetSum;intro e _
    exact rawChordContinuous432.comp
      (((rawAxialContinuous432 G y a (G.edgeStart y e)).mul
        (continuous_apply _)).mul (rawAxialContinuous432 G y a (G.edgeEnd y e)).inv)
  · apply continuous_const.mul
    apply continuous_finsetSum;intro p _
    apply rawChordContinuous432.comp
    unfold plaquetteGroup
    fun_prop

include hUnique in
theorem rawConnectorMeasurable432(a:Site m→TagA)(e:Link m)(b:TagB):
    Measurable (fun U:Config n=>rawConnector432 G U a e b):=by
  unfold rawConnector432
  exact (((rawSelectedFrameMeasurable432 G a e.1 (G.sampleLeft e b) (hUnique e.1)).mul
    ((rawSignedTransportContinuous432 _ _).measurable)).mul
      (rawSelectedFrameMeasurable432 G a (advance e.1 e.2) (G.sampleRight e b)
        (hUnique (advance e.1 e.2))).inv)

include hUnique in
theorem rawBondAverageMeasurable432(a:Site m→TagA)(e:Link m):
    Measurable (fun U:Config n=>rawBondAverage432 G U a e):=by
  unfold rawBondAverage432 actualAvg
  apply Finset.measurable_fun_sum _
  intro b _
  exact (measurable_const : Measurable (fun _ : Config n => rawBondWeight432 G e b)).smul
    (rawQvecContinuous432.measurable.comp (rawConnectorMeasurable432 G hUnique a e b))

include hUnique in
theorem rawBondOKMeasurableSet432(a:Site m→TagA)(e:Link m):
    MeasurableSet {U:Config n|rawBondOK432 G U a e}:=
  measurableSet_lt (measurable_const.sub (rawBondAverageMeasurable432 G hUnique a e).norm)
    measurable_const

include hUnique in
theorem rawSelectedBondMeasurable432(a:Site m→TagA)(b:Link m→TagB)
    (hδ:G.δQ≤1)(e:Link m):
    Measurable (fun U:Config n=>rawSelectedBond432 G U a b hδ e):=by
  classical
  have he:(fun U:Config n=>rawSelectedBond432 G U a b hδ e)=
    Set.piecewise {U:Config n|rawBondOK432 G U a e}
      (fun U=>rawNormalizedGroupZero432 (rawBondAverage432 G U a e))
      (fun U=>rawConnector432 G U a e (b e)):=by
    funext U
    by_cases h:rawBondOK432 G U a e
    · simp [rawSelectedBond432,Set.piecewise,h,rawNormalizedGroupZero432,
        rawBondOKNonzero432 G U a e hδ h]
    · simp [rawSelectedBond432,Set.piecewise,h]
  rw [he]
  exact (rawNormalizedGroupMeasurable432.comp (rawBondAverageMeasurable432 G hUnique a e)).piecewise
    (rawBondOKMeasurableSet432 G hUnique a e) (rawConnectorMeasurable432 G hUnique a e (b e))

include hUnique in
theorem rawPredictorMeasurable432(a:Site m→TagA)(b:Link m→TagB)(hδ:G.δQ≤1):
    Measurable (fun U:Config n=>rawPredictor432 G U a b hδ):=
  measurable_pi_lambda _ (fun e=>rawSelectedBondMeasurable432 G hUnique a b hδ e)

end
end XuGap.ActualOldReverseRawTaggedPredictor432


#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.rawPredictorMeasurable432
