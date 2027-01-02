import NativeTags.Frame

/-! Embed the concrete special unitary group by its four original quaternion coordinates. Both frames in each connector use the same physical site tag tuple. -/
namespace XuGap.NativeTags
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeCurvatureChord851
open ActualFrameRowMinimizer851 ActualPredictorTrueMean851 ActualNativeQuaternionChord851
open ActualNativeSignedPathStokes948 ActualNativeSignedRootedPredictor851
open ActualOldReverseRawTaggedPredictor432 ActualRepairReferenceMeasurable851
variable {n m : ℕ}
variable {Patch Order TagA TagB Box Edge Face : Type} {JN : ℕ}
variable (G : RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable [NeZero n] [Fintype Patch] [Fintype Order] [Nonempty Order]
variable (R : Paired G)
variable [NeZero m] [Fintype TagB] [Fintype Box]
variable (a : Site m → TagA)

open scoped Matrix.Norms.L2Operator

theorem coordinates : MeasurableEmbedding qvec := by
  have c : Continuous qvec := by
    unfold qvec
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
    apply continuous_pi
    intro i
    have h : Continuous fundamental := continuous_subtype_val.comp continuous_subtype_val
    fin_cases i
    · exact Complex.continuous_re.comp (h.matrix_elem 0 0)
    · exact Complex.continuous_im.comp (h.matrix_elem 0 0)
    · exact Complex.continuous_re.comp (h.matrix_elem 0 1)
    · exact Complex.continuous_im.comp (h.matrix_elem 0 1)
  refine (c.isClosedEmbedding ?_).measurableEmbedding
  intro u v e
  have h := relativeChordEuclidean u v
  rw [e,sub_self,norm_zero,AxialCopies.relative,AxialCopies.distance] at h
  exact ActualSU2HaarU01.mat_injective (sub_eq_zero.mp (norm_eq_zero.mp h.symm))

include R in
omit [Fintype TagB] [Fintype Box] in
theorem connector (e : Link m) (t : TagB) :
    Measurable fun U => rawConnector432 G U a e t :=
  ((frame G R a _ _).mul (along _ _).measurable).mul (frame G R a _ _).inv

include R in
theorem average (e : Link m) :
    Measurable fun U => rawBondAverage432 G U a e := by
  unfold rawBondAverage432 actualAvg
  exact Finset.measurable_sum _ fun t _ =>
    (measurable_const (a:=rawBondWeight432 G e t)).smul (coordinates.measurable.comp (connector G R a e t))

include R in
theorem bond_test (e : Link m) : MeasurableSet {U | rawBondOK432 G U a e} :=
  measurableSet_lt (measurable_const.sub (average G R a e).norm) measurable_const

end
end XuGap.NativeTags
#print axioms XuGap.NativeTags.coordinates
#print axioms XuGap.NativeTags.connector
#print axioms XuGap.NativeTags.average
#print axioms XuGap.NativeTags.bond_test
