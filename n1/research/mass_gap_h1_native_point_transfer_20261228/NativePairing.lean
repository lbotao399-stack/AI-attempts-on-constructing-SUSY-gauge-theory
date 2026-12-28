import D4Bridge.SpinRows
import XuGap.ActualSameCoreWard

/-! The four translated relations hold on each original smooth domain.
Only the variation of the first field uses the Ward hypothesis. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}

    {ι L : Type*} [Group L] [TopologicalSpace L]
    (X : ContinuumSector S L ι) (a : ι) (e : ℕ → ℝ)
    (U : Ultrafilter ℕ) (he : ∀ i, 0 < e i) (hu : ∀ i, e i ≤ 1)
    (ha : FifthBound (X.fields.form a))
variable {η : ℝ} {f : SpaceTest} (hf : LocalTest η f)

theorem original_pairs (w : WardLocality X.fields) (x y : Momentum)
    (hx : apart (closedBall x η) (closedBall y η)) (i : ℕ) :
    let p := X.fields.parity a
    let P := physicalPair X a e he hu ha hf
    let L := shiftArray e P.F y i
    let A := shiftArray e P.F x i
    let B := shiftArray e P.G x i
    L * A = actualSameCoreSign p • (A * L) ∧
    L * B = actualSameCoreSign p • (B * L) ∧
    ∀ z : ℂ, Commute (gradedDiff (X.fields.susy.spin z) L p) A ∧
      Commute (gradedDiff (X.fields.susy.spin z) L p) B := by
  let p := X.fields.parity a
  have hO := scaled_apart (he i) hx
  have hl := (physical_rows X a e he hu ha hf w 0 i y).1
  have hr := physical_rows X a e he hu ha hf w 0 i x
  have hsame : actualParitySign p p = actualSameCoreSign p := by
    cases p <;> rfl
  have hop : actualParitySign (!p) p = 1 := by
    cases p <;> rfl
  dsimp only
  refine ⟨?_,?_,fun z => ?_⟩
  · rw [← hsame]
    exact actualLocalLinearRow_pair X.fields hO p p hl hr.1
  · rw [← hsame]
    exact actualLocalLinearRow_pair X.fields hO p p hl hr.2.1
  · have hv := (physical_rows X a e he hu ha hf w z i y).2.2
    have h1 := actualLocalLinearRow_pair X.fields hO (!p) p hv hr.1
    have h2 := actualLocalLinearRow_pair X.fields hO (!p) p hv hr.2.1
    rw [hop,one_smul] at h1 h2
    exact ⟨h1,h2⟩

theorem spin_moves (x : Momentum) (z : ℂ) (v : (actualJointSpectrum U S e (fun i => (he i).le) he).resolution.smooth) :
    (actualNativeSuperalgebra X e he U).spin z ((actualJointSpectrum U S e (fun i => (he i).le) he).translate x v) = (actualJointSpectrum U S e (fun i => (he i).le) he).translate x ((actualNativeSuperalgebra X e he U).spin z v) := by
  have h := (actualNativeD3_contract X U e he).2.2.2
  simp only [Superalgebra.spin,Superalgebra.spinQ,Superalgebra.spinBar,
    LinearMap.add_apply,LinearMap.smul_apply,h.1,h.2.1]
  apply Subtype.ext
  simp only [JointSpectrum.translate,Submodule.coe_add,Submodule.coe_smul_of_tower,
    map_add,map_smul]

theorem grade_moves (x : Momentum) (v : (actualJointSpectrum U S e (fun i => (he i).le) he).resolution.smooth) :
    (actualNativeGrading X e he U).core ((actualJointSpectrum U S e (fun i => (he i).le) he).translate x v) = (actualJointSpectrum U S e (fun i => (he i).le) he).translate x ((actualNativeGrading X e he U).core v) := by
  apply Subtype.ext
  exact DFunLike.congr_fun ((actualNativeD3_contract X U e he).2.2.1 (splitPosition x)).eq v.val

#print axioms XuGap.NativeSchwartz.original_pairs
#print axioms XuGap.NativeSchwartz.spin_moves
#print axioms XuGap.NativeSchwartz.grade_moves
end XuGap.NativeSchwartz
