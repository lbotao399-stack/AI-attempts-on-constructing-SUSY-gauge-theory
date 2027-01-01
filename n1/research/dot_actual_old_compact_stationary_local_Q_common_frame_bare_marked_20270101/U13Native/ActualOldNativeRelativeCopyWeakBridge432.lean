import ActualOldNativePathWeakAdjoint432
import ActualOldLocalGaugeStoredTransportCore432
import ActualOldNativeWeakCutSupport432

/-! Bridge from the actual Eq(10.6) relative-copy chord to the
same proof-only cell-constant local frame. This is an exact
physical endpoint-gauge identity, not a claim of relative
smallness for an arbitrary raw field. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open scoped Matrix Matrix.Norms.L2Operator

theorem actualOldNativeRelativeChordEndpointGauge432(g h u v:SU2):
    actualOldNativeRelativeChord432 (g*u*h⁻¹) (g*v*h⁻¹)=actualOldNativeRelativeChord432 u v:=by
  unfold actualOldNativeRelativeChord432
  have he:(g*u*h⁻¹)*(g*v*h⁻¹)⁻¹=g*(u*v⁻¹)*g⁻¹:=by group
  rw [he]
  unfold chord traceReal
  rw [fund_mul,fund_mul,Matrix.trace_mul_comm]
  have hq:fundamental g⁻¹*(fundamental g*fundamental (u*v⁻¹))=fundamental (u*v⁻¹):=by
    rw [←Matrix.mul_assoc,←fund_mul,inv_mul_cancel,fund_one,Matrix.one_mul]
  rw [hq]

theorem actualOldNativeChordTriangleRelativeCopy432(u v:SU2):
    chord u≤actualOldNativeRelativeChord432 u v+chord v:=by
  calc
    chord u=actualOldNativeRelativeChord432 u 1:=by simp [actualOldNativeRelativeChord432]
    _≤actualOldNativeRelativeChord432 u v+actualOldNativeRelativeChord432 v 1:=by
      rw [actualOldNativeRelativeChordNorm432,actualOldNativeRelativeChordNorm432,
        actualOldNativeRelativeChordNorm432]
      have he:fundamental u-fundamental 1=(fundamental u-fundamental v)+(fundamental v-fundamental 1):=by abel
      rw [he]
      exact norm_add_le _ _
    _=_:=by simp [actualOldNativeRelativeChord432]

theorem actualOldNativeRawWeakFromRelativeCopy432 {n:ℕ}[NeZero n](g:XuGap.ActualFiniteSU2OverlapU01.Site n→SU2)
    (U Ubar:Config n)(e:Link n)(Δ δcopy:ℝ)
    (hRel:actualOldNativeRelativeChord432 (U e) (Ubar e)≤Δ)
    (hCopy:chord (actualOldLocalGaugeField432 g Ubar e)≤δcopy):
    chord (actualOldLocalGaugeField432 g U e)≤Δ+δcopy:=by
  apply (actualOldNativeChordTriangleRelativeCopy432 _ _).trans
  apply add_le_add _ hCopy
  unfold actualOldLocalGaugeField432
  rw [actualOldNativeRelativeChordEndpointGauge432]
  exact hRel

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
theorem actualOldNativeFineBallRawWeakFromRelativeCopy432(step:ActualOrdinaryHistoryStep)
    (g:XuGap.ActualFiniteSU2OverlapU01.Site N.val→SU2)(U Ubar:Config N.val)(q:NativeSite M.val)(D:ℕ)(Δ δcopy δ:ℝ)
    (hδ:Δ+δcopy≤δ)
    (hRel:∀e∈actualOldFineParentWeakSet432 (N:=N) step.L q D,
      actualOldNativeRelativeChord432 (U e) (Ubar e)≤Δ)
    (hCopy:∀e∈actualOldFineParentWeakSet432 (N:=N) step.L q D,
      chord (actualOldLocalGaugeField432 g Ubar e)≤δcopy):
    ∀e∈actualOldFineParentWeakSet432 (N:=N) step.L q D,
      chord (actualOldLocalGaugeField432 g U e)≤δ:=by
  intro e he
  exact (actualOldNativeRawWeakFromRelativeCopy432 g U Ubar e Δ δcopy (hRel e he) (hCopy e he)).trans hδ

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRelativeChordEndpointGauge432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFineBallRawWeakFromRelativeCopy432
