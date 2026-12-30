import VacuumTests.HeatEdge
import VacuumTests.Laboratory
import XuGap.ClockMotion

/-! A vector orthogonal to the local words stays orthogonal under all translations and under the original heat buffer. On the smooth domain each local adjoint preserves the same condition. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι}

variable {O : Set Momentum}

theorem silent_translations (ho : IsOpen O) {u : H} (hu : silent Z.fields O u) (x : Momentum) :
    silent Z.fields O (J.move x u) := by
  intro w
  rw [J.move_inner]
  apply translation_unique J _ _ (x := 0)
  filter_upwards [moving_word Z ho w] with y hy
  obtain ⟨v,hv⟩ := hy
  change ⟪u,(J.translate y (word Z.fields O w) : H)⟫_ℂ = 0
  rw [hv]
  exact hu v

theorem silent_buffer (ho : IsOpen O) {u : H} (hu : silent Z.fields O u) :
    silent Z.fields O (J.buffer u) := by
  intro w
  apply buffer_test
  filter_upwards with t
  have h := silent_translations ho hu (-(t • axis 0)) w
  rwa [J.move_inner,neg_neg] at h

omit [CompleteSpace H] in
theorem buffer_faithful (S : JointSpectrum H) {u : H} (h : S.buffer u = 0) : u = 0 := by
  refine tendsto_nhds_unique (S.cut_tendsto u) (tendsto_const_nhds.congr' ?_)
  filter_upwards with n
  have hcomm : Commute S.buffer (S.read (undoBuffer n)) :=
    S.borel_commute bufferSymbol_bounded (undoBuffer_bounded _)
  rw [← S.buffer_undo,hcomm.eq,
    ContinuousLinearMap.mul_apply,h,map_zero]

theorem silent_back {u : J.resolution.smooth} (hu : silent Z.fields O u)
    (i : ι) (f : SpaceTest) (hf : HasCompactSupport ⇑f) (hs : tsupport f ⊆ O) :
    silent Z.fields O ((Z.fields.smear i f).back u) := by
  intro w
  let A : Z.fields.fields O := ⟨Z.fields.smear i f,i,f,hf,hs,rfl⟩
  exact ((Z.fields.smear i f).reverse.formal u (word Z.fields O w)).trans (hu (A :: w))

#print axioms XuGap.VacuumTests.silent_translations
#print axioms XuGap.VacuumTests.silent_buffer
#print axioms XuGap.VacuumTests.buffer_faithful
#print axioms XuGap.VacuumTests.silent_back

end XuGap.VacuumTests
