import D4Bridge.PairPosition
import D4Bridge.OrderedSignal

/-! Matching one operator against both regulated readings at fixed positive separation. This is stable under finite complex linear combinations. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {J : JointSpectrum H}
variable {U U' : ℝ → H →L[ℂ] H} {f g : H → H → ℕ → ℂ}

def bufferReading (J : JointSpectrum H) (U : ℝ → H →L[ℂ] H)
    (f : H → H → ℕ → ℂ) : Prop :=
  CoherentSlice J physicalUnit U ∧ ∃ A : H →L[ℂ] H, ∀ u v,
    Tendsto (f u v) atTop (𝓝 ⟪u,A v⟫_ℂ) ∧
    Tendsto (fun n : ℕ => ⟪J.buffer u,U n (J.buffer v)⟫_ℂ) atTop (𝓝 ⟪u,A v⟫_ℂ)

theorem bufferReading.plus (h : bufferReading J U f) (k : bufferReading J U' g) :
    bufferReading J (U+U') (f+g) := by
  obtain ⟨hu,A,ha⟩ := h
  obtain ⟨hv,B,hb⟩ := k
  refine ⟨hu.add hv,A+B,fun u v => ?_⟩
  simpa only [Pi.add_apply,ContinuousLinearMap.add_apply,inner_add_right] using
    And.intro ((ha u v).1.add (hb u v).1) ((ha u v).2.add (hb u v).2)

theorem bufferReading.times (h : bufferReading J U f) (c : ℂ) :
    bufferReading J (c • U) (c • f) := by
  obtain ⟨hu,A,ha⟩ := h
  refine ⟨hu.scale c,c • A,fun u v => ?_⟩
  simpa only [Pi.smul_apply,ContinuousLinearMap.smul_apply,inner_smul_right,smul_eq_mul] using
    And.intro ((tendsto_const_nhds (x := c)).mul (ha u v).1)
      ((tendsto_const_nhds (x := c)).mul (ha u v).2)

theorem bufferReading.minus (h : bufferReading J U f) (k : bufferReading J U' g) :
    bufferReading J (U-U') (f-g) := by
  simpa only [sub_eq_add_neg,neg_one_smul] using h.plus (k.times (-1))

theorem buffer_of_heat (h : CoherentSlice J physicalUnit U) (e : heatsTo J f U) :
    bufferReading J U f := by
  obtain ⟨S,A,hs,hf,hg⟩ := e
  refine ⟨h,A,fun u v => ⟨?_,hg u v⟩⟩
  have hv := (continuous_id (X := H →L[ℂ] H)).clm_apply (continuous_const (y := v))
  exact ((tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) ((hv.tendsto A).comp hs)).congr'
    (Eventually.of_forall fun j => hf j u v)

#print axioms XuGap.NativeSchwartz.bufferReading
#print axioms XuGap.NativeSchwartz.bufferReading.plus
#print axioms XuGap.NativeSchwartz.bufferReading.times
#print axioms XuGap.NativeSchwartz.bufferReading.minus
#print axioms XuGap.NativeSchwartz.buffer_of_heat
end XuGap.NativeSchwartz
