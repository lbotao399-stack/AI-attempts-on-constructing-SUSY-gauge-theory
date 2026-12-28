import XuGap.MatrixLink
import XuGap.TupleSite

/-!
# Identify the entire configuration space and the product measure

This is the same probability law before insertion of face factors.
The integral formula applies even when the test is not continuous.
-/

noncomputable section
open MeasureTheory
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n : ℕ} [NeZero n]

def tupleConfig (n : ℕ) [NeZero n] : BoxGauge n →ₙ* Config n where
  toFun U e := matrixLink (U (tupleLink n e))
  map_mul' U V := funext fun e => map_mul matrixLink (U (tupleLink n e)) (V (tupleLink n e))

theorem tupleConfig_apply (U : BoxGauge n) (x : Site n) (i : Fin 4) :
    tupleConfig n U (x,i) = matrixLink (U (tupleSite n x,i)) := rfl

theorem tupleConfig_continuous (n : ℕ) [NeZero n] : Continuous (tupleConfig n) :=
  continuous_pi fun e => matrixLink_continuous.comp (continuous_apply (tupleLink n e))

theorem tupleConfig_bijective (n : ℕ) [NeZero n] : Function.Bijective (tupleConfig n) := by
  constructor
  · intro U V h
    funext e
    obtain ⟨a,rfl⟩ := (tupleLink n).surjective e
    exact matrixLink_bijective.1 (congrFun h a)
  · intro U
    choose V hv using fun e => matrixLink_bijective.2 (U e)
    refine ⟨fun e => V ((tupleLink n).symm e),?_⟩
    funext e
    change matrixLink (V ((tupleLink n).symm (tupleLink n e))) = U e
    rw [Equiv.symm_apply_apply,hv]

theorem tupleConfig_embedding (n : ℕ) [NeZero n] : MeasurableEmbedding (tupleConfig n) :=
  ((tupleConfig_continuous n).isClosedEmbedding (tupleConfig_bijective n).1).measurableEmbedding

theorem tupleConfig_haar (n : ℕ) [NeZero n] :
    MeasurePreserving (tupleConfig n) (boxHaar n) (linkMeasure n) := by
  have hf := (tupleConfig_continuous n).measurable
  haveI : IsProbabilityMeasure (linkMeasure n) := by
    unfold linkMeasure gaugeHaar
    infer_instance
  haveI : (linkMeasure n).IsMulLeftInvariant := by
    unfold linkMeasure gaugeHaar
    infer_instance
  haveI : IsProbabilityMeasure ((boxHaar n).map (tupleConfig n)) :=
    isProbabilityMeasure_map hf.aemeasurable
  haveI : ((boxHaar n).map (tupleConfig n)).IsMulLeftInvariant :=
    isMulLeftInvariant_map (tupleConfig n) hf (tupleConfig_bijective n).2
  let K : TopologicalSpace.PositiveCompacts (Config n) :=
    ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  have h (μ : Measure (Config n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
      μ = Measure.haarMeasure K := by
    rw [Measure.haarMeasure_unique μ K]
    change μ Set.univ • Measure.haarMeasure K = _
    rw [measure_univ,one_smul]
  exact ⟨hf,(h _).trans (h _).symm⟩

theorem tupleConfig_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Config n → E) :
    (∫ U, f (tupleConfig n U) ∂boxHaar n) = ∫ U, f U ∂linkMeasure n :=
  (tupleConfig_haar n).integral_comp (tupleConfig_embedding n) _

end XuGap

#print axioms XuGap.tupleConfig_apply
#print axioms XuGap.tupleConfig_continuous
#print axioms XuGap.tupleConfig_bijective
#print axioms XuGap.tupleConfig_embedding
#print axioms XuGap.tupleConfig_haar
#print axioms XuGap.tupleConfig_integral
