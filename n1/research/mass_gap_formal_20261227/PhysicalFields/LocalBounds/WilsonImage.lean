import LocalBounds.CutReadings
/-! Continuous linear maps act on an actual Wilson expansion,
including its measurable and integrable remainder. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]

def Compose.wilsonImage (L : E →L[ℂ] G) (W : WilsonWord E) : WilsonWord G where
  n := W.n
  c := W.c
  O i := L (W.O i)
  R t := L (W.R t)
  local_c := W.local_c
  local_R t ht := ⟨L.integrable_comp (W.local_R t ht).1,L.integrable_comp (W.local_R t ht).2⟩
  measurable := L.continuous.comp_aestronglyMeasurable W.measurable
  decay := by
    obtain ⟨C,δ,hδ,h⟩ := W.decay
    refine ⟨‖L‖ * C,δ,hδ,?_⟩
    filter_upwards [h] with t ht
    rw [mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg L))

theorem Compose.wilson_image (L : E →L[ℂ] G) (W : WilsonWord E) (t : ℝ) :
    (wilsonImage L W).field t = L (W.field t) := by
  simp only [WilsonWord.field,wilsonImage,map_add,map_sum,map_smul]

theorem Compose.wilson_image_integral [NormedSpace ℝ E] [CompleteSpace E]
    [NormedSpace ℝ G] [CompleteSpace G] (L : E →L[ℂ] G) (W : WilsonWord E) (fp : FinitePart) :
    (wilsonImage L W).integrated fp = L (W.integrated fp) :=
  (W.integral_map fp L (wilsonImage L W) (fun t _ => (wilson_image L W t).symm)).symm

#print axioms XuGap.Compose.wilson_image
#print axioms XuGap.Compose.wilson_image_integral
end XuGap
