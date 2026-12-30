import SeaZero.Limits
import SeaFilter.Result

/-! Transport the common height response to the massless, undivided ordered word. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaZero

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
variable (r : FixedRegulator) (x : Site r.geometry.n) (i l : Fin 4) (a : Fin 3)
  {v : ℝ → ℂ} (hv : Measurable v) (bv : ∀ c, ‖v c‖ ≤ 1)
open SeaEndpoint

theorem hit_stage (j : ℕ) (v : ℝ → ℂ) :
    hit (stage r j) x i l a v =
    value (stage r j) (transport (.edge x i) (otherSpin i l) a)
      (pairedFamily (stage r 0) (readRow (stage r 0) (x,l,a))) (v ∘ Prod.snd) := by
  unfold hit pairedFamily readRow
  rfl

theorem hit_bare (v : ℝ → ℂ) :
    hit (bare r) x i l a v =
    value (bare r) (transport (.edge x i) (otherSpin i l) a)
      (pairedFamily (stage r 0) (readRow (stage r 0) (x,l,a))) (v ∘ Prod.snd) := by
  unfold hit pairedFamily readRow
  rfl

include hv bv

theorem height_read (j : ℕ) :
    (∫ c, v c ∂law (stage r j)) =
      -(coefficient (s:=bare r) x i l * value (stage r j)
        (transport (.edge x i) (otherSpin i l) a)
        (pairedFamily (stage r 0) (readRow (stage r 0) (x,l,a))) (v ∘ Prod.snd)) := by
  rw [← (heights (stage_rho r j) x i l a).2.2.2.2 v hv bv,hit_stage]
  rfl

theorem hit_limit :
    Tendsto (fun j => ∫ c, v c ∂law (stage r j)) atTop
      (𝓝 (-(coefficient (s:=bare r) x i l * hit (bare r) x i l a v))) := by
  have h := value_limit (r:=r)
    (transport_control (.edge x i) (otherSpin i l) a)
    (paired_control (read_control (x,l,a)))
    (hq:=hv.comp measurable_snd) (bq:=fun P => bv P.2)
  simp_rw [height_read r x i l a hv bv,hit_bare]
  exact (h.const_mul (coefficient (s:=bare r) x i l)).neg

theorem hit_formula :
    -(coefficient (s:=bare r) x i l * hit (bare r) x i l a v) =
      ∑ j : Fin (depth r + 1), coordinate r j 0 * ∫ c, v c ∂law (stage r j.val) := by
  have t := score_coordinates (r:=r)
    (transport_control (.edge x i) (otherSpin i l) a)
    (paired_control (read_control (x,l,a)))
    (hq:=hv.comp measurable_snd) (bq:=fun P => bv P.2) 0
  rw [score_bare] at t
  rw [hit_bare,t,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [height_read r x i l a hv bv]
  rw [mul_neg,mul_left_comm]
  rfl

#print axioms XuGap.SeaZero.hit_stage
#print axioms XuGap.SeaZero.hit_bare
#print axioms XuGap.SeaZero.height_read
#print axioms XuGap.SeaZero.hit_limit
#print axioms XuGap.SeaZero.hit_formula

end XuGap.SeaZero
