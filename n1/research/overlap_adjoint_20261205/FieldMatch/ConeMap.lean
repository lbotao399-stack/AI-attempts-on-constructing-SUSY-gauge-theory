import EquatorFields

/-! # Angular control from dilated balls at a spacelike point -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


open Metric
open scoped ENNReal

variable {w u : Momentum} {s : ℝ}

/-- Volume on the same four-ball used to define the law of directions. -/
def cone_law : Measure Momentum :=
  (volume (ball (0:Momentum) 1))⁻¹ • volume.restrict (ball 0 1)

def cone_point (w : Momentum) (s : ℝ) (u : Momentum) :=
  (1-s) • w + s • u

def cone_direction (w : Momentum) (s : ℝ) (u : Momentum) :=
  radial (cone_point w s u)

theorem cone_joint (w : Momentum) :
    Measurable (fun x : ℝ × Momentum => cone_direction w x.1 x.2) :=
  radial_measurable.comp (show Continuous (fun x : ℝ × Momentum => cone_point w x.1 x.2) by
    unfold cone_point
    fun_prop).measurable

theorem cone_measurable (w : Momentum) (s : ℝ) : Measurable (cone_direction w s) :=
  radial_measurable.comp (show Continuous (cone_point w s) by
    unfold cone_point
    fun_prop).measurable

theorem cone_inside (hw : ‖w‖ = 1) (hs : s ∈ Ioc (0:ℝ) 1) :
    MapsTo (cone_point w s) (ball (0:Momentum) 1) (ball 0 1) := by
  intro u hu
  rw [mem_ball,dist_zero_right] at hu ⊢
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hs.2),Real.norm_of_nonneg hs.1.le,hw]
  nlinarith [mul_lt_mul_of_pos_left hu hs.1]

theorem cone_map (hw : ‖w‖ = 1) (hs : s ∈ Ioc (0:ℝ) 1) :
    cone_law.map (cone_direction w s) ≤ ENNReal.ofReal ((s^4)⁻¹) • direction_law := by
  have mv : Measurable (cone_point w s) := by
    unfold cone_point
    fun_prop
  have h : ∀ U : Set Momentum, volume (cone_point w s ⁻¹' U) =
      ENNReal.ofReal ((s^4)⁻¹) * volume U := by
    intro U
    change volume ((fun x : Momentum => s • x) ⁻¹' ((fun x => (1-s) • w + x) ⁻¹' U)) = _
    rw [volume.addHaar_preimage_smul hs.1.ne',measure_preimage_add]
    have dim : Module.finrank ℝ Momentum = 4 := by simp [Momentum]
    rw [dim,abs_of_pos (inv_pos.mpr (pow_pos hs.1 _))]
  change cone_law.map (radial ∘ cone_point w s) ≤ _ • cone_law.map radial
  rw [← Measure.map_map radial_measurable mv,← Measure.map_smul]
  apply Measure.map_mono _ radial_measurable
  apply Measure.le_iff.mpr
  intro U hU
  rw [Measure.map_apply mv hU,cone_law,Measure.smul_apply,Measure.smul_apply,
    Measure.smul_apply,Measure.restrict_apply (mv hU),Measure.restrict_apply hU]
  simp only [smul_eq_mul]
  rw [mul_left_comm (ENNReal.ofReal _),← h]
  gcongr
  exact fun x hx => ⟨hx.1,cone_inside hw hs hx.2⟩

#print axioms XuGap.EnergyUnits.cone_joint
#print axioms XuGap.EnergyUnits.cone_measurable
#print axioms XuGap.EnergyUnits.cone_inside
#print axioms XuGap.EnergyUnits.cone_map

end EnergyUnits
end XuGap
