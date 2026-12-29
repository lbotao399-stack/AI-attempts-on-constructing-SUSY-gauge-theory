import VisibleModes.VisibleTrace

/-! The dimension event is measured on the bare links. Its
probability is unchanged by any choice of the auxiliary history. -/
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 3000000
set_option maxRecDepth 5200

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {s : ActualU1ResidualStage}
    {ι : Type} [Fintype ι] (Y : VisibleFamily s n Ω ι)

open PositiveHistory

def visible_gauge (s : ActualU1ResidualStage) :=
  sea s.reference (linkMeasure s.reference.geometry.n) id s.mass

theorem visible_pullback (s : ActualU1ResidualStage) (D : SeaDraw s.reference Ω)
    {T : Set s.reference.gaugeConfig} (ht : MeasurableSet T) :
    (sea s.reference D.law D.links s.mass) (D.links ⁻¹' T) = visible_gauge s T := by
  unfold visible_gauge sea
  rw [withDensity_apply _ (D.measurable ht),withDensity_apply _ ht,← D.original]
  have hf : Measurable fun U =>
      ENNReal.ofReal (historyWeight s.reference id s.mass U) :=
    ((mass_weight_continuous s.reference s.mass).measurable.div_const _).ennreal_ofReal
  exact (setLIntegral_map ht hf D.measurable).symm

theorem VisibleFamily.dimension [NeZero n] (hr : 0 < s.rho) (h1 : s.mass < 1)
    (b : ℝ) : Y.hit b ⊆ Y.draw.links ⁻¹' visible_many s b n := by
  intro ω hw
  obtain ⟨_,_,_,_,a⟩ := Y.witness hr h1 b ω hw
  let B : Matrix (Fin 1) s.reference.slots ℂ := 0
  have hB : B.rank + n ≤ n := by simp [B]
  obtain ⟨_,h,_⟩ := a B (Nat.pos_of_ne_zero (NeZero.ne n)) hB
  exact h.trans (Submodule.finrank_mono inf_le_left)

theorem VisibleFamily.bare [NeZero n] (hr : 0 < s.rho) (h1 : s.mass < 1)
    (b : ℝ) :
    Y.seaLaw.real (Y.hit b) ≤ (visible_gauge s).real (visible_many s b n) := by
  letI : IsProbabilityMeasure Y.seaLaw := Y.draw.weighted s.mass (residual_mass_pos s hr)
  have h := measureReal_mono (μ := Y.seaLaw) (Y.dimension hr h1 b)
  unfold Measure.real VisibleFamily.seaLaw at h
  rw [visible_pullback s Y.draw (visible_many_borel s b n)] at h
  exact h

theorem VisibleFamily.change_draw [NeZero n] (hr : 0 < s.rho) (h1 : s.mass < 1)
    (b : ℝ) {Ξ : Type*} [MeasurableSpace Ξ] (D : SeaDraw s.reference Ξ) :
    Y.seaLaw.real (Y.hit b) ≤ (sea s.reference D.law D.links s.mass).real
      (D.links ⁻¹' visible_many s b n) := by
  rw [Measure.real,Measure.real,visible_pullback s D (visible_many_borel s b n)]
  exact Y.bare hr h1 b

#print axioms XuGap.visible_gauge
#print axioms XuGap.visible_pullback
#print axioms XuGap.VisibleFamily.dimension
#print axioms XuGap.VisibleFamily.bare
#print axioms XuGap.VisibleFamily.change_draw
end XuGap
