import SeaFloor.Witness

/-! On the same gauge measure, one bit can have strictly positive value while the height record has value zero. No field-dependent choice of coordinate is needed. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFloor

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

include hs in
theorem edge_gap :
    ∃ j : Slot s.reference.geometry.n, ∀ (μ : Fin 4) (b : Fin 3),
      let p := Walk.edge j.1 μ
      let f := readRow s j
      let g := witnessed s j p b
      let tag := signTag (s:=s) p j.2.2 b
      Controlled s f 1 ∧ Controlled s g 1 ∧
      best s f g (MeasurableSpace.comap Prod.snd inferInstance) = 0 ∧
      s.mass * gain s.reference.geometry.n ≤ best s f g (MeasurableSpace.comap tag inferInstance) ∧
      s.mass * gain s.reference.geometry.n / 2 ≤ ‖value s f g (positiveHalf tag)‖ := by
  obtain ⟨j,hj,hw⟩ := one_slot hs
  refine ⟨j,fun μ b => ?_⟩
  dsimp only
  have ne := edge_open s.reference.geometry.lower j.1 μ
  have e := hw (.edge j.1 μ) b ne
  refine ⟨read_control j, witness_control _ _ _,e.1,hj.trans_eq e.2.1.symm,?_⟩
  have hb := (stage_floor hs).le.trans hj
  rw [witnessed,event_exact hs _ _ _ ne (read_control j) (unit_root j) (read_chiral j),
    norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg hb,Complex.norm_two]
  exact div_le_div_of_nonneg_right hj (by norm_num)

include hs in
theorem no_height_domination (C : ℝ) :
    ∃ f g : Family s, Controlled s f 1 ∧ Controlled s g 1 ∧
      ∃ tag : Field s × ℝ → ℂ, Measurable tag ∧ (∀ v, tag v = 1 ∨ tag v = -1) ∧
        C * best s f g (MeasurableSpace.comap Prod.snd inferInstance) <
          best s f g (MeasurableSpace.comap tag inferInstance) := by
  obtain ⟨j,hj⟩ := edge_gap hs
  obtain ⟨hf,hg,h0,hb,_⟩ := hj 0 0
  refine ⟨_,_,hf,hg,signTag (s:=s) (.edge j.1 0) j.2.2 0,tag_meas _ _ _,fun v => ?_,?_⟩
  · exact (tag_range _ _ _ v).symm
  · rw [h0,mul_zero]
    exact (stage_floor hs).trans_le hb

#print axioms XuGap.SeaFloor.edge_gap
#print axioms XuGap.SeaFloor.no_height_domination

end XuGap.SeaFloor
