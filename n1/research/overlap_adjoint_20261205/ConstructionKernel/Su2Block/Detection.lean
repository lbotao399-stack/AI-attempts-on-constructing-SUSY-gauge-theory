import Su2Block.Physical
import Su2Construction.Saturation

/-! Minimum-degree saturation is detectable after the physical block even if the fine gauge field has zero massless vacuum coefficient. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable (r : FixedRegulator)

theorem separated (D E : Density n)
    (h : ∀ V k (f : Fin k → Test (Slot n)), D.read V (blade f) = E.read V (blade f)) :
    D = E := by
  cases D with
  | mk d hd =>
    cases E with
    | mk e he =>
      have hde : d = e := funext fun V => blade_ext (h V)
      subst e
      rfl

theorem saturated_image (U : (fineRegulator r).gaugeConfig)
    (ha : gaugeDensity (fineRegulator r).beta U ≠ 0) :
    ∃ f : Fin (modeCount (fineRegulator r) U) → (fineRegulator r).slots → ℂ,
      seesModes (fineRegulator r) U f ∧
      coefficient (fineRegulator r) masslessTuning
        ⟨modeCount (fineRegulator r) U,fun _ => f⟩ U ≠ 0 ∧
      ∃ (c : (fineRegulator r).gaugeConfig → ℂ)
        (h : finiteTest (fineRegulator r) 1 (insertion (fineRegulator r) c (fun _ => f))),
        Continuous c ∧
        0 < (total (imageDensity r masslessTuning _ h) /
          total (imageVacuum r masslessTuning)).re := by
  let d := fineRegulator r
  obtain ⟨f,hf,hx,c,hc,hpos⟩ := survives_in_the_integral d U ha
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hp := Presentation.word (r:=d) (μ:=1) c (fun _ => f) C (fun i => len (f i))
    hc.measurable measurable_const ((norm_nonneg _).trans (hC U (Set.mem_univ _)))
    (fun _ => len_nonneg _) (fun V _ => hC V (Set.mem_univ V)) (fun _ _ _ => le_rfl)
  have h : finiteTest d 1 (insertion d c (fun _ => f)) := ⟨_,hp⟩
  refine ⟨f,hf,hx,c,h,hc,?_⟩
  let Q : ActualU1FiniteSourceRequest d := ⟨modeCount d U,fun _ => f⟩
  rw [imageDensity,block_total,image_partition]
  change 0 < (total (microscopic d _ _ h) / denominator (n:=d.geometry.n) d.beta masslessTuning).re
  rw [total_source,show testIntegral d masslessTuning (insertion d c (fun _ => f)) Set.univ =
    measured d masslessTuning Q c Set.univ from test_on_word _ Q _ _]
  exact hpos

end XuGap.Su2Construction.Block
end
