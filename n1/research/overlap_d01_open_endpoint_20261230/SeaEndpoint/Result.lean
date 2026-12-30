import SeaEndpoint.SmoothRows

/-! Choose one coordinate before observing the link field. Every open path starting there and every final colour give the same exact three fractions. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaEndpoint

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

include hs in
theorem all_paths :
    ∃ j : Slot s.reference.geometry.n,
      s.mass * gain s.reference.geometry.n ≤ budget s (readRow s j) ∧
      ∀ {y : Site s.reference.geometry.n} (p : Walk j.1 y) (b : Fin 3), j.1 ≠ y →
        let f := readRow s j
        let g := pairedFamily s (incoming p j.2.1 b)
        let tag := signTag (s:=s) p j.2.2 b
        Continuous f ∧ Continuous g ∧ Controlled s f 1 ∧ Controlled s g 1 ∧
        best s f g (MeasurableSpace.comap Prod.snd inferInstance) = 0 ∧
        ‖value s f g (probe p j.2.2 b)‖ = budget s f / 3 ∧
        best s f g (MeasurableSpace.comap tag inferInstance) = budget s f / 2 ∧
        best s f g (reports p) = budget s f / 2 ∧
        IsGreatest (positive_scores s f g (reports p)) (budget s f / 4) := by
  obtain ⟨⟨x,i,a⟩,hj⟩ := select_coordinate hs
  refine ⟨(x,i,a),hj,fun {y} p b hne => ?_⟩
  have e := tag_joint (s:=s) p a b
  refine ⟨continuous_const,pair_cont p b i,read_control _,paired_control (incoming_control p b i),
    alone hs p a b i hne,probe_price hs p a b i hne,?_,price_half hs p a b i hne le_rfl e⟩
  exact (price_half hs p a b i hne e.comap_le (Measurable.of_comap_le le_rfl)).1

include hs in
theorem continuous_gap :
    ∃ j : Slot s.reference.geometry.n, ∀ (μ : Fin 4) (b : Fin 3),
      let p := Walk.edge j.1 μ
      let f := readRow s j
      let g := pairedFamily s (incoming p j.2.1 b)
      let q := probe (s:=s) p j.2.2 b
      Continuous f ∧ Continuous g ∧ Controlled s f 1 ∧ Controlled s g 1 ∧
      Continuous q ∧ (∀ P, ‖q P‖ ≤ 1) ∧
      best s f g (MeasurableSpace.comap Prod.snd inferInstance) = 0 ∧
      0 < s.mass * gain s.reference.geometry.n / 3 ∧
      s.mass * gain s.reference.geometry.n / 3 ≤ ‖value s f g q‖ := by
  obtain ⟨j,hj,h⟩ := all_paths hs
  refine ⟨j,fun μ b => ?_⟩
  obtain ⟨cf,cg,hf,hg,hz,hp,_⟩ := h (.edge j.1 μ) b (edge_open s.reference.geometry.lower _ _)
  exact ⟨cf,cg,hf,hg,probe_cont _ _ _,probe_unit _ _ _,hz,div_pos (stage_floor hs) (by norm_num),
    (div_le_div_of_nonneg_right hj (by norm_num : (0:ℝ) ≤ 3)).trans_eq hp.symm⟩

#print axioms XuGap.SeaEndpoint.all_paths
#print axioms XuGap.SeaEndpoint.continuous_gap

end XuGap.SeaEndpoint
