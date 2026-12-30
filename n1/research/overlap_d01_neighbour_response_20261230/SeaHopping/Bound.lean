import SeaHopping.Recorder

/-! No joint bounded test can beat one half of the matched signed price at the same height resolution. Optimizing the matched test separately at each fixed holonomy is an upper bound. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
open SeaEndpoint
variable {x y : Site s.reference.geometry.n} (p : Walk x y) (i l : Fin 4) (a b : Fin 3)
variable {Y : Type*} [MeasurableSpace Y] (R : ℝ → Y)

include hs in
theorem joint_ceiling (hne : x ≠ y) (hR : Measurable R)
    {q : Spectator s} (hq : Measurable[jointBins p R] q) (bq : ∀ P, ‖q P‖ ≤ 1) :
    ‖value s (readRow s (y,i,b)) (pairedFamily s (readRow s (x,l,a))) q‖ ≤
      best s (transport p i a) (pairedFamily s (readRow s (x,l,a))) (bins s R) / 2 := by
  unfold jointBins at hq
  obtain ⟨v,hv,bv,rfl⟩ := bounded_factor hq bq
  let φ : Test := fun z => v (z.1,R z.2)
  have hφ : Measurable φ := hv.comp (measurable_fst.prodMk (hR.comp measurable_snd))
  have bφ : ∀ z, ‖φ z‖ ≤ 1 := fun _ => bv _
  have t := restricted_optimum hs (transport_control p i a)
    (paired_control (read_control (x,l,a))) (bins_le (s:=s) R hR)
  change ‖value _ _ _ (φ ∘ jointReport p)‖ ≤ _
  rw [raw_reduction hs p i l a b hne hφ bφ,div_eq_inv_mul,← one_div,← abs_moment a b,
    firstAbs,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((cont_int (channel_cont a b).abs).mul_const _)
  refine Filter.Eventually.of_forall fun u => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hm : Measurable[bins s R] (hold s φ u) :=
    hv.comp (measurable_const.prodMk (bins_meas R))
  exact t.2 ⟨_,hm,fun _ => bv _,rfl⟩

#print axioms XuGap.SeaHopping.joint_ceiling

end XuGap.SeaHopping
