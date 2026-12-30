import SeaHopping.Readings

/-! For holonomy alone the reference reading is the complete physical word. All intermediate records that see the bit have the same optima. -/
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

def pathOnly : MeasurableSpace (Field s × ℝ) :=
  MeasurableSpace.comap (fun P => readPath P.1 p) inferInstance

theorem pathMeas : Measurable[pathOnly p] (signTag (s:=s) p a b) := by
  have hm : Measurable[pathOnly (s:=s) p] (fun P => readPath P.1 p) :=
    Measurable.of_comap_le le_rfl
  exact Measurable.ite (measurableSet_lt ((channel_cont a b).measurable.comp hm) measurable_const)
    measurable_const measurable_const

include hs in
theorem no_height_record {f w : Family s} {A B : ℝ} (hf : Controlled s f A)
    (hw : Controlled s w B) :
    best s f (pairedFamily s w) (bins s (fun _ => (0:ℝ))) = ‖physical s f w‖ := by
  have h := bins_le (s:=s) (fun _ => (0:ℝ)) measurable_const
  apply le_antisymm _ (already_visible hs hf (paired_control hw) h)
  obtain ⟨q,hq,bq,e⟩ := (restricted_optimum hs hf (paired_control hw) h).1
  unfold bins at hq
  obtain ⟨v,_,bv,rfl⟩ := bounded_factor hq bq
  rw [← e]
  change ‖value s f (pairedFamily s w) (fun _ => v 0)‖ ≤ _
  rw [value_const hs,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (bv _)

include hs in
theorem path_exact (hne : x ≠ y)
    {m : MeasurableSpace (Field s × ℝ)}
    (hu : m ≤ pathOnly p) (ht : Measurable[m] (signTag p a b)) :
    let f := readRow s (y,i,b)
    let g := pairedFamily s (readRow s (x,l,a))
    let L := ‖physical s (transport p i a) (readRow s (x,l,a))‖
    best s f g m = L / 2 ∧ IsGreatest (positive_scores s f g m) (L / 4) := by
  dsimp only
  have hm : Measurable[jointBins p (fun _ => (0:ℝ))]
      (fun P : Field s × ℝ => (readPath P.1 p,(0:ℝ))) := Measurable.of_comap_le le_rfl
  have h := half_at_resolution hs p i l a b (fun _ => (0:ℝ)) hne measurable_const
    (m:=m) (measurable_const.comap_le) (hu.trans hm.fst.comap_le) ht
  have hf := read_control (s:=s) (y,i,b)
  have hw := read_control (s:=s) (x,l,a)
  rw [no_height_record hs (transport_control p i a) hw] at h
  refine ⟨h,⟨_,half_meas ht,fun P => event_interval (event p a b P),?_⟩,?_⟩
  · rw [event_reading hs p i l a b hne,norm_div]
    norm_num
  · rintro _ ⟨q,hq,bt,rfl⟩
    have hh : m ≤ full s := hu.trans ((read_cont p).measurable.comp measurable_fst).comap_le
    have t := interval_bound hs hf (paired_control hw) hh hq bt
    change ‖_‖ ≤ (best s (readRow s (y,i,b)) (pairedFamily s (readRow s (x,l,a))) m +
      ‖physical s (readRow s (y,i,b)) (readRow s (x,l,a))‖) / 2 at t
    rw [h,no_tag hs i l a b hne,norm_zero,add_zero] at t
    linarith

#print axioms XuGap.SeaHopping.pathOnly
#print axioms XuGap.SeaHopping.pathMeas
#print axioms XuGap.SeaHopping.no_height_record
#print axioms XuGap.SeaHopping.path_exact

end XuGap.SeaHopping
