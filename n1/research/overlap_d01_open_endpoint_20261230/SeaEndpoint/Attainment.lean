import SeaEndpoint.Tag

/-! The path sign and its positive event are optimal even if the record is enlarged as far as the joint report. -/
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
variable {f w v : Family s}
variable {A B C : ℝ}
variable {x y : Site s.reference.geometry.n} (p : Walk x y) (a b : Fin 3)
variable (i : Fin 4)

include hs in
theorem optimal_between (hne : x ≠ y) {m : MeasurableSpace (Field s × ℝ)}
    (hm : m ≤ reports p) (hk : Measurable[m] (signTag p a b)) :
    let f := readRow s (x,i,a)
    let g := pairedFamily s (incoming p i b)
    best s f g m = firstAbs a b * budget s f ∧
    IsGreatest (positive_scores s f g m) (firstAbs a b * budget s f / 2) := by
  dsimp only
  have hf := read_control (s:=s) (x,i,a)
  have hw := paired_control (incoming_control (s:=s) p b i)
  have hfull := hm.trans (reports_le p)
  have hh := restricted_optimum hs hf hw hfull
  have hn := mul_nonneg (first_nonneg a b)
    ((tv_pos hs (readRow s (x,i,a)) _).trans_eq (partner_tv hs (read_chiral (x,i,a))))
  have e : best s (readRow s (x,i,a)) (pairedFamily s (incoming p i b)) m =
      firstAbs a b * budget s (readRow s (x,i,a)) := by
    apply le_antisymm
    · obtain ⟨q,hq,hb,hv⟩ := hh.1
      rw [← hv]
      exact ceiling hs p a b i hne (hq.mono hm le_rfl) hb
    · exact hh.2 ⟨_,hk,fun P => (tag_norm p a b P).le,by
        rw [sign_read hs p a b i hne,norm_neg,Complex.norm_real,Real.norm_of_nonneg hn]⟩
  refine ⟨e,⟨_,half_meas hk,fun P => event_interval (event p a b P),?_⟩,?_⟩
  · rw [half_value hs p a b i hne,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg hn,
      Complex.norm_two]
  · rintro _ ⟨q,hq,bt,rfl⟩
    have t := interval_bound hs hf hw hfull hq bt
    change ‖_‖ ≤ (best s (readRow s (x,i,a)) (pairedFamily s (incoming p i b)) m +
      ‖physical s (readRow s (x,i,a)) (incoming p i b)‖) / 2 at t
    rwa [e,unmarked hs p a b i hne,norm_zero,add_zero] at t

#print axioms XuGap.SeaEndpoint.optimal_between

end XuGap.SeaEndpoint
