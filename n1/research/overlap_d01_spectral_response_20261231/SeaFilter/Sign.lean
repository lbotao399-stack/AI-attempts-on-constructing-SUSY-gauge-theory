import SeaFilter.Exact

/-! Any record carrying the sign and no more than the path and the entire height gives exactly the same optima. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFilter

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
open SeaEndpoint
variable (x : Site s.reference.geometry.n) (i l : Fin 4) (a b : Fin 3)

variable {d : MeasurableSpace (Field s × ℝ)}
include hs

theorem sign_in_record (hd : d ≤ reports (.edge x i))
    (ht : Measurable[d] (signTag (.edge x i) a b)) :
    best s (outgoing s x i l b) (mateAt s x l a) d = amplitude s / 2 ∧
    IsGreatest (positive_scores s (outgoing s x i l b) (mateAt s x l a) d)
      (amplitude s / 4) := by
  have hf := read_control (s:=s) (advance x i,otherSpin i l,b)
  have hw := paired_control (read_control (s:=s) (x,l,a))
  have hh := hd.trans (reports_le (.edge x i))
  have full_price := (sign_suffices hs x i l a b le_rfl (polarity_meas a b)).1
  have comp : best s (outgoing s x i l b) (mateAt s x l a) d ≤ amplitude s / 2 :=
    (best_mono hs hf hw (reports_le (.edge x i)) hd).trans_eq full_price
  have price := raw_table hs x i l a b
  dsimp only at price
  rw [negative_real hs,norm_neg,Complex.norm_real,Real.norm_of_nonneg (amplitude_pos hs).le] at price
  have eq := le_antisymm comp ((restricted_optimum hs hf hw hh).2
    ⟨_,ht,fun P => (tag_norm _ _ _ P).le, price.2.2.1⟩)
  refine ⟨eq,⟨_,half_meas ht,fun P => event_interval (event (.edge x i) a b P),
    price.2.2.2.1⟩,?_⟩
  rintro _ ⟨q,hq,bq,rfl⟩
  have t := interval_bound hs hf hw hh hq bq
  change ‖_‖ ≤ (best s (outgoing s x i l b) (mateAt s x l a) d +
    ‖physical s (outgoing s x i l b) (readRow s (x,l,a))‖) / 2 at t
  rw [eq,outgoing,no_tag hs _ _ _ _ (edge_open s.reference.geometry.lower x i),norm_zero,
    add_zero,show amplitude s / 2 / 2 = amplitude s / 4 by ring] at t
  exact t

#print axioms XuGap.SeaFilter.sign_in_record

end XuGap.SeaFilter
