import SeaFilter.Exact

/-! All height bins, including the constant record, have the same optimum for the matched neighbouring spin. -/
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

variable {Y : Type*} [MeasurableSpace Y] (R : ℝ → Y)

include hs

theorem matched_limit {v : ℝ → ℂ} (hv : Measurable v) (bv : ∀ c, ‖v c‖ ≤ 1) :
    ‖hit s x i l a v‖ ≤ amplitude s := by
  rw [hit_norm hs x i l a hv bv]
  exact contract hs hv bv

theorem matched_best (hr : Measurable R) :
    best s (transport (.edge x i) (otherSpin i l) a) (mateAt s x l a)
      (SeaHopping.bins s R) = amplitude s := by
  have opt := restricted_optimum hs (transport_control (.edge x i) (otherSpin i l) a)
    (paired_control (read_control (x,l,a))) (bins_le (s:=s) R hr)
  apply le_antisymm
  · obtain ⟨q,hq,bq,t⟩ := opt.1
    unfold SeaHopping.bins at hq
    obtain ⟨v,hv,bv,rfl⟩ := bounded_factor hq bq
    rw [mateAt,← t]
    change ‖hit s x i l a (fun c => v (R c))‖ ≤ amplitude s
    exact matched_limit hs x i l a (v:=fun c => v (R c)) (hv.comp hr) (fun c => bv (R c))
  · refine opt.2 ⟨fun _ => 1,measurable_const,fun _ => by simp,?_⟩
    change ‖hit s x i l a (fun _ => 1)‖ = _
    rw [hit_norm hs x i l a measurable_const (fun _ => by simp),unfiltered hs,
      Complex.norm_real,Real.norm_of_nonneg (amplitude_pos hs).le]

theorem bit_in_window {W : Set ℝ} (hW : MeasurableSet W) :
    coefficient (s:=s) x i l *
      value s (outgoing s x i l b) (mateAt s x l a)
        (fun P => signTag (.edge x i) a b P * select W P.2) =
      -(weightOf s W : ℂ) / 2 := by
  rw [outgoing,mateAt,bit_product hs (.edge x i) (otherSpin i l) l a b
    (edge_open s.reference.geometry.lower x i) (select_meas hW) (select_bdd W),
    ← mul_div_assoc,← event_real hs hW,
    ← common_hit hs (select_meas hW) (select_bdd W) x i l a,neg_neg]
  rfl

theorem middle_read :
    retained s.reference.geometry.n / 16 ≤
      ‖value s (outgoing s x i l b) (mateAt s x l a)
        (fun P => signTag (.edge x i) a b P * select middle P.2)‖ := by
  have e := congrArg norm (bit_in_window hs x i l a b middle_meas)
  rw [norm_mul,coefficient_unit,one_mul,norm_div,norm_neg,Complex.norm_real,
    Real.norm_of_nonneg (interior_pos hs).le,Complex.norm_two] at e
  linarith only [e,interior_floor hs]

#print axioms XuGap.SeaFilter.matched_limit
#print axioms XuGap.SeaFilter.matched_best
#print axioms XuGap.SeaFilter.bit_in_window
#print axioms XuGap.SeaFilter.middle_read

end XuGap.SeaFilter
