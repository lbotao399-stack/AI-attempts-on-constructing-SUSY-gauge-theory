import SeaHopping.Mean

/-! The same link and spin choices work for all nine bare endpoint pairs. Their polynomial, sign and positive-event prices are fixed multiples of one gauge-invariant reading. -/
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

include hs in
theorem raw_table (x : Site s.reference.geometry.n) (μ l : Fin 4) (a b : Fin 3) :
    let p := Walk.edge x μ
    let f := readRow s (advance x μ,otherSpin μ l,b)
    let g := pairedFamily s (readRow s (x,l,a))
    let z := ‖singlet s x μ l‖
    let d := signTag (s:=s) p a b
    best s f g (MeasurableSpace.comap Prod.snd inferInstance) = 0 ∧
    ‖value s f g (SeaEndpoint.probe p a b)‖ = z / 3 ∧
    ‖value s f g d‖ = z / 2 ∧
    ‖value s f g (positiveHalf d)‖ = z / 4 ∧
    best s f g (MeasurableSpace.comap d inferInstance) = z / 2 ∧
    best s f g (pathOnly p) = z / 2 ∧ IsGreatest (positive_scores s f g (pathOnly p)) (z / 4) := by
  dsimp only
  have e := edge_open s.reference.geometry.lower x μ
  have t := pathMeas (s:=s) (.edge x μ) a b
  have m := matched_norm hs x μ l a
  have g := path_exact hs (.edge x μ) (otherSpin μ l) l a b e le_rfl t
  have d := (path_exact hs (.edge x μ) (otherSpin μ l) l a b e t.comap_le
    (Measurable.of_comap_le le_rfl)).1
  rw [m] at g d
  refine ⟨height_alone hs _ _ _ _ e,?_,?_,?_,d,g⟩
  · rw [entry_read hs _ _ _ _ _ e,norm_div,m]
    norm_num
  · rw [sign_reading hs _ _ _ _ _ e,norm_div,m,Complex.norm_two]
  · rw [event_reading hs _ _ _ _ _ e,norm_div,m]
    norm_num

include hs in
theorem coordinate_lower (x : Site s.reference.geometry.n) (μ l : Fin 4) (a b : Fin 3)
    (h : rate s.reference.geometry.n / 8 ≤ -(singlet s x μ l).re) :
    rate s.reference.geometry.n / 24 ≤
      ‖value s (readRow s (advance x μ,otherSpin μ l,b)) (pairedFamily s (readRow s (x,l,a)))
        (SeaEndpoint.probe (.edge x μ) a b)‖ := by
  rw [(raw_table hs x μ l a b).2.1]
  have e := h.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  linarith

#print axioms XuGap.SeaHopping.raw_table
#print axioms XuGap.SeaHopping.coordinate_lower

end XuGap.SeaHopping
