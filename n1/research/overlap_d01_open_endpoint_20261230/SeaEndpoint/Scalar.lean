import SeaEndpoint.Ceiling

/-! Real tests of the open transporter read one explicit Haar coefficient of the original ordered word. -/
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
theorem path_read (hne : x ≠ y) {h : SU2 → ℝ} (hm : Measurable h) (hb : ∀ u, |h u| ≤ 1) :
    value s (readRow s (x,i,a)) (pairedFamily s (incoming p i b))
      (fun P => (h (readPath P.1 p) : ℂ)) =
      (↑(∫ u, channel a b u * h u ∂gaugeHaar) : ℂ) * -(budget s (readRow s (x,i,a)) : ℂ) := by
  let φ : Test := fun z => (h z.1 : ℂ)
  have mh : Measurable φ := Complex.continuous_ofReal.measurable.comp (hm.comp measurable_fst)
  have bh (z) : ‖φ z‖ ≤ 1 := by
    rw [show φ z = (h z.1 : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs]
    exact hb _
  change value _ _ _ (φ ∘ jointReport p) = _
  rw [reduce_to_diagonal hs p a b i hne mh bh,← integral_complex_ofReal,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with u
  have e : value s (readRow s (x,i,a)) (pairedFamily s (readRow s (x,i,a))) (hold s φ u) =
      (h u : ℂ) * -(budget s (readRow s (x,i,a)) : ℂ) := by
    rw [show hold s φ u = fun _ => (h u : ℂ) from rfl,value_const hs,
        ← chiral_word hs (read_chiral (x,i,a))]
    rfl
  rw [e,Complex.ofReal_mul,mul_assoc]

include hs in
theorem polynomial_read (hne : x ≠ y) :
    value s (readRow s (x,i,a)) (pairedFamily s (incoming p i b))
      (fun P => (entry p a b P.1 : ℂ)) =
      -(budget s (readRow s (x,i,a)) : ℂ) / 3 := by
  have e := path_read hs p a b i hne (channel_cont a b).measurable (channel_bound a b)
  simp only [← sq,second_channel,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at e
  exact e.trans (by ring)

#print axioms XuGap.SeaEndpoint.path_read
#print axioms XuGap.SeaEndpoint.polynomial_read

end XuGap.SeaEndpoint
