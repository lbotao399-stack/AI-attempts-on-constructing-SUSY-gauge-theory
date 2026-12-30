import SeaEndpoint.Scalar

/-! The path sign achieves the absolute first moment. A single yes or no event reads exactly half as much. -/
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

def side (u : SU2) : ℝ := if channel a b u < 0 then -1 else 1

theorem side_meas : Measurable (side a b) :=
  Measurable.ite (measurableSet_lt (channel_cont a b).measurable measurable_const)
    measurable_const measurable_const

theorem side_bound (u : SU2) : |side a b u| ≤ 1 := by unfold side; split <;> simp

theorem side_eq (u : SU2) : channel a b u * side a b u = |channel a b u| := by
  unfold side
  split
  · rename_i e; simp [abs_of_neg e]
  · rename_i e; simp [abs_of_nonneg (le_of_not_gt e)]

theorem tag_joint : Measurable[reports (s:=s) p] (signTag p a b) := by
  have e : Measurable[reports (s:=s) p] (jointReport (s:=s) p) :=
    Measurable.of_comap_le le_rfl
  exact Measurable.ite (measurableSet_lt ((channel_cont a b).measurable.comp e.fst) measurable_const)
    measurable_const measurable_const

include hs in
theorem sign_read (hne : x ≠ y) :
    value s (readRow s (x,i,a)) (pairedFamily s (incoming p i b)) (signTag p a b) =
      -((firstAbs a b * budget s (readRow s (x,i,a)) : ℝ) : ℂ) := by
  have e := path_read hs p a b i hne (side_meas a b) (side_bound a b)
  simp only [side_eq, mul_neg,← Complex.ofReal_mul] at e
  have he : signTag (s:=s) p a b = fun P => (side a b (readPath P.1 p) : ℂ) := by
    funext P
    simp [signTag,entry,side,channel,apply_ite Complex.ofReal]
  rw [he]
  exact e

include hs in
theorem half_value (hne : x ≠ y) :
    value s (readRow s (x,i,a)) (pairedFamily s (incoming p i b))
      (positiveHalf (signTag p a b)) =
      -((firstAbs a b * budget s (readRow s (x,i,a)) : ℝ) : ℂ) / 2 := by
  have hf := read_control (s:=s) (x,i,a)
  have hc := paired_control (incoming_control (s:=s) p b i)
  have hq := tag_meas (s:=s) p a b
  have hb := fun P => (tag_norm (s:=s) p a b P).le
  rw [eq_div_iff (by norm_num : (2:ℂ) ≠ 0),mul_comm,represent hs hf hc (half_meas hq)
    (event_unit (event p a b)),double_integral le_rfl (direction_int hs hf hc) hq hb,
    ← represent hs hf hc hq hb,sign_read hs p a b i hne,SeaRecords.total hs hf hc]
  change _ + physical s (readRow s (x,i,a)) (incoming p i b) = _
  rw [unmarked hs p a b i hne,add_zero]

#print axioms XuGap.SeaEndpoint.side
#print axioms XuGap.SeaEndpoint.side_meas
#print axioms XuGap.SeaEndpoint.side_bound
#print axioms XuGap.SeaEndpoint.side_eq
#print axioms XuGap.SeaEndpoint.tag_joint
#print axioms XuGap.SeaEndpoint.sign_read
#print axioms XuGap.SeaEndpoint.half_value

end XuGap.SeaEndpoint
