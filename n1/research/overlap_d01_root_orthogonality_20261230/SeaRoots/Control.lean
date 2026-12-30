import SeaRoots.Pair
import SeaRows.Reading

/-! A mixed reading with the actual fields. A uniform-in-field estimate at each positive mass will give continuity through the zero-weight boundary. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {n : ℕ} [NeZero n]

open ActualU2GWAlgebra ActualU2GaugeMass ActualD01NativeInverse ActualD01SpectralProjection

def partnerRow (w : Row n) := charge *ᵥ star w

theorem as_line (A : Op n) (f w : Row n) :
    pairing A f w = line A f (partnerRow w) := by
  have id : (-charge : Op n) * charge = 1 := by rw [neg_mul,charge_square,neg_neg]
  rw [line,partnerRow,Matrix.mulVec_mulVec,mul_assoc,id,mul_one]
  rfl

omit [NeZero n] in
theorem pair_inner (A : Op n) (f w : Row n) :
    pairing A f w = ⟪dual f, act A (dual w)⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change _ = (A *ᵥ star w) ⬝ᵥ star (star f)
  rw [star_star,dotProduct_comm]
  rfl

theorem pair_bound {β m : ℝ} {U : Config n} (h : Active β U m) (f w : Row n) :
    ‖pairing (center U m) f w‖ ≤ ‖col f‖ * ‖col w‖ / m := by
  rw [pair_inner,← adj_left]
  apply (norm_inner_le_norm _ _).trans
  rw [le_div_iff₀' h.2.1,← mul_assoc,dual_norm,← dual_norm f]
  exact mul_le_mul_of_nonneg_right (center_row_bound h _) (norm_nonneg _)

theorem pair_at {β m : ℝ} {U : Config n} (h : Active β U m)
    {f w : Config n → Row n} (hf : ContinuousAt f U) (hw : ContinuousAt w U) :
    ContinuousAt (fun V => pairing (center V m) (f V) (w V)) U := by
  have hm : ContinuousAt (fun V => partnerRow (w V)) U := by
    simp only [partnerRow,Matrix.mulVec,dotProduct]
    fun_prop
  simp only [as_line]
  exact line_at (center_at h) hf hm

#print axioms XuGap.SeaRoots.partnerRow
#print axioms XuGap.SeaRoots.as_line
#print axioms XuGap.SeaRoots.pair_inner
#print axioms XuGap.SeaRoots.pair_bound
#print axioms XuGap.SeaRoots.pair_at

end XuGap.SeaRoots
