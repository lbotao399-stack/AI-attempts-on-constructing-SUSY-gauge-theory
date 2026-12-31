import PatchGap.Conjugate
import PatchGap.Word

/-! The initial and terminal vertices of a reversed letter are interchanged. Its stored-link variation still belongs at the original positive initial vertex. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualU1GaugeAdmissionU01 Matrix

variable [NeZero n] (g : Site n → SU2) (V : Config n) (z : Coordinate n)

def gauge (e : Link n) := g e.1 * V e * (g (advance e.1 e.2))⁻¹

def start (e : Link n × Bool) := if e.2 then e.1.1 else advance e.1.1 e.1.2
def finish (e : Link n × Bool) := if e.2 then advance e.1.1 e.1.2 else e.1.1

theorem gauge_matrix (e : Link n) :
    fundamental (gauge g V e) = wrap (g e.1) (g (advance e.1 e.2)) (fundamental (V e)) := rfl

theorem gauge_value (e : Link n × Bool) :
    value (gauge g V) e = wrap (g (start e)) (g (finish e)) (value V e) := by
  unfold start finish value
  split
  · exact gauge_matrix g V _
  rw [gauge_matrix,wrap_star]

omit [NeZero n] in
theorem rotate_impulse (e : Link n) :
    ∑ i, rot (g z.1.1) i z.2 • impulse (z.1,i) e =
      wrap (g e.1) (g e.1) (impulse z e) := by
  by_cases h : e = z.1
  · subst e
    simp only [impulse,if_true,wrap,adjoint_expand]
    exact Finset.sum_congr rfl fun _ _ => rfl
  simp [impulse,h,wrap]

omit [NeZero n] in
theorem wrap_neg (g h : SU2) (M : Mat2) : -wrap g h M = wrap g h (-M) := by
  simp [wrap]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.gauge
#print axioms XuGap.PatchGap.start
#print axioms XuGap.PatchGap.finish
#print axioms XuGap.PatchGap.gauge_matrix
#print axioms XuGap.PatchGap.gauge_value
#print axioms XuGap.PatchGap.rotate_impulse
#print axioms XuGap.PatchGap.wrap_neg
