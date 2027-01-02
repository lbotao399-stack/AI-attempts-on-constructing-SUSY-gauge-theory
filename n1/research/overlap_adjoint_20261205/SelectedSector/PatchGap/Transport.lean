import PatchGap.Physical

/-! A fixed gauge sends each rooted competitor to a rooted competitor by the group elements at its root and at the sample. It preserves both optimization problems. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

open ActualNativeSignedRootedPredictor851 ActualNativeGeneratedFlatGap851
variable {S J : Type} [Fintype S] [Fintype J]
variable {T K I : Type} [Fintype T] [Fintype K] [Fintype I]
variable (p : Predictor n S T J K I) (V : Config n) (z : Coordinate n)
open Filter Topology
open ActualU1GaugeAdmissionU01

def transport (a b h : SU2) := a*h*b⁻¹

theorem transport_back (a b h : SU2) : transport a b (transport a⁻¹ b⁻¹ h) = h := by
  simp [transport,← mul_assoc]

theorem transport_one (a : SU2) : transport a a 1 = 1 := by simp [transport]

theorem transport_matrix (a b h : SU2) :
    fundamental (transport a b h) = wrap a b (fundamental h) := rfl

theorem sandwich (a b x y h k : SU2) (M : Mat2) :
    wrap (transport a x h) (transport b y k) (wrap x y M) = wrap a b (wrap h k M) := by
  change (wrap a x (fundamental h)) * wrap x y M * star (wrap b y (fundamental k)) = _
  rw [wrap_star,wrap_mul,wrap_mul]
  rfl

theorem loss_move (a b q : SU2) (M : Mat2) :
    loss (wrap a b M) (transport a b q) = loss M q := by
  rw [loss,transport_matrix,wrap_star,wrap_mul,scalar_frame]
  rfl

theorem transport_bij (a b : SU2) : Function.Bijective (transport a b) := by
  constructor
  · exact fun _ _ h => mul_left_cancel (mul_right_cancel h)
  exact fun y => ⟨_,transport_back a b y⟩

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.transport
#print axioms XuGap.PatchGap.transport_back
#print axioms XuGap.PatchGap.transport_one
#print axioms XuGap.PatchGap.transport_matrix
#print axioms XuGap.PatchGap.sandwich
#print axioms XuGap.PatchGap.loss_move
#print axioms XuGap.PatchGap.transport_bij
