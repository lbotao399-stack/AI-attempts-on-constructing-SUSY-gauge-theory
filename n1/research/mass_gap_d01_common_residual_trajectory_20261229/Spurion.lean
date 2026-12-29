import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CommonSea
set_option maxHeartbeats 1000000


/-! H = 1-D, S² = 1-A. The order below also handles unequal spin masses. -/
variable {R : Type*} [Ring R]

def changedDirac (H S : R) : R := 1-S*H*S

def centeredToRaw (K S : R) : R := 1+S*K*S

theorem free_contacts_left {H S K : R} (p : (1-H*S*S)*K=H) :
    changedDirac H S * centeredToRaw K S = 1 := by
  unfold changedDirac centeredToRaw
  calc
    _ = 1+S*((1-H*S*S)*K-H)*S := by noncomm_ring
    _ = 1 := by rw [p]; simp

theorem free_contacts_right {H S K : R} (p : K*(1-S*S*H)=H) :
    centeredToRaw K S * changedDirac H S = 1 := by
  unfold changedDirac centeredToRaw
  calc
    _ = 1+S*(K*(1-S*S*H)-H)*S := by noncomm_ring
    _ = 1 := by rw [p]; simp

theorem kernel_difference (H S X : R) :
    changedDirac (H-X) S - changedDirac H S = S*X*S := by
  unfold changedDirac
  noncomm_ring

theorem right_mass {H S A : R} (p : S*S=1-A) :
    1-H*S*S=(1-H)+H*A := by rw [mul_assoc, p]; noncomm_ring

theorem left_mass {H S A : R} (p : S*S=1-A) :
    1-S*S*H=(1-H)+A*H := by rw [p]; noncomm_ring

theorem propagate_covariance {D A K V : R} (p : D*K = 1-D)
    (q : (1+K*A)*V = K) : (D+(1-D)*A)*V = 1-D := by
  calc
    _ = D*((1+K*A)*V) := by rw [← p]; noncomm_ring
    _ = _ := by rw [q, p]

#print axioms Overlap.CommonSea.changedDirac
#print axioms Overlap.CommonSea.centeredToRaw
#print axioms Overlap.CommonSea.free_contacts_left
#print axioms Overlap.CommonSea.free_contacts_right
#print axioms Overlap.CommonSea.kernel_difference
#print axioms Overlap.CommonSea.right_mass
#print axioms Overlap.CommonSea.left_mass
#print axioms Overlap.CommonSea.propagate_covariance

end Overlap.CommonSea
