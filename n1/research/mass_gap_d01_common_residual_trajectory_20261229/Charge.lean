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


/-! Count the two chiral slot species before saturation. We use natural
    numbers on both sides to allow either sign of the index. -/

open Complex

def saturates (p n a b i j : ℕ) : Prop :=
  p+2*a+4*i = n+2*b+4*j

theorem phase_power (p a i : ℕ) :
    Complex.I^(p+2*a+4*i) = I^p*(-1)^a := by
  have h : Complex.I^4=1 := by
    rw [show 4=2*2 by norm_num, pow_mul, I_sq]
    norm_num
  rw [pow_add, pow_add, pow_mul, pow_mul, h, I_sq]
  simp

theorem signed_component {p n a b i j : ℕ} (h : saturates p n a b i j) :
    I^p*(-1)^a = I^n*(-1)^b := by
  rw [← phase_power p a i, ← phase_power n b j, h]

theorem discrete_remnant {p n a b i j : ℕ} (h : saturates p n a b i j) :
    I^p*(-1)^(a+b) = I^n := by
  rw [pow_add, ← mul_assoc, signed_component h, mul_assoc, ← pow_add,
      ← two_mul, pow_mul]
  norm_num

theorem forbidden_constant {p n i j : ℕ} (h : saturates p n 0 0 i j) :
    p%4 = n%4 := by
  unfold saturates at h
  omega

theorem forbidden_with_mass {p n a b i j : ℕ} (h : saturates p n a b i j)
    (bad : p%4 ≠ n%4) : 1 ≤ a+b := by
  unfold saturates at h
  omega

theorem parity_only {p n a b i j : ℕ} (h : saturates p n a b i j) :
    p%2 = n%2 := by
  unfold saturates at h
  omega

theorem infinitesimal_weight {p n a b i j : ℕ} (h : saturates p n a b i j) :
    (p : ℤ) - n + 2*((a : ℤ)-b) = 4*((j : ℤ)-i) := by
  unfold saturates at h
  omega

theorem infinitesimal_monomial {p n a b i j : ℕ} (h : saturates p n a b i j) (W : ℂ) :
    I*(p-n)*W+2*I*(a-b)*W = 4*I*(j-i)*W := by
  have t : (p : ℂ)+2*a+4*i = (n : ℂ)+2*b+4*j := by
    unfold saturates at h
    exact_mod_cast h
  calc
    _ = I*((p : ℂ)+2*a+4*i-(n+2*b+4*j))*W+4*I*(j-i)*W := by ring
    _ = _ := by rw [t]; simp

theorem connected_cancellation (b b' W W' v v' : ℂ) (hb : b ≠ 0) (hv : v ≠ 0) :
    ((b'*W+b*W')*(b*v) - (b*W)*(b'*v+b*v'))/(b*v)^2 =
    (W'*v-W*v')/v^2 := by
  field_simp
  ring

#print axioms Overlap.CommonSea.saturates
#print axioms Overlap.CommonSea.phase_power
#print axioms Overlap.CommonSea.signed_component
#print axioms Overlap.CommonSea.discrete_remnant
#print axioms Overlap.CommonSea.forbidden_constant
#print axioms Overlap.CommonSea.forbidden_with_mass
#print axioms Overlap.CommonSea.parity_only
#print axioms Overlap.CommonSea.infinitesimal_weight
#print axioms Overlap.CommonSea.infinitesimal_monomial
#print axioms Overlap.CommonSea.connected_cancellation

end Overlap.CommonSea
