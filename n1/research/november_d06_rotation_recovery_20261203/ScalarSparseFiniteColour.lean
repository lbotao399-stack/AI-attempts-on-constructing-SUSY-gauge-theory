import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace ScalarSparseFiniteColour
theorem residual_certificate {R : Type*} [Ring R] (H D h : R) :
    (1+H*D)*(1-h*D)=1-(((1+H*D)*h-H)*D) := by noncomm_ring
theorem compressed_error {R : Type*} [Ring R] (L J H h e : R)
    (hJ : J*L=1) (he : L*h=H+e) : h-J*H=J*e := by
  have hv := congrArg (fun x => J*x) he
  rw [← mul_assoc, hJ, one_mul, mul_add] at hv
  rw [hv]
  noncomm_ring
theorem colour_path_bound (d k r R : ℝ) (hr : 0<r) (hd : d≤k*r)
    (hR : R=(k+1)*r) : d<R := by nlinarith
theorem clamp_inactive (a ah b : ℝ) (ha : 2*b≤a) (he : |ah-a|≤b) :
    max b ah=ah := by
  have h := (abs_le.mp he).1
  exact max_eq_right (by linarith)
theorem clamp_bounded (n z b M : ℝ) (hb : 0<b) (hM : 0≤M) (hn : |n|≤M*z) :
    |n/(max b z)|≤M := by
  have hp : 0<max b z := lt_of_lt_of_le hb (le_max_left _ _)
  rw [abs_div, abs_of_pos hp]
  apply (div_le_iff₀ hp).2
  exact hn.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hM)
end ScalarSparseFiniteColour
#print axioms ScalarSparseFiniteColour.residual_certificate
#print axioms ScalarSparseFiniteColour.compressed_error
#print axioms ScalarSparseFiniteColour.colour_path_bound
#print axioms ScalarSparseFiniteColour.clamp_inactive
#print axioms ScalarSparseFiniteColour.clamp_bounded
