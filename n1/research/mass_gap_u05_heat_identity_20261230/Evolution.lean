import ThermalWords.ApplyRows

/-! A short transport identity in a real Banach algebra, used both for the pair endcaps and for the Wilson generator. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function NormedSpace
open TwistedVacuum
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def flow (B : A) (t : ℝ) := exponential (t • B)

theorem flow_derive (B : A) (t : ℝ) : HasDerivAt (flow B) (flow B t * B) t :=
  hasDerivAt_exp_smul_const B t

theorem flow_derive' (B : A) (t : ℝ) : HasDerivAt (flow B) (B * flow B t) t :=
  hasDerivAt_exp_smul_const' B t

omit [CompleteSpace A] in
theorem flow_zero (B : A) : flow B 0 = 1 := by
  simp [flow,exponential]

theorem flow_inv (B : A) (t : ℝ) : flow (-B) t * flow B t = 1 := by
  unfold flow exponential
  rw [smul_neg,← exp_add_of_commute (Commute.refl _).neg_left,neg_add_cancel,exp_zero]

theorem move_flow (B : A) (g : ℝ → A)
    (h : ∀ t, HasDerivAt g (g t * B - B * g t) t) (t : ℝ) :
    g 0 * flow B t = flow B t * g t := by
  let f (x : ℝ) := flow B x * g x * flow (-B) x
  have hf (x : ℝ) : HasDerivAt f 0 x := by
    convert ((flow_derive B x).mul (h x)).mul (flow_derive' (-B) x) using 1
    noncomm_ring
  have t0 := is_const_of_deriv_eq_zero (fun x => (hf x).differentiableAt)
    (fun x => (hf x).deriv) 0 t
  simp only [f,flow_zero,one_mul,mul_one] at t0
  rw [t0,mul_assoc,flow_inv,mul_one]

theorem affine_flow {B X Y : A} (e : X * B - B * X = Y) (d : Commute Y B) (t : ℝ) :
    X * flow B t = flow B t * (X + t • Y) := by
  have h (u : ℝ) : HasDerivAt (fun z : ℝ => X + z • Y)
      ((X+u • Y) * B - B * (X+u • Y)) u := by
    convert ((hasDerivAt_id' u).smul_const Y).const_add X using 1
    rw [one_smul,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,d.eq,add_sub_add_right_eq_sub,e]
  simpa only [zero_smul,add_zero] using move_flow _ _ h t

#print axioms ThermalWords.flow
#print axioms ThermalWords.flow_derive
#print axioms ThermalWords.flow_derive'
#print axioms ThermalWords.flow_zero
#print axioms ThermalWords.flow_inv
#print axioms ThermalWords.move_flow
#print axioms ThermalWords.affine_flow

end ThermalWords
end
