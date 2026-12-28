import Mathlib

namespace XuGap.MagneticLandauGap947
open MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
local notation "⟪" x ", " y "⟫" => @inner ℝ F _ x y

def oscillator (a : ℝ) (f f' : ℝ → F) (x : ℝ) : F :=
  f' x + (a*x) • f x

def oscillatorAdjoint (a : ℝ) (f f' : ℝ → F) (x : ℝ) : F :=
  -(f' x) + (a*x) • f x

def momentDerivative (f f' : ℝ → F) (x : ℝ) : ℝ :=
  ‖f x‖^2 + x*(2*⟪f x,f' x⟫)

/-- Exact real energy identity in the magnetic scalar oscillator core. -/
theorem oscillator_point_energy (a x : ℝ) (f f' : ℝ → F) :
    ‖oscillatorAdjoint a f f' x‖^2 =
      ‖oscillator a f f' x‖^2 + 2*a*‖f x‖^2 -
      2*a*momentDerivative f f' x := by
  unfold oscillator oscillatorAdjoint momentDerivative
  rw [show -(f' x)+(a*x) • f x = -(f' x-(a*x) • f x) by abel,
      norm_neg,norm_sub_sq_real,norm_add_sq_real,real_inner_smul_right,real_inner_comm]
  ring

/-- Derivative of x times the pointwise squared norm, with the literal
oscillator cross term. -/
theorem moment_hasDerivAt (f f' : ℝ → F) (hf : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) :
    HasDerivAt (fun y => y*‖f y‖^2) (momentDerivative f f' x) x := by
  convert (hasDerivAt_id' x).mul (hf x).norm_sq using 1
  simp [momentDerivative,mul_comm,add_comm]

omit [InnerProductSpace ℝ F] in
private theorem compact_norm_pow (u : ℝ → F) (hu : HasCompactSupport u) :
    HasCompactSupport (fun x => ‖u x‖^2) := by
  simpa only [pow_two,Pi.mul_apply] using
    (hu.norm.mul_left (f := fun x => ‖u x‖))

/-- On the actual C¹ compactly supported scalar oscillator core the
commutator is an exact energy identity after integration by parts.
No abstract index theorem or boundary term assumption is used. -/
theorem oscillator_core_energy
    (a : ℝ) (f f' : ℝ → F)
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hfc' : Continuous f') (hs : HasCompactSupport f) :
    (∫ x, ‖oscillatorAdjoint a f f' x‖^2) =
      (∫ x, ‖oscillator a f f' x‖^2) + 2*a*(∫ x, ‖f x‖^2) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr
    (fun x => (hf x).continuousAt)
  have hs' : HasCompactSupport f' := by
    have he : deriv f = f' := funext fun x => (hf x).deriv
    rw [←he]
    exact hs.deriv
  have hsc : HasCompactSupport (fun x : ℝ => (a*x) • f x) :=
    hs.smul_left (f := fun x : ℝ => a*x)
  have hcc : Continuous (fun x : ℝ => (a*x) • f x) :=
    (continuous_const.mul continuous_id).smul hfc
  have hLsc : HasCompactSupport (oscillator a f f') := hs'.add hsc
  have hLc : Continuous (oscillator a f f') := hfc'.add hcc
  have hiL : Integrable (fun x => ‖oscillator a f f' x‖^2) :=
    (hLc.norm.pow 2).integrable_of_hasCompactSupport (compact_norm_pow _ hLsc)
  have hif : Integrable (fun x => ‖f x‖^2) :=
    (hfc.norm.pow 2).integrable_of_hasCompactSupport (compact_norm_pow _ hs)
  have hGsc : HasCompactSupport (fun x : ℝ => x*‖f x‖^2) :=
    (compact_norm_pow f hs).mul_left (f := fun x : ℝ => x)
  have hGi : Integrable (fun x : ℝ => x*‖f x‖^2) :=
    (continuous_id.mul (hfc.norm.pow 2)).integrable_of_hasCompactSupport hGsc
  have heG : deriv (fun x : ℝ => x*‖f x‖^2) = momentDerivative f f' :=
    funext fun x => (moment_hasDerivAt f f' hf x).deriv
  have hG'sc : HasCompactSupport (momentDerivative f f') := by
    rw [←heG]; exact hGsc.deriv
  have hG'c : Continuous (momentDerivative f f') := by
    unfold momentDerivative
    fun_prop
  have hG'i : Integrable (momentDerivative f f') :=
    hG'c.integrable_of_hasCompactSupport hG'sc
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable
    (moment_hasDerivAt f f' hf) hG'i hGi
  simp_rw [oscillator_point_energy]
  have hh := integral_sub (hiL.add (hif.const_mul (2*a))) (hG'i.const_mul (2*a))
  simp only [Pi.add_apply] at hh
  rw [hh,integral_add hiL (hif.const_mul (2*a)),integral_const_mul,integral_const_mul,hzero,mul_zero,sub_zero]

/-- Quantitative complement's donor: the adjoint scalar oscillator core
has squared L² floor 2a. The graph-domain closure/range theorem remains
to extend this from the smooth compactly supported core. -/
theorem oscillator_adjoint_core_floor
    (a : ℝ) (f f' : ℝ → F)
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hfc' : Continuous f') (hs : HasCompactSupport f) :
    2*a*(∫ x, ‖f x‖^2) ≤ ∫ x, ‖oscillatorAdjoint a f f' x‖^2 := by
  rw [oscillator_core_energy a f f' hf hfc' hs]
  have h : 0 ≤ ∫ x, ‖oscillator a f f' x‖^2 :=
    integral_nonneg (fun x => sq_nonneg _)
  linarith

end XuGap.MagneticLandauGap947

#print axioms XuGap.MagneticLandauGap947.oscillator_point_energy
#print axioms XuGap.MagneticLandauGap947.moment_hasDerivAt
#print axioms XuGap.MagneticLandauGap947.oscillator_core_energy
#print axioms XuGap.MagneticLandauGap947.oscillator_adjoint_core_floor
