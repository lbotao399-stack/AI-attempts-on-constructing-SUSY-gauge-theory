import XuGap.MagneticTheta947
namespace XuGap.MagneticGroundFrame947
noncomputable section
open XuGap.MagneticLandauFourierSynthesis947 XuGap.MagneticTheta947

/-- Literal residue amplitude: one fixed positive magnetic flux residue,
with no phase convention chosen after synthesis. -/
def amplitude (m:ℕ) (r:Fin m) (k:ℤ) : ℂ := if k%(m:ℤ)=(r.val:ℤ) then 1 else 0

theorem amplitude_bound (m:ℕ) (r:Fin m) (k:ℤ) : ‖amplitude m r k‖≤1 := by
  unfold amplitude
  split_ifs <;> simp

theorem amplitude_periodic (m:ℕ) (r:Fin m) (k:ℤ) :
    amplitude m r (k-(m:ℤ))=amplitude m r k := by
  unfold amplitude
  rw [Int.sub_emod,Int.emod_self,sub_zero,Int.emod_emod]

theorem amplitude_residue (m:ℕ) (r q:Fin m) :
    amplitude m r (q.val:ℤ)=if q=r then 1 else 0 := by
  unfold amplitude
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast q.isLt)]
  have he : (q.val:ℤ)=(r.val:ℤ) ↔ q=r := by
    constructor
    · intro h
      apply Fin.ext
      exact_mod_cast h
    · rintro rfl; rfl
  simp only [he]

def ground (m:ℕ) (r:Fin m) (x:ℝ) : C(UnitAddCircle,ℂ) :=
  ∑' k:ℤ, gaussianCoeff m (amplitude m r) k x • (fourier k:C(UnitAddCircle,ℂ))

theorem ground_coeff (m:ℕ) (hm:0 < m) (r:Fin m) (x:ℝ) (k:ℤ) :
    fourierCoeff (ground m r x) k=gaussianCoeff m (amplitude m r) k x :=
  gaussian_synthesis_coeff m hm _ 1 x (amplitude_bound m r) k

/-- The ground frame member has its Gaussian in exactly the specified
residue line, and zero in all other residues. -/
theorem ground_residue_coeff (m:ℕ) (hm:0 < m) (r q:Fin m) (t:ℝ) :
    fourierCoeff (ground m r (t+(q.val:ℝ)/(m:ℝ))) (q.val:ℤ) =
      Real.exp (-(Real.pi*(m:ℝ))*t^2) • (if q=r then (1:ℂ) else 0) := by
  rw [ground_coeff m hm,gaussianCoeff,amplitude_residue]
  push_cast
  rw [add_sub_cancel_right]


/-- Pointwise evaluation of the actual continuous Fourier synthesis. -/
theorem ground_eval (m:ℕ) (hm:0 < m) (r:Fin m) (x:ℝ) (y:UnitAddCircle) :
    ground m r x y = ∑' k:ℤ, gaussianCoeff m (amplitude m r) k x * fourier k y := by
  let read : C(UnitAddCircle,ℂ)→L[ℂ]ℂ := ContinuousMap.evalCLM ℂ y
  change read (∑' k:ℤ, gaussianCoeff m (amplitude m r) k x • (fourier k:C(UnitAddCircle,ℂ)))=_
  rw [read.map_tsum (gaussian_fourier_continuous_summable m hm _ 1 x (amplitude_bound m r))]
  rfl

theorem ground_theta_lift (m:ℕ) (hm:0 < m) (r:Fin m) (x y:ℝ) :
    ground m r x (y:UnitAddCircle)=theta m (amplitude m r) x y := by
  rw [ground_eval m hm,theta]

/-- Ground state sections obey the original magnetic boundary phase on
the actual unit circle. -/
theorem ground_seam (m:ℕ) (hm:0 < m) (r:Fin m) (x:ℝ) (y:UnitAddCircle) :
    ground m r (x+1) y=fourier (m:ℤ) y*ground m r x y := by
  induction y using QuotientAddGroup.induction_on with
  | _ y =>
    rw [ground_theta_lift m hm,ground_theta_lift m hm]
    exact theta_seam m hm _ (amplitude_periodic m r) x y

/-- Weighted normal-convergence on the actual rectangle cover × circle.
The basis functions are joint continuous, not merely their separate
fiber representatives. -/
theorem ground_weighted_continuous (m:ℕ) (hm:0 < m) (r:Fin m) (p:ℕ) :
    Continuous (fun z:ℝ×UnitAddCircle => ∑' k:ℤ, (k:ℂ)^p *
      (gaussianCoeff m (amplitude m r) k z.1 * fourier k z.2)) := by
  rw [continuous_iff_continuousAt]
  intro z
  let R := |z.1|+1
  let d := Real.pi/(2*(m:ℝ))
  let B := Real.exp (Real.pi*(m:ℝ)*R^2)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hd : 0 < d := by dsimp [d]; positivity
  have hsum := (int_poly_exp_summable p d hd).mul_left B
  let U : Set (ℝ×UnitAddCircle) := {v | |v.1| < R}
  have hU : IsOpen U := isOpen_lt continuous_fst.abs continuous_const
  have hz : z∈U := by change |z.1| < |z.1|+1; linarith
  apply ContinuousOn.continuousAt _ (hU.mem_nhds hz)
  refine continuousOn_tsum (f:=fun (k:ℤ) (v:ℝ×UnitAddCircle) => (k:ℂ)^p*
    (gaussianCoeff m (amplitude m r) k v.1 * fourier k v.2)) ?_ hsum ?_
  · intro k
    apply Continuous.continuousOn
    apply continuous_const.mul
    apply Continuous.mul
    · exact Continuous.comp (continuous_iff_continuousAt.mpr
        (fun x => (gaussianCoeff_deriv m hm (amplitude m r) k x).continuousAt)) continuous_fst
    · exact (fourier k).continuous.comp continuous_snd
  · intro k v hv
    have hv' : |v.1| ≤ R := le_of_lt hv
    have hh : ‖fourier k v.2‖=1 := Circle.norm_coe _
    rw [norm_mul,norm_pow,Complex.norm_intCast,norm_mul,hh,mul_one,←Int.cast_abs,←Int.cast_natAbs]
    calc
      _ ≤ (k.natAbs:ℝ)^p*(B*Real.exp (-d*(k.natAbs:ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [mul_one] using
          gaussianCoeff_uniform_tail m hm (amplitude m r) 1 R v.1 k (amplitude_bound m r) hv'
      _ = _ := by ring

theorem ground_joint_continuous (m:ℕ) (hm:0 < m) (r:Fin m) :
    Continuous (fun z:ℝ×UnitAddCircle=>ground m r z.1 z.2) := by
  convert ground_weighted_continuous m hm r 0 using 1
  funext z
  rw [ground_eval m hm]
  simp only [pow_zero,one_mul]

end
end XuGap.MagneticGroundFrame947
#print axioms XuGap.MagneticGroundFrame947.amplitude_bound
#print axioms XuGap.MagneticGroundFrame947.amplitude_periodic
#print axioms XuGap.MagneticGroundFrame947.amplitude_residue
#print axioms XuGap.MagneticGroundFrame947.ground_coeff
#print axioms XuGap.MagneticGroundFrame947.ground_residue_coeff

#print axioms XuGap.MagneticGroundFrame947.ground_eval
#print axioms XuGap.MagneticGroundFrame947.ground_theta_lift
#print axioms XuGap.MagneticGroundFrame947.ground_seam
#print axioms XuGap.MagneticGroundFrame947.ground_weighted_continuous
#print axioms XuGap.MagneticGroundFrame947.ground_joint_continuous
