import TwistedElimination
import TwistedGram
import AxialSector

/-! # The oriented angular mass after elimination of the auxiliary field -/
set_option maxHeartbeats 900000
set_option maxRecDepth 5500
namespace Paper.Occupied
open Matrix ConnectedCutoff
noncomputable section
variable {N : ℕ+}

private theorem double_gaussian {n : Type} [Fintype n] [DecidableEq n]
    (R K : Matrix (n ⊕ n) (n ⊕ n) ℂ) (A B : Matrix n n ℂ)
    (he : Rᵀ * K * R = fromBlocks A 0 0 B) :
    R.det * berezinOn (gaussianOn K) =
      body (partialIntegral (subst first (gaussianOn A))) * berezinOn (gaussianOn B) := by
  have h := berezin_subst R (gaussianOn K)
  have cen : subst second (gaussianOn B) ∈ Central (n ⊕ n) := by
    change subst second (grassExp (form B)) ∈ _
    rw [exp_subst _ (form_body B),subst_form]
    exact exp_central (form_even _)
  rw [gaussian_subst,he,gaussian_blocks,Subalgebra.mem_center_iff.mp cen,partial_spec,
    partial_first,smul_mul_assoc,one_mul,map_smul,smul_eq_mul] at h
  exact h.symm

variable (cut : Lattice N) (U : GaugeField N)

theorem pairGenerating_shift (z : ℂ) (hz : z ≠ 1) :
    pairGenerating cut U (fun p => if p.2.2 then z else star z) =
      (‖1-z‖:ℂ)^(6*N.val^4) *
        (berezinOn (gaussianOn (onSpin chargeConj *
          (overlap cut U + twistedPhase N (z/(1-z))))) / massIntegral N) := by
  have hc : (‖1-z‖:ℂ)^(6*N.val^4) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.symm)))
  have hh := double_gaussian _ _ _ _ (twistElim_source cut U z hz)
  rw [twistElimQ_det] at hh
  have hj := congrArg (fun w : ℂ => (‖1-z‖:ℂ)^(6*N.val^4) * w) hh
  rw [mul_inv_cancel_left₀ hc] at hj
  rw [pairGenerating_kernel,hj,sigmaConstant]
  have hn := gaussian_ne (field_unit (N:=N)) charge_transpose
  rw [show twistElimR N (z/(1-z)) = twistedPhase N (z/(1-z)) from rfl]
  field_simp [mass_ne]

theorem pairGenerating_physical (h : Regular U) (z : ℂ) (hz : z ≠ 1) :
    pairGenerating cut U (fun p => if p.2.2 then z else star z) =
      (‖1-z‖:ℂ)^(6*N.val^4) *
        amplitude cut U (gaussianOn (onSpin chargeConj * twistedPhase N (z/(1-z)))) := by
  rw [pairGenerating_shift cut U z hz,mul_add,gaussian_add]
  congr 1
  exact (div_eq_iff mass_ne).mpr (physical_reading cut U h _).symm

def polarMass (m θ : ℝ) := (m:ℂ) * Complex.exp (Complex.I * θ)

theorem polarMass_norm {m : ℝ} (hm : 0 ≤ m) (θ : ℝ) : ‖polarMass m θ‖ = m := by
  rw [polarMass,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm,
    mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,mul_one]

theorem polarMass_ne_one {m : ℝ} (hm : 0 ≤ m) (hm1 : m < 1) (θ : ℝ) :
    polarMass m θ ≠ 1 := by
  intro he
  have ht := polarMass_norm hm θ
  rw [he,norm_one] at ht
  exact hm1.ne ht.symm

theorem axialMass_physical (h : Regular U) {m : ℝ} (hm : 0 ≤ m) (hm1 : m < 1) (θ : ℝ) :
    let z := polarMass m θ
    axialMass cut U m θ =
      (‖1-z‖:ℂ)^(6*N.val^4) *
        amplitude cut U (gaussianOn (onSpin chargeConj * twistedPhase N (z/(1-z)))) := by
  intro z
  rw [← pairGenerating_physical cut U h z (polarMass_ne_one hm hm1 θ),
    axialMass_eq cut U h,← pairGenerating_angular_mass cut U h]
  have hs : star z = (m:ℂ) * Complex.exp (-(Complex.I * θ)) := by
    simp [z,polarMass,← Complex.exp_conj]
  simp_rw [hs]
  rfl

end
end Paper.Occupied
