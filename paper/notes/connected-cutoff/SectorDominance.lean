import ChargeSector

/-! # Uniform domination of each signed sector by the zero-index sector -/
set_option maxHeartbeats 850000
namespace Paper.Occupied
open MeasureTheory Complex Reflection
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+}

private theorem reflected_disk {x y : ℂ} {r : ℝ} (hx : 0 ≤ x) (h : ‖x-y‖ ≤ r) :
    ‖y‖ ≤ y.re + 2*r := by
  have he : x.re = ‖x‖ := by
    exact (congrArg Complex.re (Complex.eq_coe_norm_of_nonneg hx)).trans (Complex.ofReal_re _)
  have ha := (Complex.re_le_norm _).trans h
  rw [Complex.sub_re,he] at ha
  have hb := norm_sub_norm_le y x
  rw [norm_sub_rev] at hb
  linarith only [ha,hb,h]

variable (cut : Lattice N) {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
include h

theorem chargeSector_le {m r : ℝ} (hm : 0 ≤ m) (k : ℤ) (hk : k.natAbs ≤ 6*N.val^4)
    (hd : ∀ θ, ‖angularCoefficient cut μ m θ‖ ≤ angularReading cut μ m θ + r) :
    chargeSector cut μ m k ≤ zeroSector cut μ m + r := by
  let L := 2*(6*N.val^4)+1
  have hl : 2*(6*N.val^4) < L := Nat.lt_succ_self _
  have hp : 0 < (L:ℝ) := by positivity
  have hh := chargeSector_projector cut h hm k hk hl
  have ht := zeroSector_projector cut h hm (show 6*N.val^4 < L by omega)
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    _ ≤ ‖(L:ℂ) * ↑(chargeSector cut μ m k)‖ := by
      rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) hp.le
    _ = _ := congrArg norm hh.symm
    _ ≤ ∑ n ∈ Finset.range L, (angularReading cut μ m (2*Real.pi*n/L) + r) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_mul,Complex.norm_exp]
      simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
        Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.intCast_re,Complex.intCast_im,neg_zero,zero_mul,mul_zero,sub_zero,
        Real.exp_zero,one_mul]
      exact hd _
    _ = _ := by rw [Finset.sum_add_distrib,ht,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,mul_add]

theorem chargeSector_error {m : ℝ} (hm : 0 < m) (hm1 : m < 1)
    (p b : ℕ) (hb : (m/2)⁻¹ ≤ (N.val:ℝ)^b) (hp : ((p+b+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ))
    (ht : ∀ θ : ℝ, 0 ≤ heatMoment cut μ (fun _ => twistedInsertion N (polarMass m θ)))
    (k : ℤ) (hk : k.natAbs ≤ 6*N.val^4) :
    chargeSector cut μ m k ≤ zeroSector cut μ m + 2 * (heatError N p * massPartition cut μ m) := by
  refine chargeSector_le cut h hm.le k hk ?_
  intro θ
  have he := angular_heat_error cut h hm hm1 b hb p hp θ
  have hj : angularReading cut μ m θ = (angularCoefficient cut μ m θ).re :=
    integral_re (axialMass_integrable cut h m θ)
  rw [hj]
  exact reflected_disk (mul_nonneg (pow_nonneg (Complex.zero_le_real.mpr (norm_nonneg _)) _)
    (ht θ)) he

end
end Paper.Occupied
