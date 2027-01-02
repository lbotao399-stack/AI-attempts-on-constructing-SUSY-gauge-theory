import AxialProjector

/-! # A finite angular test for the massive probability of zero index

The lower test uses the exact value at angle zero. Loss at all other
angles is relative to the same massive partition function.
-/
set_option maxHeartbeats 800000
namespace Paper.Occupied
open MeasureTheory Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+} (cut : Lattice N)

def zeroSector (μ : Measure (GaugeField (N*2))) (m : ℝ) : ℝ :=
  ∫ U, if latticeIndex cut (fermionLinks U) = 0
    then ‖gluinoIntegral cut (fermionLinks U) m 0‖ else 0 ∂μ

def angularReading (μ : Measure (GaugeField (N*2))) (m θ : ℝ) : ℝ :=
  ∫ U, (axialMass cut (fermionLinks U) m θ).re ∂μ

variable {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
variable (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
include h

theorem axialMass_integrable (m θ : ℝ) :
    Integrable (fun U => axialMass cut (fermionLinks U) m θ) μ := by
  have ht : Continuous (fun X : FieldOp N => X.trace) := continuous_id.matrix_trace
  have hi : ContinuousOn (latticeIndex cut) {U | Regular U} :=
    ht.comp_continuousOn (continuousOn_const.mul
      (continuousOn_const.sub (overlap_continuous cut)))
  have hc : ContinuousOn (fun U => Complex.exp (I * θ * latticeIndex cut U / 2) *
      Complex.ofReal (gluinoIntegral cut U m 0).re) {U | Regular U} :=
    (Complex.continuous_exp.comp_continuousOn ((continuousOn_const.mul hi).div_const _)).mul
      (Complex.continuous_ofReal.comp_continuousOn
        (Complex.continuous_re.comp_continuousOn (integral_continuous cut m 0)))
  have hj := (hc.comp links_continuous.continuousOn (Set.mapsTo_preimage _ _)).integrableOn_compact
    (μ:=μ) (regular_closed.preimage links_continuous).isCompact
  have hμ : μ.restrict (fermionLinks ⁻¹' {U | Regular U}) = μ :=
    Measure.restrict_eq_self_of_ae_mem h
  rw [IntegrableOn,hμ] at hj
  refine hj.congr ?_
  filter_upwards [h] with U hu
  rw [axialMass_eq cut _ hu,massPoly_eval]
  rfl

omit [IsFiniteMeasure μ] in
theorem angularReading_zero {m : ℝ} (hm : 0 ≤ m) :
    angularReading cut μ m 0 = massPartition cut μ m := by
  refine integral_congr_ae ?_
  filter_upwards [h] with U hu
  rw [axialMass_eq cut _ hu,massPoly_norm cut _ hu hm]
  simp

theorem zeroSector_projector {m : ℝ} (hm : 0 ≤ m) {L : ℕ} (hl : 6*N.val^4 < L) :
    (∑ n ∈ Finset.range L, angularReading cut μ m (2*Real.pi*n/L)) =
      (L:ℝ) * zeroSector cut μ m := by
  unfold angularReading zeroSector
  have hi (n : ℕ) : Integrable (fun U => (axialMass cut (fermionLinks U) m
      (2*Real.pi*n/L)).re) μ := (axialMass_integrable cut h m _).re
  rw [← integral_finsetSum _ (fun i _ => hi i),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with U hu
  rw [← Complex.re_sum,axialMass_projector cut _ hu m hl,massPoly_norm cut _ hu hm]
  split <;> simp

theorem zeroSector_lower {m ε : ℝ} (hm : 0 ≤ m) {K : ℕ} (hK : 6*N.val^4 ≤ K)
    (he : ∀ n ∈ Finset.range K, -(ε * massPartition cut μ m) ≤
      angularReading cut μ m (2*Real.pi*(n+1)/(K+1))) :
    (1-K*ε) * massPartition cut μ m ≤ (K+1:ℝ) * zeroSector cut μ m := by
  have ht := Finset.sum_le_sum he
  have hp := zeroSector_projector cut h hm (Nat.lt_succ_of_le hK)
  rw [Finset.sum_range_succ'] at hp
  simp only [Nat.cast_succ,Nat.cast_zero,mul_zero,zero_div,angularReading_zero cut h hm] at hp
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at ht
  linarith only [ht,hp]

theorem zeroSector_probability {m ε : ℝ} (hm : 0 ≤ m) (hp : 0 < massPartition cut μ m)
    {K : ℕ} (hK : 6*N.val^4 ≤ K) (hs : 2*K*ε ≤ 1)
    (he : ∀ n ∈ Finset.range K, -(ε * massPartition cut μ m) ≤
      angularReading cut μ m (2*Real.pi*(n+1)/(K+1))) :
    1/(2*(K+1:ℝ)) ≤ zeroSector cut μ m / massPartition cut μ m := by
  rw [div_le_div_iff₀ (by positivity) hp]
  linarith only [zeroSector_lower cut h hm hK he,mul_le_mul_of_nonneg_right hs hp.le]

end
end Paper.Occupied
