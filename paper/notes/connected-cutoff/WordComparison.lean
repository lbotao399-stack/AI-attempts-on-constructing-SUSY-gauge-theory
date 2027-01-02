import MinorLimit

/-! # Comparison for a test controlled on ordered gluino words

The bound on a test is applied twice, to the physical reading and to
the reading with the entire Gaussian perturbation inserted on the left.
The two uses share the same comparison mass and the same gauge field.
-/
namespace Paper.Occupied
open YM.CF YM.CF.Fock Reflection ConnectedCutoff MeasureTheory
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N) {m B : ℝ}
variable (O : GaugeField (N*2) → Grassmann N) (hm : 0 < m) (hm1 : m ≤ 1) (hB : 0 ≤ B)
    (hO : ∀ U : GaugeField (N*2), ∀ f : Grassmann N →ₗ[ℂ] ℂ, ∀ M : ℝ, 0 ≤ M →
      (∀ w : List (Component N), ‖f (word w)‖ ≤ (Real.sqrt m)⁻¹ ^ w.length * M) →
        ‖f (O U)‖ ≤ B * M)

include hm hm1 hO in
theorem mark_base_bound (U : GaugeField (N*2)) (hu : Regular (fermionLinks U)) :
    ‖amplitude cut (fermionLinks U) (O U)‖ ≤ B * ‖gluinoIntegral cut (fermionLinks U) m 0‖ :=
  hO U ((reading (filled (physicalQ N) (physicalJ N))
      (filled (physicalP cut (fermionLinks U)) (physicalJ N))) ∘ₗ
      (rawSource (physicalJ N) (physicalJ_skew N)).toLinearMap)
    _ (norm_nonneg _) (mass_word_bound cut _ hu hm hm1)

variable (p b : ℕ) (hb : m⁻¹ ≤ (N.val:ℝ)^b)
    (hp : ((p+b+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ))
include hm hm1 hB hO hb hp

theorem mark_heat_bound (U : GaugeField (N*2)) (hu : Regular (fermionLinks U)) :
    ‖heatReading cut U (O U) - amplitude cut (fermionLinks U) (O U)‖ ≤
      B * (heatError N p * ‖gluinoIntegral cut (fermionLinks U) m 0‖) := by
  have hd := all_orders_heat_bound cut U hu p
    (le_trans (Nat.cast_le.mpr (show p+7 ≤ p+b+9 by omega)) hp)
  let E := minorHeatError cut U (8 * Real.log (N.val:ℝ)^2)
  have he : insertionCost (Real.sqrt m)⁻¹ E ≤ 72 / (N.val:ℝ)^(p+1) :=
    minor_schedule_bound cut U hu p b hm hb hp
  let f : Grassmann N →ₗ[ℂ] ℂ :=
    (reading (filled (physicalQ N) (physicalJ N))
      (filled (physicalP cut (fermionLinks U)) (physicalJ N))) ∘ₗ
      (rawSource (physicalJ N) (physicalJ_skew N)).toLinearMap
  have hf : ‖perturbed cut U E (O U) - amplitude cut (fermionLinks U) (O U)‖ ≤
      B * ((Real.exp (insertionCost (Real.sqrt m)⁻¹ E) - 1) *
          ‖gluinoIntegral cut (fermionLinks U) m 0‖) := by
    rw [perturbed_diff cut U hu]
    exact hO U (f ∘ₗ LinearMap.mulLeft ℂ (gaussianOn E - 1)) _
      (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (insertionCost_nonneg _ E))) (norm_nonneg _))
      (gaussian_perturb_word_bound f (mass_word_bound cut _ hu hm hm1)
        (inv_nonneg.mpr (Real.sqrt_nonneg m)) (norm_nonneg _) E)
  refine (heat_simultaneous hd (mark_base_bound cut O hm hm1 hO U hu) hf).trans ?_
  apply mul_le_mul_of_nonneg_left _ hB
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine sub_le_sub (Real.exp_le_exp.mpr ?_) le_rfl
  exact (add_le_add le_rfl he).trans_eq (by ring)

variable {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U)) (h0 : 0 < massPartition cut μ 0)
    (ht : Tame O)
include h h0 ht

theorem mark_heat_quotient (hs : 2 * heatError N p * massPartition cut μ m ≤ massPartition cut μ 0) :
    ‖heatMoment cut μ O / heatMoment cut μ (fun _ => 1) -
      baseMoment cut μ O / baseMoment cut μ (fun _ => 1)‖ ≤
      2 * B * heatError N p * (massPartition cut μ m / massPartition cut μ 0) *
        (1 + massPartition cut μ m / massPartition cut μ 0) := by
  have ha := amplitude_integrable cut h ht
  have hk : Integrable (fun U => heatReading cut U (O U)) μ := heat_integrable cut h ht
  have hg := (gluino_mass_integrable cut h m).norm
  have hx : ‖baseMoment cut μ O‖ ≤ B * massPartition cut μ m := by
    rw [baseMoment,massPartition,← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ha.norm (hg.const_mul _) ?_)
    filter_upwards [h] with U hu
    exact mark_base_bound cut O hm hm1 hO U hu
  have hy : ‖heatMoment cut μ O - baseMoment cut μ O‖ ≤
      B * (heatError N p * massPartition cut μ m) := by
    rw [heatMoment,baseMoment,← integral_sub hk ha,massPartition,
      ← integral_const_mul,← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (hk.sub ha).norm ((hg.const_mul _).const_mul _) ?_)
    filter_upwards [h] with U hu
    exact mark_heat_bound cut O hm hm1 hB hO p b hb hp U hu
  have hd : ‖baseMoment cut μ (fun _ => 1)‖ = massPartition cut μ 0 := by
    rw [base_vacuum cut h,Complex.norm_real,Real.norm_of_nonneg h0.le]
  have q := minor_quotient_bound hB
    (show 0 ≤ massPartition cut μ m from integral_nonneg fun _ => norm_nonneg _)
    (show 0 ≤ heatError N p from sub_nonneg.mpr (Real.one_le_exp (by positivity)))
    (show 0 < ‖baseMoment cut μ (fun _ => 1)‖ by rwa [hd]) hx hy
    (heat_vacuum_error cut h p b hm hm1 hb hp) (hs.trans_eq hd.symm)
  rw [hd] at q
  exact q.2

end
end Paper.Occupied
