import YM.RG.Block
import YM.CF.Vale.Basil

/-! # Explicit pointwise bounds for the actual gauge transition

The Wilson price lies in [0,2] for every gauge group in this port.
We compare the weights of two links before integrating the denominator,
so the exponent uses the oscillation of the price just once.
-/
set_option maxRecDepth 6000
set_option maxHeartbeats 600000
namespace Paper.Occupied
open YM YM.Lattice YM.Wilson YM.CF YM.CF.Cube MeasureTheory
noncomputable section

variable {G : Gauge} {c f : Side} (T : RG.StepData c f) {β b p : ℝ}

theorem gauge_price_bound (G : Gauge) (v : G.El) : |G.price v| ≤ 2 := by
  rw [abs_of_nonneg (G.price_range v).1]
  exact (G.price_range v).2

variable (hb : |β * T.kernel.penalty| ≤ b) (hp : ∀ v : G.El, |G.price v| ≤ p)
include hb hp

theorem penaltyWeight_compare (v w : G.El) :
    T.penaltyWeight β w * Real.exp (-(b*p)) ≤ T.penaltyWeight β v ∧
    T.penaltyWeight β v ≤ T.penaltyWeight β w * Real.exp (b*p) := by
  have hd : |G.price v - G.price w| ≤ p := by
    rw [abs_le]
    constructor
    · rw [neg_le,neg_sub]
      exact (sub_le_self _ (G.price_range v).1).trans ((le_abs_self _).trans (hp w))
    · exact (sub_le_self _ (G.price_range w).1).trans ((le_abs_self _).trans (hp v))
  have h : |-β * T.kernel.penalty * G.price v - -β * T.kernel.penalty * G.price w| ≤ b*p := by
    rw [← mul_sub,abs_mul,neg_mul,abs_neg]
    exact mul_le_mul hb hd (abs_nonneg _) ((abs_nonneg _).trans hb)
  have h₁ := Real.exp_le_exp.mpr (abs_le.mp h).1
  have h₂ := Real.exp_le_exp.mpr (abs_le.mp h).2
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),mul_comm] at h₁
  rw [Real.exp_sub,div_le_iff₀ (Real.exp_pos _),mul_comm (Real.exp (b*p))] at h₂
  exact ⟨h₁,h₂⟩

theorem penaltyWeight_bounds (v : G.El) :
    Real.exp (-(b*p)) ≤ T.penaltyWeight β v ∧ T.penaltyWeight β v ≤ Real.exp (b*p) := by
  have h := penaltyWeight_compare T hb hp v 1
  have h1 : T.penaltyWeight β (1 : G.El) = 1 := by simp [RG.StepData.penaltyWeight]
  rwa [h1,one_mul,one_mul] at h

theorem penaltyZ_bounds :
    Real.exp (-(b*p)) ≤ T.penaltyZ β G ∧ T.penaltyZ β G ≤ Real.exp (b*p) := by
  have hw : Integrable (T.penaltyWeight β) G.probHaar :=
    (T.penaltyWeight_cont β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have lo := integral_mono (integrable_const (Real.exp (-(b*p)))) hw
    (fun v => (penaltyWeight_bounds T hb hp v).1)
  have up := integral_mono hw (integrable_const (Real.exp (b*p)))
    (fun v => (penaltyWeight_bounds T hb hp v).2)
  simpa only [RG.StepData.penaltyZ,integral_const,probReal_univ,one_smul] using And.intro lo up

theorem normalizedPenalty_bounds (v : G.El) :
    Real.exp (-(b*p)) ≤ (T.penaltyZ β G)⁻¹ * T.penaltyWeight β v ∧
    (T.penaltyZ β G)⁻¹ * T.penaltyWeight β v ≤ Real.exp (b*p) := by
  have hw : Integrable (T.penaltyWeight β) G.probHaar :=
    (T.penaltyWeight_cont β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have lo := integral_mono (hw.mul_const (Real.exp (-(b*p)))) (integrable_const (T.penaltyWeight β v))
    (fun w => (penaltyWeight_compare T hb hp v w).1)
  have up := integral_mono (integrable_const (T.penaltyWeight β v)) (hw.mul_const (Real.exp (b*p)))
    (fun w => (penaltyWeight_compare T hb hp v w).2)
  rw [le_inv_mul_iff₀ (T.penaltyZ_pos β),inv_mul_le_iff₀ (T.penaltyZ_pos β)]
  simpa only [RG.StepData.penaltyZ,integral_const,probReal_univ,one_smul,integral_mul_const]
    using And.intro lo up

theorem noise_bounds (Q V : Config G c) :
    Real.exp (-(b*p*Fintype.card (Edge (Site c)))) ≤ T.noise β Q V ∧
    T.noise β Q V ≤ Real.exp (b*p*Fintype.card (Edge (Site c))) := by
  have h (e : Edge (Site c)) := normalizedPenalty_bounds T hb hp (V e * (Q e)⁻¹)
  have lo := Finset.prod_le_prod (s := Finset.univ)
    (fun (_ : Edge (Site c)) _ => (Real.exp_pos (-(b*p))).le) (fun e _ => (h e).1)
  have up := Finset.prod_le_prod (s := Finset.univ)
    (fun e _ => (Real.exp_pos _).le.trans (h e).1) (fun e _ => (h e).2)
  rw [Finset.prod_const,Finset.card_univ,← Real.exp_nat_mul,mul_neg,mul_comm] at lo
  rw [Finset.prod_const,Finset.card_univ,← Real.exp_nat_mul,mul_comm] at up
  exact ⟨lo,up⟩

theorem density_bounds_chosen (U : Config G f) (V : Config G c)
    (hU : ∑ t, T.likelihood U t = 1) :
    Real.exp (-(b*p*Fintype.card (Edge (Site c)))) ≤ T.density β U V ∧
    T.density β U V ≤ Real.exp (b*p*Fintype.card (Edge (Site c))) := by
  have h (t : T.Choices) := noise_bounds T hb hp (T.prediction U t) V
  have lo := Finset.sum_le_sum (s := Finset.univ)
    (fun t _ => mul_le_mul_of_nonneg_left (h t).1 (T.likelihood_pos U t))
  have up := Finset.sum_le_sum (s := Finset.univ)
    (fun t _ => mul_le_mul_of_nonneg_left (h t).2 (T.likelihood_pos U t))
  rw [← Finset.sum_mul,hU,one_mul] at lo up
  exact ⟨lo,up⟩

theorem density_bounds (ht : T.patch.Branches T.kernel G) (U : Config G f) (V : Config G c) :
    Real.exp (-(b*p*Fintype.card (Edge (Site c)))) ≤ T.density β U V ∧
    T.density β U V ≤ Real.exp (b*p*Fintype.card (Edge (Site c))) :=
  density_bounds_chosen T hb hp U V (T.chosen ht U)

theorem density_bounds_of_kernel (ht : T.IsKernel β G) (U : Config G f) (V : Config G c) :
    Real.exp (-(b*p*Fintype.card (Edge (Site c)))) ≤ T.density β U V ∧
    T.density β U V ≤ Real.exp (b*p*Fintype.card (Edge (Site c))) := by
  refine density_bounds_chosen T hb hp U V ?_
  have hu := ht.total U
  unfold RG.StepData.density at hu
  rw [integral_finsetSum _] at hu
  · simpa only [integral_const_mul,T.noise_mass,mul_one] using hu
  intro t _
  exact (T.noise_integrable β (T.prediction U t)).const_mul _

omit hp in
theorem su_density_bounds (ht : T.patch.Branches T.kernel SU.group)
    (U : Config SU.group f) (V : Config SU.group c) :
    Real.exp (-(b*2*Fintype.card (Edge (Site c)))) ≤ T.density β U V ∧
    T.density β U V ≤ Real.exp (b*2*Fintype.card (Edge (Site c))) :=
  density_bounds T hb (gauge_price_bound SU.group) ht U V

omit hb hp in
theorem mesh_density_bounds {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} (V : Vale.Grace K R L) (m B : Side)
    (k i : ℕ) (h : |β * K.bind.penalty| ≤ b)
    (u : Config SU.group (More (Vale.cell m B R.L (i+1))))
    (v : Config SU.group (More (Vale.cell m B R.L i))) :
    let S := V.L.op (k-1-i) (Vale.kint m B R.L i)
    Real.exp (-(b*2*Fintype.card (Edge (Site (More (Vale.cell m B R.L i)))))) ≤ S.density β u v ∧
    S.density β u v ≤ Real.exp (b*2*Fintype.card (Edge (Site (More (Vale.cell m B R.L i))))) := by
  refine su_density_bounds (V.L.op (k-1-i) (Vale.kint m B R.L i)) h ?_ u v
  rw [V.L.patch_x]
  exact V.L.cloth

end
end Paper.Occupied
