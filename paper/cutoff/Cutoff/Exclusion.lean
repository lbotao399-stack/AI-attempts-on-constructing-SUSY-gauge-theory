import Cutoff.Stars
import YM.Work.E09.Scales
import YM.CF.Thera.Cal

/-! # The fine-link marginal in the original Berezin orientation -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

def vacuum (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) : ℝ :=
  wilsonWeight β c U * (gluinoIntegral (opposite N) (fermionLinks U) 0 0).re

variable {c : SU2 → ℝ} (h : IsCutoff c) (β : ℝ)
include h

lemma vacuum_nonneg (U : GaugeField (N*2)) : 0 ≤ vacuum N β c U := by
  by_cases u : wilsonWeight β c U = 0
  · simp [vacuum,u]
  exact mul_nonneg ((wilsonFamily N β h).nonneg U)
    (Complex.le_def.mp (gluino_nonneg _ _ ((wilsonFamily N β h).regular _ u))).1

lemma vacuum_sum :
    Integrable (vacuum N β c) (gaugeMeasure (N*2)) ∧
    0 < ∫ U, vacuum N β c U ∂gaugeMeasure (N*2) := by
  let w := wilsonFamily N β h
  have i := functional_integrable w (opposite N) 0 0 (fun _ => 1) continuous_const
  have p := (Complex.lt_def.mp (finite_functional (opposite N) w).2.2.2.1).1
  change 0 < RCLike.re (∫ U, (w.density U:ℂ) * 1 * gluinoIntegral (opposite N) (fermionLinks U) 0 0
    ∂gaugeMeasure (N*2)) at p
  rw [←integral_re i] at p
  have e : (fun U => RCLike.re ((w.density U:ℂ) * 1 * gluinoIntegral (opposite N) (fermionLinks U) 0 0))
      = vacuum N β c := by
    funext U
    simp [vacuum,w,wilsonFamily]
  rw [←e]
  exact ⟨i.re,p⟩

lemma test_eval (U : GaugeField (N*2)) :
    (wilsonWeight β c U : ℂ) *
      berezin (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) * 1) =
    (vacuum N β c U : ℂ) * massIntegral N := by
  by_cases u : wilsonWeight β c U = 0
  · simp [vacuum,u]
  have q := (wilsonFamily N β h).regular U u
  have v := gluino_berezin (opposite N) (fermionLinks U) q 0
  rw [massless] at v
  rw [mul_one,v,vacuum,Complex.ofReal_mul,
    Complex.conj_eq_iff_re.mp (gluino_real _ _ q 0),mul_assoc]

lemma event_eval (A : Set (GaugeField (N*2))) (m : MeasurableSet A) :
    latticeIntegral β c (A.indicator (fun _ => 1)) =
      ((∫ U in A, vacuum N β c U ∂gaugeMeasure (N*2) : ℝ):ℂ) * massIntegral N := by
  rw [latticeIntegral,←integral_indicator m,←integral_complex_ofReal,←integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  by_cases a : U ∈ A
  · rw [Set.indicator_of_mem a,Set.indicator_of_mem a]
    exact test_eval h β U
  simp [Set.indicator_of_notMem a]

theorem event (A : Set (GaugeField (N*2))) (m : MeasurableSet A) :
    expectation β c (A.indicator (fun _ => (1:Grassmann N))) =
    (((∫ U in A, vacuum N β c U ∂gaugeMeasure (N*2)) /
      (∫ U, vacuum N β c U ∂gaugeMeasure (N*2)) : ℝ):ℂ) := by
  have z := event_eval (N:=N) h β _ MeasurableSet.univ
  simp only [Set.indicator_univ,Measure.restrict_univ] at z
  rw [expectation,event_eval h β A m,z,mul_div_mul_right _ _ mass_ne,Complex.ofReal_div]

end Paper.FermionFiber
end

/-! ## Uniform bound on the surviving normalized mass and on every fibre -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

/-- Both estimates have exactly the same factor. The second inequality
also applies to a fibre of vanishing smooth density. -/
theorem vacuum_exclusion {c : SU2 → ℝ} (h : IsCutoff c) {ε : ℝ} (e : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (N : ℕ+) (β t : ℝ), 0 ≤ β → t ≤ r →
      ‖expectation β c ((hard N t).indicator (fun _ => (1:Grassmann N)))‖ ≤
        ((1 + (Real.exp (-β * ε) / 4) ^ 8) ^ (N.val ^ 4))⁻¹ ∧
      ∀ V : GaugeField N,
      (1 + (Real.exp (-β * ε) / 4) ^ 8) ^ (N.val ^ 4) *
        (∫ U in (fill V) ⁻¹' (hard N t), wilsonWeight β c (fill V U) ∂gaugeMeasure (N*2)) ≤
          density (wilsonFamily N β h) V := by
  obtain ⟨r,p,a⟩ := exclude h e
  refine ⟨r,p,?_⟩
  intro N β t u v
  have l := a N β t u v
  constructor
  · obtain ⟨i,d⟩ := vacuum_sum (N:=N) h β
    have s : 0 ≤ ∫ U in hard N t, vacuum N β c U ∂gaugeMeasure (N*2) :=
      integral_nonneg (vacuum_nonneg h β)
    have w := l id continuous_id (fun _ _ _ => rfl)
      (fun V => (gluinoIntegral (opposite N) V 0 0).re)
      (fun V q => (Complex.le_def.mp (gluino_nonneg _ V q)).1) i
    rw [event h _ _ (hard_closed ..).measurableSet,Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg s d.le),div_le_iff₀ d,
      le_inv_mul_iff₀ (by positivity)]
    exact w
  intro V
  have j : Integrable (fun U => wilsonWeight β c (fill V U) * (1:ℝ)) (gaugeMeasure (N*2)) :=
    (slice_integrable (wilsonFamily N β h) V).mul_const _
  have w := l (fill V) (slice V) (fun x g U => fill_kick x g V U)
    (fun _ => 1) (fun _ _ => zero_le_one) j
  simp only [mul_one] at w
  exact w

end Paper.FermionFiber
end

/-! ## Quantitative decay when the bare coupling follows a logarithmic upper bound -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

lemma half_log {a : ℝ} (p : 0 ≤ a) (v : a ≤ 1) :
    a / 2 ≤ Real.log (1 + a) := by
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith [mul_nonneg p (sub_nonneg.mpr v)]

lemma decay {C δ β : ℝ} (d : 0 < δ) (u : 0 < C) (p : 0 ≤ β)
    (a : β ≤ C * Real.log (N.val:ℝ)) :
    ((1 + (Real.exp (-β * (δ / (8*C))) / 4) ^ 8) ^ (N.val ^ 4))⁻¹ ≤
      Real.exp (-((N.val:ℝ) ^ (4 - δ) / (2 * 4 ^ 8))) := by
  have n : 0 < (N.val:ℝ) := by exact_mod_cast N.pos
  let x := -β * (δ / (8*C))
  have t : x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p) (by positivity)
  have k : Real.log (N.val:ℝ) * (-δ) ≤ (8:ℝ) * x := by
    unfold x
    field_simp
    linarith [mul_le_mul_of_nonneg_left a d.le]
  have l : (N.val:ℝ) ^ (-δ) ≤ Real.exp x ^ 8 := by
    rw [Real.rpow_def_of_pos n,←Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
    simpa only [mul_neg] using k
  have h : (Real.exp x / 4) ^ 8 ≤ 1 :=
    pow_le_one₀ (by positivity) (by linarith [Real.exp_le_one_iff.mpr t])
  have w : (N.val:ℝ) ^ (-δ) / (2 * 4 ^ 8) ≤ Real.log (1 + (Real.exp x / 4)^8) := by
    apply le_trans _ (half_log (by positivity) h)
    rw [div_pow]
    linarith
  rw [Real.exp_neg,inv_le_inv₀ (by positivity) (by positivity),
    ←Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,Real.log_pow,
    sub_eq_add_neg,Real.rpow_add n]
  rw [Nat.cast_pow,show (N.val:ℝ) ^ (4:ℝ) = (N.val:ℝ) ^ (4:ℕ) by norm_num,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left w (by positivity)

theorem rate {c : SU2 → ℝ} (h : IsCutoff c) {C δ : ℝ} (u : 0 < C) (d : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (N : ℕ+) (β t : ℝ), 0 ≤ β → β ≤ C * Real.log (N.val:ℝ) →
      t ≤ r → ‖expectation β c ((hard N t).indicator (fun _ => (1:Grassmann N)))‖ ≤
        Real.exp (-((N.val:ℝ) ^ (4 - δ) / (2 * 4 ^ 8))) := by
  obtain ⟨r,p,a⟩ := vacuum_exclusion h (show 0 < δ / (8*C) from by positivity)
  exact ⟨r,p,fun N β t b l s => (a N β t b s).1.trans (decay d u b l)⟩

end Paper.FermionFiber
end

/-! ## The hard cutoff retains a vanishing fraction of the smooth massless partition function -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

lemma rate_zero {ι : Type*} {l : Filter ι} {N : ι → ℕ+} (n : Tendsto (fun i => (N i).val) l atTop)
    {δ : ℝ} (d : δ < 4) :
    Tendsto (fun i => Real.exp (-(((N i).val:ℝ) ^ (4 - δ) / (2 * 4 ^ 8)))) l (𝓝 0) := by
  simp_rw [Real.exp_neg]
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp
    (Tendsto.atTop_div_const (by norm_num : (0:ℝ) < 2 * 4^8)
      ((tendsto_rpow_atTop (sub_pos.mpr d)).comp (tendsto_natCast_atTop_atTop.comp n))))

theorem vacuum_limit {ι : Type*} {l : Filter ι} {N : ι → ℕ+}
    {β t : ι → ℝ} {c : SU2 → ℝ} (h : IsCutoff c)
    (n : Tendsto (fun i => (N i).val) l atTop)
    (v : Tendsto t l (𝓝 0)) {C : ℝ} (u : 0 < C)
    (b : ∀ᶠ i in l, 0 ≤ β i ∧ β i ≤ C * Real.log ((N i).val:ℝ)) :
    Tendsto (fun i => expectation (β i) c
      ((hard (N i) (t i)).indicator (fun _ => (1:Grassmann (N i))))) l (𝓝 0) := by
  obtain ⟨r,p,a⟩ := rate h u (show (0:ℝ) < 1 from one_pos)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (rate_zero n (show (1:ℝ)<4 by norm_num)) (.of_forall fun i => norm_nonneg _) ?_
  filter_upwards [b,v.eventually (gt_mem_nhds p)] with i k d
  exact a _ _ _ k.1 k.2 d.le

theorem outside_limit {ι : Type*} {l : Filter ι} {N : ι → ℕ+}
    {β t : ι → ℝ} {c : SU2 → ℝ} (h : IsCutoff c)
    (n : Tendsto (fun i => (N i).val) l atTop)
    (v : Tendsto t l (𝓝 0)) {C : ℝ} (u : 0 < C)
    (b : ∀ᶠ i in l, 0 ≤ β i ∧ β i ≤ C * Real.log ((N i).val:ℝ)) :
    Tendsto (fun i => expectation (β i) c
      ((hard (N i) (t i))ᶜ.indicator (fun _ => (1:Grassmann (N i))))) l (𝓝 1) := by
  have e := (vacuum_limit h n v u b).const_sub (1:ℂ)
  rw [sub_zero] at e
  refine e.congr fun i => ?_
  obtain ⟨w,p⟩ := vacuum_sum (N:=N i) h (β i)
  have m := (hard_closed (N i) (t i)).measurableSet
  rw [event h _ _ m,event h _ _ m.compl]
  have s := integral_add_compl m w
  rw [← Complex.ofReal_one,← Complex.ofReal_sub]
  congr 1
  rw [sub_eq_iff_eq_add,←add_div,add_comm,s,div_self p.ne']

end Paper.FermionFiber
end

/-! ## Logarithmic coupling bound from the end of each block history -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

variable {L : ℕ} {x b : ℝ} {N : ℕ → ℕ+} {α : ℕ → ℝ}

lemma hat_large (g : 0 < b) : Tendsto (fun k : ℕ => x + k*b) atTop atTop :=
  tendsto_atTop_add_const_left atTop x (Tendsto.atTop_mul_const g tendsto_natCast_atTop_atTop)

lemma log_window (a : 1 < L) (g : 0 < b) (n : ∀ k, L^k ≤ (N k).val)
    (h : ∀ k, (x + k*b)/8 ≤ α k ∧ α k ≤ (x + k*b)/2) :
    0 < 4*b / Real.log L ∧
    ∀ᶠ k in atTop, 0 ≤ 4*α k ∧ 4*α k ≤ (4*b / Real.log L) * Real.log ((N k).val:ℝ) := by
  have m := Real.log_pos (show (1:ℝ) < L by exact_mod_cast a)
  refine ⟨by positivity,?_⟩
  have e : Tendsto (fun k : ℕ => (k:ℝ)*b) atTop atTop :=
    Tendsto.atTop_mul_const g tendsto_natCast_atTop_atTop
  filter_upwards [e.eventually_ge_atTop x,(hat_large (x:=x) g).eventually_ge_atTop 0] with k u v
  have t : (k:ℝ) * Real.log L ≤ Real.log ((N k).val:ℝ) := by
    rw [←Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast n k
  refine ⟨by linarith [(h k).1],?_⟩
  calc
    _ ≤ 4*b*k := by linarith [(h k).2]
    _ = 4*b / Real.log L * (k * Real.log L) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left t (by positivity)

/-- The bare coupling and the cutoff appearing in the support can both
vary with the depth. No compatibility between depths is needed. -/
theorem at_depth {c : SU2 → ℝ} (w : IsCutoff c)
    (a : 1 < L) (g : 0 < b) (n : ∀ k, L^k ≤ (N k).val)
    (h : ∀ k, (x + k*b)/8 ≤ α k ∧ α k ≤ (x + k*b)/2)
    (t : ℝ → ℝ) (e : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun k => expectation (4*α k) c
      ((hard (N k) (t (x+k*b))).indicator (fun _ => (1:Grassmann (N k))))) atTop (𝓝 0) := by
  have z := log_window a g n h
  exact vacuum_limit w (tendsto_atTop_mono n (tendsto_pow_atTop_atTop_of_one_lt a))
    (e.comp (hat_large g)) z.1 z.2

end Paper.FermionFiber
end

/-! ## Exclusion at the explicit pressure threshold and with the step 13 coupling bounds -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter YM YM.CF
open scoped Topology

/-- Substitute the formulas for the finest side, inverse coupling interval and
plaquette threshold. The period multiplier is allowed to depend on depth. -/
theorem flow_schedule {c : SU2 → ℝ} (w : IsCutoff c)
    (m : ℕ → ℕ+) (B L : ℕ+) (a : 1 < L.val) (x : ℝ) (α : ℕ → ℝ)
    (h : ∀ k : ℕ, (x + k * (SU.group.slopeConstant * Real.log L.val))/8 ≤ α k ∧
        α k ≤ (x + k * (SU.group.slopeConstant * Real.log L.val))/2) :
    Tendsto (fun k : ℕ =>
      expectation (4*α k) c
        ((hard (m k * L^k * 2 * B) (Pressure.temp (x + k * (SU.group.slopeConstant * Real.log L.val)))).indicator
          (fun _ => (1:Grassmann (m k * L^k * 2 * B))))) atTop (𝓝 0) := by
  have g : 0 < SU.group.slopeConstant * Real.log L.val := by
    have d := Real.log_pos (show (1:ℝ) < L.val by exact_mod_cast a)
    rw [Gauge.slopeConstant,Thera.hut_k]
    positivity
  have n (k : ℕ) : L.val^k ≤ (m k * L^k * 2 * B).val := by
    change L.val^k ≤ (m k).val * L.val^k * 2 * B.val
    exact ((Nat.le_mul_of_pos_left _ (m k).pos).trans
      (Nat.le_mul_of_pos_right _ (by decide : (0:ℕ)<2))).trans (Nat.le_mul_of_pos_right _ B.pos)
  exact at_depth w a g n h Pressure.temp (by simpa using Work.E09.radiusB_temp 0)

end Paper.FermionFiber
end
