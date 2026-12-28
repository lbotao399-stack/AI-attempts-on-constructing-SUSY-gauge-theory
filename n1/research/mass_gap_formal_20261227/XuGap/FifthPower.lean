import XuGap.ScaledField
import XuGap.Ward

/-!
# Changing units at the physical exponent five

The shell bound is only required below unit energy. Every fixed
spectral band in the new units eventually enters that interval, but
the column estimates have to hold on *all* bands at the same time.
-/
noncomputable section
open Filter Topology Set
namespace XuGap

abbrev GapScale := Set.Ioc (0:ℝ) 1

def lowScales : Filter GapScale := Filter.comap Subtype.val (𝓝[>] (0:ℝ))

theorem lowScales_tendsto : Tendsto (fun e : GapScale => (e : ℝ)) lowScales (𝓝[>] 0) :=
  tendsto_comap

theorem lowScales_mul {K : ℝ} (hk : 0 < K) :
    Tendsto (fun e : GapScale => K * (e : ℝ)) lowScales (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Eventually.of_forall fun e => mul_pos hk e.property.1⟩
  simpa using (lowScales_tendsto.mono_right nhdsWithin_le_nhds).const_mul K

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : ℝ → H →L[ℂ] H} {Ω : H} {C : ℝ} {m : ℕ}

def fifth (D : ℝ → H →L[ℂ] H) (e : GapScale) (K : ℝ) :=
  ((↑((e : ℝ)⁻¹ ^ (5:ℕ)) : ℂ)) • D (K * e)

def StrictVacuum (D : ℝ → H →L[ℂ] H) (Ω : H) : Prop :=
  Tendsto (fun E : ℝ => ‖D E Ω‖ / E^5) (𝓝[>] 0) (𝓝 0)

theorem fifth_norm (D : ℝ → H →L[ℂ] H) (e : GapScale) (K : ℝ) :
    ‖fifth D e K‖ = ‖D (K * e)‖ / (e:ℝ)^5 := by
  have h := e.property.1
  rw [fifth,norm_smul (↑((e : ℝ)⁻¹ ^ (5:ℕ)) : ℂ) (D (K * e)),
    Complex.norm_real,Real.norm_of_nonneg (by positivity),
    inv_pow,div_eq_mul_inv,mul_comm]

theorem StrictVacuum.fixed (h : StrictVacuum D Ω) {K : ℝ} (hk : 0 < K) :
    Tendsto (fun e : GapScale => ‖fifth D e K Ω‖) lowScales (𝓝 0) := by
  have hu := (Tendsto.comp h (lowScales_mul hk)).const_mul (K^5)
  rw [mul_zero] at hu
  refine hu.congr' (Eventually.of_forall fun e => ?_)
  have hp := e.property.1
  simp only [Function.comp_apply,fifth,ContinuousLinearMap.smul_apply,norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ (e:ℝ)⁻¹ ^ (5:ℕ) by positivity)]
  field_simp
  ring

theorem FieldGrowth.fifth_band (w : FieldGrowth D 5 C m) (e : GapScale)
    {K : ℝ} (hk : 0 < K) :
    ‖fifth D e K‖ ≤ C * (1+K)^(5+m) := by
  have hr : 1 ≤ (e:ℝ)⁻¹ := (one_le_inv₀ e.property.1).mpr e.property.2
  have h := w.scaled (p := 5) (by norm_num) hr hk
  rw [show ((e:ℝ)⁻¹) ^ (5:ℝ) = (e:ℝ)⁻¹ ^ (5:ℕ) by
    simpa using Real.rpow_natCast (e:ℝ)⁻¹ 5,div_inv_eq_mul] at h
  exact h

def fifthConstant (C : ℝ) (m : ℕ) := C * 2^(5+m)

theorem fifthConstant_nonneg (hc : 0 ≤ C) (m : ℕ) : 0 ≤ fifthConstant C m :=
  mul_nonneg hc (by positivity)

theorem FieldGrowth.fifth_blocks (w : FieldGrowth D 5 C m) (e : GapScale) (j k : ℕ) :
    ‖fifth D e (1+(j:ℝ)+k)‖ ≤ fifthConstant C m * (1+(j:ℝ)+k)^(5+m) := by
  refine (w.fifth_band e (by positivity)).trans ?_
  rw [fifthConstant, mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ w.constant
  apply pow_le_pow_left₀ (by positivity)
  linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]

theorem fifth_small (h : Tendsto (fun e => fifth D e 1) lowScales (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ E in 𝓝[>] (0:ℝ), ‖D E‖ ≤ δ * E^5 := by
  have he := eventually_comap.mp (Metric.tendsto_nhds.mp h δ hd)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),he] with E hE hb
  specialize hb ⟨E,hE⟩ rfl
  rw [dist_zero_right,fifth_norm,one_mul] at hb
  exact (div_le_iff₀ (pow_pos hE.1 5)).mp hb.le

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem fifth_all {A : ι → ℝ → H →L[ℂ] H}
    (h : ∀ i, Tendsto (fun e => fifth (A i) e 1) lowScales (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ E in 𝓝[>] (0:ℝ), magnitude A E ≤ δ * E^5 := by
  filter_upwards [eventually_all.mpr (fun i => fifth_small (h i) hd)] with E he
  exact Finset.sup'_le _ _ (fun i _ => he i)

theorem fifth_bootstrap {A : ι → ℝ → H →L[ℂ] H}
    (h : ∀ i, Tendsto (fun e => fifth (A i) e 1) lowScales (𝓝 0))
    {e₀ : ℝ} (he : 0 < e₀) (δ : ℝ) (hd : 0 < δ) :
    ∃ e, 0 < e ∧ e ≤ e₀ ∧ magnitude A e ≤ δ * e^5 := by
  obtain ⟨e,he',hd'⟩ := ((fifth_all h hd).and (Ioc_mem_nhdsGT he)).exists
  exact ⟨e,hd'.1,hd'.2,he'⟩

#print axioms XuGap.lowScales_tendsto
#print axioms XuGap.lowScales_mul
#print axioms XuGap.fifth_norm
#print axioms XuGap.StrictVacuum.fixed
#print axioms XuGap.FieldGrowth.fifth_band
#print axioms XuGap.fifthConstant_nonneg
#print axioms XuGap.FieldGrowth.fifth_blocks
#print axioms XuGap.fifth_small
#print axioms XuGap.fifth_all
#print axioms XuGap.fifth_bootstrap

end XuGap
