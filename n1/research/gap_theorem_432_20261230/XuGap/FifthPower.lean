import XuGap.ScaledField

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

theorem FieldGrowth.fifth_band (w : FieldGrowth D 5 C m) (e : GapScale)
    {K : ℝ} (hk : 0 < K) :
    ‖fifth D e K‖ ≤ C * (1+K)^(5+m) := by
  have hr : 1 ≤ (e:ℝ)⁻¹ := (one_le_inv₀ e.property.1).mpr e.property.2
  have h := w.scaled (p := 5) (by norm_num) hr hk
  rw [show ((e:ℝ)⁻¹) ^ (5:ℝ) = (e:ℝ)⁻¹ ^ (5:ℕ) by
    exact Real.rpow_natCast (e:ℝ)⁻¹ 5,div_inv_eq_mul] at h
  exact h

variable {ι : Type*} [Fintype ι] [Nonempty ι]

end XuGap
