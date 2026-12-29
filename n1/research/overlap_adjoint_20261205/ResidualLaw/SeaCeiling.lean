import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Both integer ceilings of the prescribed terminal plateau. -/
noncomputable section
open Filter Real Topology
namespace XuGap
set_option maxHeartbeats 2600000
variable {θ L : ℝ}


def sea_u (θ : ℝ) (N : ℕ) : ℕ := ⌈(N:ℝ)^θ⌉₊
def sea_v (θ : ℝ) (N : ℕ) : ℕ := ⌈Real.sqrt (sea_u θ N : ℝ)⌉₊
def sea_rho (L θ : ℝ) (N : ℕ) : ℝ := L ^ (-(sea_v θ N : ℝ))
def sea_spacing (L a : ℝ) (s N : ℕ) : ℝ := a * L ^ ((s:ℝ) - (N:ℝ))

theorem sea_ceiling_low (θ : ℝ) (N : ℕ) : (N:ℝ)^(θ/2) ≤ (sea_v θ N : ℝ) := by
  have a : (N:ℝ)^θ ≤ (sea_u θ N:ℝ) := Nat.le_ceil _
  refine le_trans ?_ (Nat.le_ceil (Real.sqrt (sea_u θ N : ℝ)))
  rw [show θ/2 = θ*(1/2) by ring,Real.rpow_mul (Nat.cast_nonneg _),← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt a

theorem sea_ceiling_high (hθ : θ < 1) (N : ℕ) (hn : 1 ≤ (N:ℝ)) :
    (sea_u θ N:ℝ) ≤ N ∧ (sea_v θ N:ℝ) < Real.sqrt (sea_u θ N : ℝ) + 1 := by
  have a : sea_u θ N ≤ N := Nat.ceil_le.mpr
    ((Real.rpow_le_rpow_of_exponent_le hn hθ.le).trans_eq (Real.rpow_one _))
  exact ⟨Nat.cast_le.mpr a,Nat.ceil_lt_add_one (Real.sqrt_nonneg _)⟩

theorem sea_v_large (ht : 0 < θ) :
    Tendsto (fun N => (sea_v θ N : ℝ)) atTop atTop :=
  tendsto_atTop_mono (sea_ceiling_low θ)
    ((tendsto_rpow_atTop (by positivity : 0 < θ/2)).comp tendsto_natCast_atTop_atTop)

theorem sea_ceil_cost (ht : 0 < θ) (hθ : θ < 1) {c : ℝ} (hc : 0 < c) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      (K+1) * (sea_v θ N:ℝ) ≤ c * (sea_u θ N:ℝ) ∧
      (K+1) * (sea_v θ N:ℝ) ≤ c * (N:ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (sea_v_large ht).eventually (eventually_ge_atTop 2),
    (sea_v_large ht).eventually (eventually_ge_atTop (4*(K+1)/c))] with N hN h2 hK
  obtain ⟨hu,hv⟩ := sea_ceiling_high hθ N (by exact_mod_cast hN)
  have a : (sea_v θ N:ℝ)^2 ≤ 4 * (sea_u θ N:ℝ) := by
    have h : (sea_v θ N:ℝ) ≤ 2 * Real.sqrt (sea_u θ N:ℝ) := by linarith
    have p := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at p
    norm_num at p
    exact p
  have b : (K+1)*(sea_v θ N:ℝ) ≤ c*(sea_u θ N:ℝ) := by
    have e := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hK) (Nat.cast_nonneg (sea_v θ N))
    nlinarith [mul_le_mul_of_nonneg_left a hc.le]
  exact ⟨b,b.trans (mul_le_mul_of_nonneg_left hu hc.le)⟩

#print axioms XuGap.sea_u
#print axioms XuGap.sea_v
#print axioms XuGap.sea_rho
#print axioms XuGap.sea_spacing
#print axioms XuGap.sea_ceiling_low
#print axioms XuGap.sea_ceiling_high
#print axioms XuGap.sea_v_large
#print axioms XuGap.sea_ceil_cost
end XuGap
