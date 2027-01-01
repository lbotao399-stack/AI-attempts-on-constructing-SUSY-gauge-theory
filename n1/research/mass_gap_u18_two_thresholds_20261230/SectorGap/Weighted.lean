import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A closed, weighted comparison, with no logarithm or partition divisor

The final coordinate of a reading approaches e A P. The use of
A P and a polynomial vanishing at both endpoints in the residual
prevents the absolute error test from imposing any extra restriction
at points outside the scope of LimitsAt.
-/

noncomputable section
open Set Filter Topology
namespace SectorGap.EnergyGrid

structure Reading where
  x : ℝ
  a : ℝ
  p : ℝ
  z : ℝ

variable {l r V η s C x A P Z e H : ℝ}

def residual (l r V η s C : ℝ) (t : Reading) : ℝ :=
  ((t.x-l) * (r-t.x) * (t.a*t.p)) *
    (s * t.z * t.a ^ (η/V) - C * (t.a*t.p))

theorem residual_zero (h : x = l ∨ x = r ∨ A = 0 ∨ P = 0) :
    residual l r V η s C ⟨x,A,P,Z⟩ = 0 := by
  rcases h with h|h|h|h <;> simp [residual,h]

theorem residual_limit {t : ℕ → Reading} (hv : 0 < V) (hη : 0 < η)
    (hx : Tendsto (fun j => (t j).x) atTop (𝓝 x))
    (ha : Tendsto (fun j => (t j).a) atTop (𝓝 A))
    (hp : Tendsto (fun j => (t j).p) atTop (𝓝 P))
    (hz : Tendsto (fun j => (t j).z) atTop (𝓝 Z)) :
    Tendsto (fun j => residual l r V η s C (t j)) atTop (𝓝 (residual l r V η s C ⟨x,A,P,Z⟩)) :=
  (((hx.sub_const l).mul (hx.const_sub r)).mul (ha.mul hp)).mul
    (((hz.const_mul s).mul (ha.rpow_const (.inr (div_pos hη hv).le))).sub ((ha.mul hp).const_mul C))

theorem residual_iff (hv : 0 < V) (hx : x ∈ Ioo l r) (hp : 0 < P)
    (ha : A = Real.exp (-(V * H))) :
    residual l r V η s C ⟨x,A,P,e*(A*P)⟩ ≤ 0 ↔ s*e ≤ C * Real.exp (η*H) := by
  have ap : 0 < A*P := mul_pos (ha.symm ▸ Real.exp_pos _) hp
  have gate := mul_pos (mul_pos (sub_pos.2 hx.1) (sub_pos.2 hx.2)) ap
  have power : A ^ (η / V) = (Real.exp (η*H))⁻¹ := by
    rw [ha,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,← Real.exp_neg]
    congr 1
    field_simp
    <;> ring
  have eq : s * (e * (A * P)) * A ^ (η / V) = (s*e / Real.exp (η*H)) * (A*P) := by
    rw [power,div_eq_mul_inv]
    ring
  change ((x-l)*(r-x)*(A*P)) * (s * (e * (A * P)) * A ^ (η/V) - C*(A*P)) ≤ 0 ↔ _
  rw [eq,← mul_zero ((x-l)*(r-x)*(A*P)),mul_le_mul_iff_of_pos_left gate,sub_nonpos,mul_le_mul_iff_of_pos_right ap,
    div_le_iff₀ (Real.exp_pos _)]

/-- Tilting the negative part by exp(-H) absorbs the tail already
controlled with exponent 1/2. -/
theorem high_deficit (hC : 0 < C) {ε : ℝ} (hε : 0 < ε)
    (large : 2 * Real.log (C / ε) ≤ H)
    (growth : |e| ≤ C * Real.exp ((1/2) * H)) :
    -e ≤ ε * Real.exp H := by
  have b : C / ε ≤ Real.exp ((1/2)*H) :=
    (Real.log_le_iff_le_exp (div_pos hC hε)).mp (by linarith)
  calc
    -e ≤ C * Real.exp ((1/2)*H) := (neg_le_abs _).trans growth
    _ ≤ (Real.exp ((1/2)*H) * ε) * Real.exp ((1/2)*H) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp b) (Real.exp_pos _).le
    _ = ε * Real.exp H := by
      rw [mul_comm _ ε,mul_assoc,← Real.exp_add,show (1:ℝ)/2*H+1/2*H=H by ring]

theorem low_deficit {M ε : ℝ} (floor : -M ≤ H) (hε : 0 < ε)
    (b : -e ≤ ε * Real.exp (-M)) : -e ≤ ε * Real.exp H :=
  b.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr floor) hε.le)

end SectorGap.EnergyGrid
#print axioms SectorGap.EnergyGrid.residual_limit
#print axioms SectorGap.EnergyGrid.residual_iff
#print axioms SectorGap.EnergyGrid.residual_zero
#print axioms SectorGap.EnergyGrid.high_deficit
#print axioms SectorGap.EnergyGrid.low_deficit
