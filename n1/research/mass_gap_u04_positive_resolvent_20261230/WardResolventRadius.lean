import XuGap.WardResolventTangent

/-!
# Closed form of the radius and the finite-size correction
-/

noncomputable section
open XuGap.WardGram
namespace XuGap.WardResolvent

def probe (v : ℝ) := Real.sqrt (v / (1-v))

theorem probe_pos {v : ℝ} (hv : 0 < v) (hu : v < 1) :
    0 < probe v := Real.sqrt_pos.mpr (div_pos hv (sub_pos.mpr hu))

theorem exact_mix {v : ℝ} (hv : 0 < v) (hu : v < 1) :
    mix (probe v) = v := by
  rw [mix,probe,Real.sq_sqrt (div_pos hv (sub_pos.mpr hu)).le]
  have h : 0 < 1-v := sub_pos.mpr hu
  field_simp

theorem exact_mass (m t : ℝ) :
    testMass m t ^ 2 = m^2 + mix t * (1-m^2) := by
  rw [testMass,Real.sq_sqrt (by positivity)]
  exact (shifted_level _ _).symm

theorem first_shrink (k : ℕ) :
    shrink 1 ^ (2*k) = Real.exp (-(k:ℝ)) := by
  simp [shrink,series,← Real.exp_nat_mul]
  ring

theorem lower_radius {t : ℝ} (ht : 0 < t) :
    bottom 1 t ^ 2 = Real.exp (-1) * (mix t / 2) := by
  have h := first_shrink 1
  norm_num at h
  rw [bottom,mul_pow,Real.sq_sqrt (half_pos (mix_pos ht)).le,h]

theorem charge_cost (N : ℕ) (t : ℝ) :
    cost N t = Real.exp ((N:ℝ) * (Real.exp (-2) * mix t ^ 2) / 8) := by
  have h := first_shrink 2
  norm_num at h
  rw [cost,toll]
  norm_num [h]

theorem calibrated {v : ℝ} (hv : 0 < v) (hu : v < 1) (N : ℕ) (m : ℝ) :
    top (probe v) ^ 2 = v ∧
    bottom 1 (probe v) ^ 2 = Real.exp (-1) * (v/2) ∧
    testMass m (probe v) ^ 2 = m^2 + v * (1-m^2) ∧
    cost N (probe v) = Real.exp ((N:ℝ) * (Real.exp (-2) * v^2) / 8) := by
  rw [top_sq (probe_pos hv hu),lower_radius (probe_pos hv hu),exact_mass,charge_cost,
    exact_mix hv hu]
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms XuGap.WardResolvent.probe
#print axioms XuGap.WardResolvent.probe_pos
#print axioms XuGap.WardResolvent.exact_mix
#print axioms XuGap.WardResolvent.exact_mass
#print axioms XuGap.WardResolvent.first_shrink
#print axioms XuGap.WardResolvent.lower_radius
#print axioms XuGap.WardResolvent.charge_cost
#print axioms XuGap.WardResolvent.calibrated

end XuGap.WardResolvent
