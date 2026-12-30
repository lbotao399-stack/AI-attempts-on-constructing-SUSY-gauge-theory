import SectorFourth.Propagator

/-! The normalized propagator vanishes along any affine ray with nonzero drift. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate

def radius (n : ℕ) : ℝ := n + 1

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_limit : Tendsto (fun n => (radius n)⁻¹) atTop (𝓝 0) := by
  simpa only [one_div, radius] using tendsto_one_div_add_atTop_nhds_zero_nat

theorem scaling (c d : ℂ) (u x : ℝ) {r : ℝ} (hr : r ≠ 0) :
    (r:ℂ)^3 * entry c d (r*u) (r*x) = entry c d u x := by
  rw [entry,entry,mul_div_assoc']
  push_cast
  rw [show (r:ℂ)^3 * (c * (r*u) + d * (r*x)) = (r:ℂ)^4 * (c*u+d*x) by ring,
    show (((r:ℂ)*u)^2+((r:ℂ)*x)^2)^2 = (r:ℂ)^4 * ((u:ℂ)^2+(x:ℂ)^2)^2 by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr))

theorem entry_limit (c d : ℂ) {u x : ℕ → ℝ} {a b : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (hx : Tendsto x atTop (𝓝 b)) (h : a ≠ 0 ∨ b ≠ 0) :
    Tendsto (fun n => entry c d (u n) (x n)) atTop (𝓝 (entry c d a b)) := by
  have ht := (Complex.continuous_ofReal.tendsto _).comp hu
  have hz := (Complex.continuous_ofReal.tendsto _).comp hx
  have hp : 0 < a^2 + b^2 := by
    rcases h with ha|hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
  have hh := Complex.ofReal_ne_zero.mpr hp.ne'
  push_cast at hh
  exact ((ht.const_mul c).add (hz.const_mul d)).div (((ht.pow 2).add (hz.pow 2)).pow 2)
    (pow_ne_zero _ hh)

theorem affine_decay (c d : ℂ) (a b v : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    Tendsto (fun n => entry c d (radius n*a+v) (radius n*b)) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => (radius n)⁻¹*(radius n*a+v)) atTop (𝓝 a) := by
    have l := (radius_limit.mul_const v).const_add a
    rw [zero_mul,add_zero] at l
    exact l.congr fun n => by rw [mul_add, inv_mul_cancel_left₀ (radius_pos n).ne']
  have hx : Tendsto (fun n => (radius n)⁻¹*(radius n*b)) atTop (𝓝 b) :=
    tendsto_const_nhds.congr fun n => (inv_mul_cancel_left₀ (radius_pos n).ne' b).symm
  have hl := (((Complex.continuous_ofReal.tendsto _).comp radius_limit).pow 3).mul
    (entry_limit c d hu hx h)
  simp only [Complex.ofReal_zero,zero_pow (by decide : 3 ≠ 0),zero_mul] at hl
  exact hl.congr fun n => scaling _ _ _ _ (inv_ne_zero (radius_pos n).ne')

#print axioms SectorFourth.radius
#print axioms SectorFourth.radius_pos
#print axioms SectorFourth.radius_limit
#print axioms SectorFourth.scaling
#print axioms SectorFourth.entry_limit
#print axioms SectorFourth.affine_decay

end SectorFourth
end
