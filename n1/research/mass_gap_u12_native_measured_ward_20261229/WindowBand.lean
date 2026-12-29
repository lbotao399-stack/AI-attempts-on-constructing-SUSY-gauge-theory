import XuGap.WindowScale

/-!
# Fixed physical edges and a slowly moving inner edge

Choose the inner radius as the square root of the comparison gain.
No conclusion is taken for an arbitrary decreasing edge.
-/

noncomputable section
open Filter Topology
namespace XuGap.Measured.Window

def gain (p : ℝ) (n : ℕ) := (1 + (n : ℝ))^(-p)
def inner (p : ℝ) (n : ℕ) := √(gain p n)
def band (B b p : ℝ) (n : ℕ) := B * (1 + b⁻¹) * gain p n

theorem gain_pos (p : ℝ) (n : ℕ) : 0 < gain p n := Real.rpow_pos_of_pos (by positivity) _

theorem gain_limit {p : ℝ} (hp : 0 < p) : Tendsto (gain p) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 + (n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left zero_le_one)
      tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop hp).comp h

theorem inner_pos (p : ℝ) (n : ℕ) : 0 < inner p n := Real.sqrt_pos.mpr (gain_pos p n)

theorem inner_limit {p : ℝ} (hp : 0 < p) : Tendsto (inner p) atTop (𝓝 0) := by
  simpa only [inner, Real.sqrt_zero] using (gain_limit hp).sqrt

theorem fixed_edge {p : ℝ} (hp : 0 < p) (B b : ℝ) :
    Tendsto (band B b p) atTop (𝓝 0) := by
  simpa only [band, mul_zero] using (gain_limit hp).const_mul (B * (1 + b⁻¹))

theorem inner_formula (B p : ℝ) (n : ℕ) :
    band B (inner p n) p n = B * (gain p n + inner p n) := by
  have he : (inner p n)⁻¹ * gain p n = inner p n := by
    calc
      _ = (inner p n)⁻¹ * (inner p n * inner p n) :=
        congrArg ((inner p n)⁻¹ * ·) (Real.mul_self_sqrt (gain_pos p n).le).symm
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (inner_pos p n).ne', one_mul]
  rw [band, mul_assoc, add_mul, one_mul, he]

theorem inner_edge {p : ℝ} (hp : 0 < p) (B : ℝ) :
    Tendsto (fun n => band B (inner p n) p n) atTop (𝓝 0) := by
  simpa only [inner_formula, add_zero, mul_zero] using
    ((gain_limit hp).add (inner_limit hp)).const_mul B

#print axioms XuGap.Measured.Window.gain
#print axioms XuGap.Measured.Window.inner
#print axioms XuGap.Measured.Window.band
#print axioms XuGap.Measured.Window.gain_pos
#print axioms XuGap.Measured.Window.gain_limit
#print axioms XuGap.Measured.Window.inner_pos
#print axioms XuGap.Measured.Window.inner_limit
#print axioms XuGap.Measured.Window.fixed_edge
#print axioms XuGap.Measured.Window.inner_formula
#print axioms XuGap.Measured.Window.inner_edge

end XuGap.Measured.Window
