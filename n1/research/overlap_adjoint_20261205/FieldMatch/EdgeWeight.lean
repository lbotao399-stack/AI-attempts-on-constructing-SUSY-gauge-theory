import EdgePaste

/-! # Cancelling the two imaginary diameter endpoints before the maximum principle -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {z : ℂ} {r : ℝ}

def edgeWeight (r : ℝ) (n : ℕ) (z : ℂ) := (z^2 + (r:ℂ)^2)^n

theorem edgeWeight_norm (n : ℕ) (h : ‖z‖ = r) :
    ‖edgeWeight r n z‖ = (2*r*|z.re|)^n := by
  have hh : z^2 + (r:ℂ)^2 = z * (z + conj z) := by
    rw [mul_add, Complex.mul_conj, ← Complex.sq_norm, h, Complex.ofReal_pow, sq z]
  unfold edgeWeight
  rw [hh, norm_pow, norm_mul, Complex.add_conj, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2), h]
  ring

theorem edgeWeight_real (n : ℕ) (s : ℝ) :
    (r^2)^n ≤ ‖edgeWeight r n s‖ := by
  unfold edgeWeight
  rw [norm_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
    Complex.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (sq_nonneg r) (le_add_of_nonneg_left (sq_nonneg s)) n

theorem edge_bound (n : ℕ) (hr : 0 < r)
    (hf : ∀ z : ℂ, ‖z‖ ≤ r → DifferentiableAt ℂ f z)
    (hg : ∀ z : ℂ, ‖z‖ ≤ r → DifferentiableAt ℂ g z)
    (hh : ∀ z : ℂ, ‖z‖ = r → (2*r*|z.re|)^n * ‖f z - g z‖ ≤ C)
    {s : ℝ} (hs : |s| ≤ r) :
    (r^2)^n * ‖f s - g s‖ ≤ C := by
  let F := fun z : ℂ => edgeWeight r n z • (f z - g z)
  have hd : DifferentiableOn ℂ F (closure (ball 0 r)) := by
    intro z hz
    rw [closure_ball (0:ℂ) hr.ne', mem_closedBall, dist_zero_right] at hz
    have hw : DifferentiableAt ℂ (edgeWeight r n) z := by unfold edgeWeight; fun_prop
    exact (hw.smul ((hf z hz).sub (hg z hz))).differentiableWithinAt
  have hbd : ∀ z ∈ frontier (ball (0:ℂ) r), ‖F z‖ ≤ C := by
    rw [frontier_ball _ hr.ne']
    intro z hz
    rw [mem_sphere, dist_zero_right] at hz
    simpa only [F, norm_smul, edgeWeight_norm n hz] using hh z hz
  have hin : (s:ℂ) ∈ closure (ball (0:ℂ) r) := by
    simpa [closure_ball _ hr.ne', Complex.norm_real, Real.norm_eq_abs] using hs
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le
    isBounded_ball hd.diffContOnCl hbd hin
  unfold F at h
  rw [norm_smul] at h
  exact (mul_le_mul_of_nonneg_right (edgeWeight_real n s) (norm_nonneg _)).trans h

#print axioms XuGap.EnergyUnits.edgeWeight_norm
#print axioms XuGap.EnergyUnits.edgeWeight_real
#print axioms XuGap.EnergyUnits.edge_bound

end EnergyUnits
end XuGap
