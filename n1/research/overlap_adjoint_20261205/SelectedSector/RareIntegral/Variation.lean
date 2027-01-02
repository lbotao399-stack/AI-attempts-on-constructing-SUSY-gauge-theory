import RareIntegral.Measured

/-! Center prices share one reserve across all exits. Off-center domination may spend a finite constant, which does not enter the centered Gaussian bill. -/
namespace XuGap.RareIntegral
noncomputable section
open scoped BigOperators

open Filter Topology MeasureTheory
open WickJets (priced)
open ProtectedIntegral (Form amplitude)
open scoped ContDiff
open Classical
variable {k N : ℕ} {R D A B L : ℝ} {z w : ℂ} {v : Fin k → Fin 3 → ℝ}
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    {x : E} {S : Set (I → ℝ)}
    (m : Form) (ok : Prop) (z : S → ℂ) (W : S → E → ℂ) (Z : S → E → Fin k → Fin 3 → ℝ)
    (mz : Measurable z) (mw : ∀ w, Measurable (fun y => W y w))
    (mv : ∀ w j, Measurable (fun y => Z y w j))
    (hr : 0 < R) (ha : 0 ≤ A) (hd : 0 ≤ D) (hl : 0 ≤ L) (hb : 0 ≤ B)
    (cap : ∀ y, m = .exponent → ‖z y‖ ≤ B)
    (p : ∀ᶠ w in 𝓝 x, ∀ y j, HeldChart.speed N w A D (fun r => Z y r j))
    (q : ∀ᶠ w in 𝓝 x, ∀ y, priced N w L 1 (W y))

def cost (d k N : ℕ) (m : Form) (R A D L B : ℝ) :=
  speed m N k R A D L B * (2*divisor d k)

include hr ha hd hl hb in
theorem cost_le (d k N : ℕ) : speed m N k R A D L B ≤ cost d k N m R A D L B :=
  le_mul_of_one_le_right (speed_nn hr ha hd hl hb m N k) (by linarith [divisor_one d k])

include mz mw mv hr ha hd hl hb cap p q in
theorem variation (d : ℕ) (b : Choice k) :
    KernelJets.Variation N x (cost d k N m R A D L B)
      (fun y => amplitude m (z y) * allowance d m ok R (Z y x) b)
      (fun y w => branch m ok R (z y) (W y w) (Z y w) b) := by
  have l := cost_le m hr ha hd hl hb d k N
  have h := speed_nn hr ha hd hl hb m N k
  have g := h.trans l
  have r (y) := mul_nonneg (ProtectedIntegral.amplitude_nn m (z y))
    (allowance_nn (R:=R) (v:=Z y x) d m ok b)
  refine ⟨g,r,measurable m ok z W Z mz mw mv R b,fun y => ?_,fun δ hδ => ?_⟩
  · have a := coarse hr ha hd hl hb (p.self_of_nhds y) (q.self_of_nhds y) m ok b (cap y)
    have e := a.shrink (sharpen d m ok b (q.self_of_nhds y).value) h l
      (by rw [cost,mul_assoc]; exact mul_le_mul_of_nonneg_left (paid d m ok b) h)
    exact e.enlarge g (le_mul_of_one_le_right g (KernelJets.energy_one _)) (r y) le_rfl
  have dp := divisor_pos d k
  refine ⟨_,2*divisor d k,h,by positivity,?_⟩
  filter_upwards [p,q] with w v u y
  have a := coarse hr ha hd hl hb (v y) (u y) m ok b (cap y)
  have nn := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (ProtectedIntegral.amplitude_nn m (z y))
  refine a.enlarge h (le_mul_of_one_le_right h (KernelJets.energy_one _)) nn ?_
  have e := KernelJets.energy_pos y.val
  exact (paid d m ok b).trans (le_mul_of_one_le_right
    (mul_nonneg (by positivity) (r y)) (Real.one_le_exp (by positivity)))

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.cost
#print axioms XuGap.RareIntegral.cost_le
#print axioms XuGap.RareIntegral.variation
