import TimeForms.Direction

/-! The real directional integral is positive for a suitable ordered product test. -/
noncomputable section
namespace TimeForms
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}
variable {K : Set ℝ} {f : Fin k → Test} {A : Fin k → Label} {d : Fin k → ℝ}
variable {x : Fin k → E4} {ε : ℝ}

theorem detect (a : FieldNodes.PointClauses S P o) (h : chron x)
    (c : ℂ) (hε : 0 < ε) (u : ∀ y ∈ Metric.ball x ε, chron y ∧ 0 < (c * P k y A).re) :
    TimeOrdered (fun j => localTest (x j) hε) ∧
    0 < (c * S k A (fun j => localTest (x j) hε)).re := by
  have h₀ := near_time hε (fun y e => (u y e).1)
  let g := fun y => c * (P k y A * localProduct x hε y)
  have b : Integrable g :=
    (FieldNodes.kernel_integrable a A h₀).const_mul c
  refine ⟨h₀,?_⟩
  rw [a.kernel k _ _ h₀,← integral_const_mul]
  change 0 < Complex.reCLM (∫ y, g y)
  rw [← Complex.reCLM.integral_comp_comm b]
  have n : 0 ≤ fun y => Complex.reCLM (g y) := by
    intro y
    change 0 ≤ (c * (P k y A * localProduct x hε y)).re
    by_cases e : localProduct x hε y = 0
    · simp [e]
    obtain ⟨r,hr,he⟩ := localProduct_nonneg x y hε
    rw [← mul_assoc,he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_nonneg (u y (localProduct_in hε e)).2.le hr
  apply (integral_pos_iff_support_of_nonneg n b.re).mpr
  have f : ContinuousAt (fun y => (g y).re) x := by
    apply Complex.continuous_re.continuousAt.comp
    exact continuousAt_const.mul ((h.point a A).mul (Continuous.continuousAt
      (continuous_finset_prod _ fun j _ =>
        (localTest (x j) hε).continuous.comp (continuous_apply j))))
  have z : 0 < (g x).re := by
    simpa only [g, localProduct_center,mul_one] using (u x (Metric.mem_ball_self hε)).2
  exact volume.measure_pos_of_mem_nhds ((f.eventually (lt_mem_nhds z)).mono fun _ e => e.ne')

#print axioms TimeForms.detect

end TimeForms
end
