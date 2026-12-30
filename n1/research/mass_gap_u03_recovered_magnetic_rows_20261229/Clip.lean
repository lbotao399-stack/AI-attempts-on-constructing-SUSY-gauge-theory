import HaarPatch

/-! Signed prefixes may have no common upper integrable bound. Truncate only for this limit argument. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {P : Set X} {F : ℕ → X → ℝ} {Y : ∀ x ∈ P, ℕ → ℝ}
variable {b m r δ : ℝ}

def clip (m r x : ℝ) := min m (max (-r) x)

theorem clip_norm (hm : 0 ≤ m) (hr : 0 ≤ r) (x : ℝ) :
    ‖clip m r x‖ ≤ m+r := by
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_min (by linarith) (le_trans (by linarith only [hm] : -(m+r) ≤ -r)
    (le_max_left _ _)),(min_le_left _ _).trans (le_add_of_nonneg_right hr)⟩

theorem clip_tendsto {f : ℕ → ℝ} (h : ∀ a < m, ∀ᶠ j in atTop, a < f j) (r : ℝ) :
    Tendsto (fun j => clip m r (f j)) atTop (𝓝 m) := by
  refine tendsto_order.mpr ⟨?_,fun _ g => Eventually.of_forall (fun _ =>
    lt_of_le_of_lt (min_le_left _ _) g)⟩
  intro a g
  exact (h a g).mono (fun j p => lt_min g (p.trans_le (le_max_right _ _)))

theorem clip_int {f : X → ℝ} (h : Integrable f μ) (m r : ℝ) :
    Integrable (fun x => clip m r (f x)) μ :=
  (integrable_const m).inf ((integrable_const (-r)).sup h)

theorem clip_limit (hf : ∀ j, IntegrableOn (F j) P μ)
    (hm : 0 ≤ m) (hr : 0 ≤ r)
    (h : ∀ᵐ x ∂μ.restrict P, ∀ a < m, ∀ᶠ j in atTop, a < F j x) :
    Tendsto (fun j => ∫ x in P, clip m r (F j x) ∂μ) atTop (𝓝 (μ.real P * m)) := by
  have t := tendsto_integral_of_dominated_convergence (μ:=μ.restrict P)
    (F:=fun j x => clip m r (F j x)) (f:=fun _ => m)
    (fun _ => m+r) (fun j => (clip_int (hf j) m r).aestronglyMeasurable)
    (integrable_const _) (fun j => Eventually.of_forall (fun _ => clip_norm hm hr _))
    (h.mono (fun x p => clip_tendsto p r))
  rw [setIntegral_const,smul_eq_mul] at t
  exact t

#print axioms XuGap.MagneticGrid.Recovered.clip
#print axioms XuGap.MagneticGrid.Recovered.clip_norm
#print axioms XuGap.MagneticGrid.Recovered.clip_tendsto
#print axioms XuGap.MagneticGrid.Recovered.clip_int
#print axioms XuGap.MagneticGrid.Recovered.clip_limit

end XuGap.MagneticGrid.Recovered
end
