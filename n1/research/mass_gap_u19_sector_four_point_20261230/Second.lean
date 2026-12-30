import SectorFourth.Variance

/-! The error integral tends to zero from two ordinary mixture observations. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
variable {l : Block T} {w : ℕ → Block T} {z : ℂ}

def MomentLimit (T : Theory) (w : ℕ → Block T) (z : ℂ) : Prop :=
  (∀ n, bounded (w n)) ∧
    Tendsto (fun n => vev T (w n)) atTop (𝓝 z) ∧
    Tendsto (fun n => (vev T (square T (w n))).re) atTop (𝓝 (‖z‖^2))

theorem MomentLimit.loss (h : MomentLimit T w z) :
    Tendsto (fun n => err T (w n) z) atTop (𝓝 0) := by
  have h₁ := h.2.2.add (tendsto_const_nhds (x := ‖z‖^2))
  have h₂ := (Complex.continuous_re.continuousAt.tendsto.comp
    (h.2.1.mul_const (conj z))).const_mul (2:ℝ)
  have he : ‖z‖^2 + ‖z‖^2 - 2 * (z * conj z).re = 0 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    ring
  exact he ▸ h₁.sub h₂

theorem err_integrable (h : Decomposes D) (hl : bounded l) (z : ℂ) :
    Integrable (fun a => ‖vev (D.F a).theory l - z‖^2) D.μ := by
  haveI := D.prob
  apply (avg_err h hl z).1.mono'
  · exact (continuous_pow 2).comp_aestronglyMeasurable
      (((h.average l hl).1.sub (integrable_const z)).aestronglyMeasurable.norm)
  · filter_upwards [h.operators] with a ha
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact controls ha.fields l z

theorem MomentLimit.l2 (h : MomentLimit T w z) (hd : Decomposes D) :
    Tendsto (fun n => ∫ a, ‖vev (D.F a).theory (w n) - z‖^2 ∂D.μ) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) h.loss
  rw [← (avg_err hd (h.1 n) z).2]
  apply integral_mono_ae (err_integrable hd (h.1 n) z) (avg_err hd (h.1 n) z).1
  filter_upwards [hd.operators] with a ha
  exact controls ha.fields (w n) z

#print axioms SectorFourth.MomentLimit
#print axioms SectorFourth.MomentLimit.loss
#print axioms SectorFourth.err_integrable
#print axioms SectorFourth.MomentLimit.l2

end SectorFourth
end
