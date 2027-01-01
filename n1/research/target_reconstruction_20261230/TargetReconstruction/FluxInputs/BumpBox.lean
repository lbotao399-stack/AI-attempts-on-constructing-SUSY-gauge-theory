import TargetReconstruction.FluxInputs.Nodes
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

namespace TargetReconstruction.Flux.Bump
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff
noncomputable section

abbrev Coord := Fin 4 → ℝ

/-- The coordinate cube has half side length `r`. -/
def cube (n : ℕ) (r : ℝ) := Set.Icc (fun _ : Fin n => -r) (fun _ => r)

/-- Coordinates relative to the center `c` give a point of Euclidean space. -/
def point (c : Space) (y : Coord) : Space := c + WithLp.toLp 2 y

/-- The divergence is the sum of the diagonal derivatives. -/
def div (F : Fin 4 → Space → ℂ) (p : Space) : ℂ :=
  ∑ i, fderiv ℝ (F i) p (EuclideanSpace.single i 1)

variable {F : Fin 4 → Space → ℂ} {r : ℝ}

/-- Each directional derivative is integrable for a smooth compactly supported function. -/
theorem deriv_integrable {g : Space → ℂ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (v : Space) :
    Integrable (fun p => fderiv ℝ g p v) := by
  exact ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hc.fderiv_apply ℝ v)

/-- Integration by parts against one gives zero for a total derivative. -/
theorem deriv_zero {g : Space → ℂ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (v : Space) :
    (∫ p, fderiv ℝ g p v) = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => (1 : ℂ)) (g := g) (v := v)
    (by simp) (by simpa using deriv_integrable hg hc v)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    (fun _ _ => differentiableAt_const _) (fun p _ => hg.differentiable (by simp) p)
  simpa using h

/-- The integral of a compactly supported divergence vanishes. -/
theorem div_zero (hf : ∀ i, ContDiff ℝ ∞ (F i)) (hc : ∀ i, HasCompactSupport (F i)) :
    Integrable (div F) ∧ (∫ p, div F p) = 0 := by
  unfold div
  constructor
  · exact integrable_finsetSum _ fun i _ => deriv_integrable (hf i) (hc i) _
  rw [integral_finsetSum _ fun i _ => deriv_integrable (hf i) (hc i) _]
  exact Finset.sum_eq_zero fun i _ => deriv_zero (hf i) (hc i) _

/-- Centered Euclidean coordinates preserve the volume integral. -/
theorem integral_point (g : Space → ℂ) (c : Space) :
    (∫ y : Coord, g (point c y)) = ∫ p, g p := by
  have he : MeasurableEmbedding (@WithLp.toLp 2 Coord) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toHomeomorph.measurableEmbedding
  exact ((PiLp.volume_preserving_toLp (Fin 4)).integral_comp he
    (fun p => g (c + p))).trans (integral_add_left_eq_self g c)

/-- The box theorem in centered coordinates integrates the difference between opposite faces. -/
theorem box (hf : ∀ i, ContDiff ℝ ∞ (F i)) (c : Space) (hr : 0 < r) :
    (∫ y in cube 4 r, div F (point c y)) =
      ∑ i : Fin 4, ∫ z in cube 3 r,
        (F i (point c (i.insertNth r z)) - F i (point c (i.insertNth (-r) z))) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
  have hd (y : Coord) : HasFDerivAt (point c) L.toContinuousLinearMap y :=
    L.hasFDerivAt.const_add c
  have hp : Continuous (point c) := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  have hcont : Continuous (fun y => div F (point c y)) := by
    unfold div
    exact continuous_finsetSum _ fun i _ =>
      (((hf i).continuous_fderiv (by simp)).comp hp).clm_apply continuous_const
  have h := integral_divergence_of_hasFDerivAt_off_countable' (n := 3)
    (fun _ => -r) (fun _ => r) (fun _ => neg_le_self hr.le)
    (fun i => F i ∘ point c)
    (fun i y => (fderiv ℝ (F i) (point c y)).comp L.toContinuousLinearMap)
    ∅ Set.countable_empty (fun i => ((hf i).continuous.comp hp).continuousOn)
    (fun y _ i => (((hf i).differentiable (by simp) _).hasFDerivAt.comp y (hd y)))
    (hcont.continuousOn.integrableOn_compact isCompact_Icc)
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  have hi (a : ℝ) : IntegrableOn (fun z : Fin 3 → ℝ => F i (point c (i.insertNth a z)))
      (cube 3 r) := by
    have hz : Continuous (fun z : Fin 3 → ℝ => (i.insertNth a z : Coord)) :=
      Continuous.finInsertNth i continuous_const continuous_id
    exact ((hf i).continuous.comp (hp.comp hz)).continuousOn.integrableOn_compact isCompact_Icc
  exact (integral_sub (hi r) (hi (-r))).symm

/-- A density agreeing with a divergence outside the cube gives the negative inner flux. -/
theorem exterior (hf : ∀ i, ContDiff ℝ ∞ (F i)) (hc : ∀ i, HasCompactSupport (F i))
    (c : Space) (hr : 0 < r) {d : Space → ℂ} (hi : Integrable d)
    (hin : ∀ y ∈ cube 4 r, d (point c y) = 0)
    (hout : ∀ y ∉ cube 4 r, div F (point c y) = d (point c y)) :
    -(∫ p, d p) = ∑ i : Fin 4, ∫ z in cube 3 r,
      (F i (point c (i.insertNth r z)) - F i (point c (i.insertNth (-r) z))) := by
  obtain ⟨hd, hz⟩ := div_zero hf hc
  rw [← box hf c hr]
  calc
    _ = ∫ p, div F p - d p := by rw [integral_sub hd hi, hz, zero_sub]
    _ = ∫ y : Coord, div F (point c y) - d (point c y) :=
      (integral_point (fun p => div F p - d p) c).symm
    _ = ∫ y in cube 4 r, div F (point c y) - d (point c y) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => sub_eq_zero.mpr (hout y hy)).symm
    _ = _ := setIntegral_congr_fun measurableSet_Icc fun y hy => by rw [hin y hy, sub_zero]

end
end TargetReconstruction.Flux.Bump
