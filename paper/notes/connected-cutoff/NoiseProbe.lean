import OrbitDominated
import KernelDensity

/-! # Haar L¹ tests evaluated on the gauge noise density -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
set_option maxHeartbeats 600000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.Tree MeasureTheory Filter
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open YM.Push.SectorMeasure (Chi)
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace ComplexOrder
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder

variable {N : Side} {f g : GaugeField (N*2) → ℂ}

def noiseProbe (f : GaugeField (N*2) → ℂ) (x : C(Pane N, ℝ)) :=
  ∫ s : Orbit N, x s.1 • f (readLinks s) ∂city N

theorem noiseProbe_zero (f : GaugeField (N*2) → ℂ) : noiseProbe f 0 = 0 := by
  simp [noiseProbe]

variable {a b : ℝ}

theorem noiseProbe_integrable (hf : Measurable f) (h1 : ∀ u, ‖f u‖ ≤ a) (x : C(Pane N, ℝ)) :
    Integrable (fun s : Orbit N => x s.1 • f (readLinks s)) (city N) := by
  have hi : Integrable (f ∘ readLinks) (city N) :=
    Integrable.of_bound (hf.comp (read_links_preserve N).measurable).aestronglyMeasurable
      a (ae_of_all _ fun s => h1 (readLinks s))
  exact hi.bdd_smul ‖x‖ (x.continuous.measurable.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun s => x.norm_coe_le_norm s.1)

theorem noiseProbe_dist_le (hf : Measurable f) (h1 : ∀ u, ‖f u‖ ≤ a)
    (hI : (∫ u, ‖f u‖ ∂gaugeMeasure (N*2)) ≤ 1) (x y : C(Pane N, ℝ)) :
    dist (noiseProbe f x) (noiseProbe f y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,noiseProbe,noiseProbe,
    ← integral_sub (noiseProbe_integrable hf h1 x) (noiseProbe_integrable hf h1 y)]
  have hi : Integrable (f ∘ readLinks) (city N) :=
    Integrable.of_bound (hf.comp (read_links_preserve N).measurable).aestronglyMeasurable
      a (ae_of_all _ fun s => h1 (readLinks s))
  refine (norm_integral_le_of_norm_le (hi.norm.const_mul ‖x - y‖) ?_).trans ?_
  · refine ae_of_all _ fun s => ?_
    rw [← sub_smul, norm_smul]
    exact mul_le_mul_of_nonneg_right ((x-y).norm_coe_le_norm s.1) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((integral_readLinks_real (N:=N) (fun u => ‖f u‖) hf.norm).le.trans hI)

theorem noiseProbe_sub (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ u, ‖f u‖ ≤ a) (hg1 : ∀ u, ‖g u‖ ≤ b) (x : C(Pane N, ℝ)) :
    noiseProbe (fun u => f u - g u) x = noiseProbe f x - noiseProbe g x := by
  unfold noiseProbe
  rw [← integral_sub (noiseProbe_integrable hf hf1 x) (noiseProbe_integrable hg hg1 x)]
  simp only [smul_sub]

end
end Paper.Occupied
