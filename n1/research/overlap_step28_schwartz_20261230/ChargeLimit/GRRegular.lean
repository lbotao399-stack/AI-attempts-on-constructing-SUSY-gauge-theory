import ChargeLimit.GRReference

/-! All the real-wave determinants are nonvanishing for small real amplitude, with twice continuously differentiable relative logarithms. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.RealWave

open Matrix
open FiniteDet
variable {i j : Fin 4} {h m t : ℝ} {d : ℤ} {c : Root} {N : ℕ+}
open scoped ComplexConjugate
open Screening (mesh tone rootOf phaseOf)
open Infrared (z)
variable {a b : Fin 4} {w : Space}
open Screening (Sites part shape)
variable {x : Lattice N} {s : Bool}

lemma continuous_path (s : Bool) : Tendsto (pathAt s) (𝓝 0) (𝓝 0) := by
  simpa only [pathAt,zero_smul] using! (travel (direction s) 0).continuousAt.tendsto

theorem regular (N : ℕ+) (i j : Fin 4) (hh : h ≠ 0) (d : ℤ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ s c,
      (G (site N j d s) i c h t).det ≠ 0 ∧ (Q (site N j d s) i c h t).det ≠ 0 := by
  refine eventually_all.mpr fun s => eventually_all.mpr fun c => ?_
  simp only [← scalar_eq,← tensor_eq]
  obtain ⟨a,b⟩ := nonzero N c i j hh d
  exact (continuous_path s).eventually (((scalar_s N c i j h d).det.continuousAt.eventually_ne a).and
    ((tensor_s N c i j hh d).det.continuousAt.eventually_ne b))

lemma twice_energy (N : ℕ+) (i j : Fin 4) (hh : h ≠ 0) (d : ℤ) (s : Bool) :
    ContDiffAt ℝ 2 (energy (site N j d s) i h) 0 := by
  rw [energy_eq]
  have hs : ContDiffAt ℝ 2 (generating N i j h d) ((0:ℝ) • direction s) := by
    rw [zero_smul]
    exact (smooth N i j hh d).restrict_scalars ℝ
  have ht : ContDiffAt ℝ 2 (fun t : ℝ => t • direction s) 0 := by fun_prop
  exact Complex.reCLM.contDiff.contDiffAt.comp _ (hs.comp (f:=fun t : ℝ => t • direction s) 0 ht)

end ChargeLimit.VectorLoop.RealWave
