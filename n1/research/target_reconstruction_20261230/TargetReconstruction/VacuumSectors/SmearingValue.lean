import TargetReconstruction.VacuumSectors.Nodes
import SchwartzKernel.Kernel

namespace TargetReconstruction.Donor
open MeasureTheory Filter GoT LatticeGap LatticeDag.Sectors SchwartzKernel
open scoped Topology SchwartzMap InnerProductSpace
noncomputable section

namespace Smearing

variable {ι : Type} [MeasurableSpace ι] {μ : Measure ι} {k : ℕ}

/-- The averaging identity includes integrability of the sector values. -/
def Average (μ : Measure ι) (L : ι → 𝓢(Fin k → E4, ℂ) →L[ℂ] ℂ)
    (R : Set ι → 𝓢(Fin k → E4, ℂ) →L[ℂ] ℂ) (P : 𝓢(Fin k → E4, ℂ)) : Prop :=
  Integrable (fun a => L a P) μ ∧ ∀ E, MeasurableSet E → ∫ a in E, L a P ∂μ = R E P

variable {L : ι → 𝓢(Fin k → E4, ℂ) →L[ℂ] ℂ} {R : Set ι → 𝓢(Fin k → E4, ℂ) →L[ℂ] ℂ}

/-- The averaging identity extends by linearity to the span. -/
theorem averageSpan {S : Set 𝓢(Fin k → E4, ℂ)} (h : ∀ P ∈ S, Average μ L R P)
    {P : 𝓢(Fin k → E4, ℂ)} (hP : P ∈ Submodule.span ℂ S) : Average μ L R P := by
  induction hP using Submodule.span_induction with
  | mem P hP => exact h P hP
  | zero => simp [Average]
  | add P Q _ _ x y =>
    simp only [Average, map_add]
    refine ⟨x.1.add y.1, fun E hE => ?_⟩
    rw [integral_add x.1.integrableOn y.1.integrableOn, x.2 E hE, y.2 E hE]
  | smul z P _ x =>
    simp only [Average, map_smul]
    refine ⟨x.1.smul z, fun E hE => ?_⟩
    rw [integral_smul, x.2 E hE]

/-- The common bound gives a constant integrable majorant along any approximating sequence. -/
theorem averageLimit [IsFiniteMeasure μ] {c : ℝ} {m : ℕ}
    (bd : ∀ᵐ a ∂μ, ∀ P, ‖L a P‖ ≤ c * sn m P)
    {u : ℕ → 𝓢(Fin k → E4, ℂ)} {P : 𝓢(Fin k → E4, ℂ)}
    (hu : ∀ n, Average μ L R (u n)) (lim : Tendsto u atTop (𝓝 P)) : Average μ L R P := by
  have t : Tendsto (fun n => c * sn m (u n)) atTop (𝓝 (c * sn m P)) :=
    tendsto_const_nhds.mul (((continuous_sn m).tendsto P).comp lim)
  obtain ⟨D, hD⟩ := t.bddAbove_range
  have b (n) : ∀ᵐ a ∂μ, ‖L a (u n)‖ ≤ D := bd.mono fun a ha => (ha _).trans (hD ⟨n, rfl⟩)
  have point (a) : Tendsto (fun n => L a (u n)) atTop (𝓝 (L a P)) :=
    ((L a).continuous.tendsto P).comp lim
  have ms : AEStronglyMeasurable (fun a => L a P) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hu n).1.aestronglyMeasurable) (Eventually.of_forall point)
  refine ⟨(integrable_const D).mono' ms (bd.mono fun a ha =>
    (ha P).trans (le_of_tendsto t (Eventually.of_forall fun n => hD ⟨n, rfl⟩))), fun E hE => ?_⟩
  have ti := tendsto_integral_of_dominated_convergence (fun _ : ι => D)
    (fun n => (hu n).1.aestronglyMeasurable.restrict (s := E)) (integrable_const D)
    (fun n => ae_restrict_of_ae (b n)) (Eventually.of_forall point)
  exact tendsto_nhds_unique ti ((((R E).continuous.tendsto P).comp lim).congr fun n => ((hu n).2 E hE).symm)

/-- Compactly supported products determine the averaging identity for all Schwartz functions. -/
theorem averageProducts [IsFiniteMeasure μ] {c : ℝ} {m : ℕ}
    (bd : ∀ᵐ a ∂μ, ∀ P, ‖L a P‖ ≤ c * sn m P)
    (prod : ∀ (f : Fin k → Test), (∀ i, HasCompactSupport (f i)) →
      ∀ P : 𝓢(Fin k → E4, ℂ), (∀ x, P x = ∏ j, f j (x j)) → Average μ L R P)
    (P : 𝓢(Fin k → E4, ℂ)) : Average μ L R P := by
  obtain ⟨u, hu, lim⟩ := mem_closure_iff_seq_limit.mp (products_dense E4 k P)
  refine averageLimit bd (fun n => averageSpan ?_ (hu n)) lim
  rintro Q ⟨f, hc, eq⟩
  exact prod f hc Q eq

end Smearing
end
end TargetReconstruction.Donor

