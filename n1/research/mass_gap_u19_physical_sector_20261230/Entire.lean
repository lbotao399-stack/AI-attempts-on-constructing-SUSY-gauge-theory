import PhysicalSector.Continuity

/-! All coupling derivatives as integrals of the original, undivided
words. The formula uses the signed vacuum factor also at zero mass. -/
noncomputable section
open MeasureTheory LatticeGap LatticeDag.Energy
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open XuGap.ActualU1SourceWellDefinedU01 XuGap.ActualU1AdmittedPolarityU01
namespace PhysicalSector
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem weighted_derivatives (p : Config n → Site n → Fin 4 → Fin 4 → Mat2)
    (hp : ∀ x μ ν, Continuous (fun U => p U x μ ν)) (f : Config n → ℂ)
    (hf : Continuous (fun U => (∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4,
      if μ < ν then (collar (p U x μ ν) : ℂ) else 1) * f U)) :
    let w (β : ℂ) (U : Config n) := (∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4,
      if μ < ν then weightC β (p U x μ ν) else 1) * f U
    let Z (β : ℂ) := ∫ U, w β U ∂linkMeasure n
    Differentiable ℂ Z ∧ ∀ (k : ℕ) (β : ℂ),
      Integrable (fun U => coefficient p U ^ k * w β U) (linkMeasure n) ∧
      iteratedDeriv k Z β = ∫ U, coefficient p U ^ k * w β U ∂linkMeasure n := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  let g (U : Config n) := (∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4,
    if μ < ν then (collar (p U x μ ν) : ℂ) else 1) * f U
  have hg : Integrable g (linkMeasure n) := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have c := coefficient_continuous p hp
  intro w Z
  have e (β : ℂ) (U : Config n) : w β U = Complex.exp (β * coefficient p U) * g U := by
    unfold w g
    rw [weight_split p, mul_assoc]
  have z : Z = fun β => ∫ U, Complex.exp (β * coefficient p U) * g U ∂linkMeasure n := by
    unfold Z
    simp_rw [e]
  rw [z]
  refine ⟨fun β => (exponential_derivative c hg β).differentiableAt, fun k β => ?_⟩
  have m (U : Config n) : coefficient p U ^ k * w β U =
      Complex.exp (β * coefficient p U) * (coefficient p U ^ k * g U) := by rw [e, mul_left_comm]
  simp_rw [m]
  exact integral_derivatives c hg k β

theorem actual_derivatives (n : ℕ) [NeZero n] :
    Differentiable ℂ (zA n) ∧ Differentiable ℂ (zP n) ∧
    ∀ (k : ℕ) (β : ℂ),
      let p (U : Config n) (x : Site n) (μ ν : Fin 4) :=
        plaquette (Magnetic.lift U) (Magnetic.embed x) μ ν
      let a (U : Config n) := coefficient plaquette U ^ k *
        ((∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4,
          if μ < ν then weightC β (plaquette U x μ ν) else 1) * vacuum U 0)
      let b (U : Config n) := coefficient p U ^ k *
        ((∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4,
          if μ < ν then weightC β (p U x μ ν) else 1) * Magnetic.berezin U 0 1)
      Integrable a (linkMeasure n) ∧ Integrable b (linkMeasure n) ∧
      iteratedDeriv k (zA n) β = (∫ U, a U ∂linkMeasure n) ∧
      iteratedDeriv k (zP n) β = (∫ U, b U ∂linkMeasure n) := by
  obtain ⟨ha, hb⟩ := vacuum_continuous n 0 0
  simp [gaugeDensity, Magnetic.gaugeDensity, plaquetteWeight, apply_ite Complex.ofReal] at ha hb
  have a := weighted_derivatives plaquette plaquette_continuous (fun U => vacuum U 0) ha
  have b := weighted_derivatives
    (fun U x μ ν => plaquette (Magnetic.lift U) (Magnetic.embed x) μ ν)
    (fun x μ ν => (plaquette_continuous (Magnetic.embed x) μ ν).comp LatticeDag.Periodic.lift_continuous)
    (fun U => Magnetic.berezin U 0 1) hb
  exact ⟨a.1, b.1, fun k β =>
    ⟨(a.2 k β).1, (b.2 k β).1, (a.2 k β).2, (b.2 k β).2⟩⟩

theorem partition_holomorphic : PartitionHolomorphic := fun n _ =>
  ⟨(actual_derivatives n).1, (actual_derivatives n).2.1⟩

#print axioms PhysicalSector.weighted_derivatives
#print axioms PhysicalSector.actual_derivatives
#print axioms PhysicalSector.partition_holomorphic
end PhysicalSector
