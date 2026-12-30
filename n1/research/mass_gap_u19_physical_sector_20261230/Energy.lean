import PhysicalSector.Positive

/-! Bare coupling derivatives for the actual ratio, in the original
normalization of LatticeDag.Energy.energy. -/
noncomputable section
open MeasureTheory LatticeGap LatticeDag.Energy
open XuGap.ActualFiniteSU2OverlapU01
namespace PhysicalSector

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem weight_at_real (p : Config n → Site n → Fin 4 → Fin 4 → Mat2) (β : ℝ) (U : Config n) :
    (∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4,
      if μ < ν then weightC β (p U x μ ν) else 1) =
    ((∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4,
      if μ < ν then plaquetteWeight β (p U x μ ν) else 1 : ℝ) : ℂ) := by
  push_cast
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun μ _ =>
    Finset.prod_congr rfl fun ν _ => ?_
  split_ifs <;> simp [weight_real]

def plaquetteP (U : Config n) (x : Site n) (μ ν : Fin 4) :=
  plaquette (Magnetic.lift U) (Magnetic.embed x) μ ν

theorem real_moments (n : ℕ) [NeZero n] (k : ℕ) (β : ℝ) :
    let a (U : Config n) := coefficient plaquette U ^ k * ((gaugeDensity β U : ℂ) * vacuum U 0)
    let b (U : Config n) := coefficient plaquetteP U ^ k *
      ((Magnetic.gaugeDensity β U : ℂ) * Magnetic.berezin U 0 1)
    Integrable a (linkMeasure n) ∧ Integrable b (linkMeasure n) ∧
      iteratedDeriv k (zA n) β = (∫ U, a U ∂linkMeasure n) ∧
      iteratedDeriv k (zP n) β = (∫ U, b U ∂linkMeasure n) := by
  have t := (actual_derivatives n).2.2 k β
  dsimp only at t
  simp_rw [weight_at_real plaquette β, weight_at_real (fun U : Config n =>
    fun x μ ν => plaquette (Magnetic.lift U) (Magnetic.embed x) μ ν) β] at t
  exact t

theorem ratio_derivative (g : Geometry) (β : ℝ) :
    0 < ratio g.n β ∧ DifferentiableAt ℝ (ratio g.n) β ∧
    logDeriv (ratio g.n) β =
      (deriv (zP g.n) β).re / (zP g.n β).re - (deriv (zA g.n) β).re / (zA g.n β).re := by
  have e : ratio g.n = fun x : ℝ => (zP g.n x).re / (zA g.n x).re := by
    funext x
    rw [zP_real, zA_real]; rfl
  obtain ⟨a, b⟩ := real_positive g β
  have da := ((partition_holomorphic g.n).1 (β : ℂ)).hasDerivAt.real_of_complex
  have db := ((partition_holomorphic g.n).2 (β : ℂ)).hasDerivAt.real_of_complex
  have d := db.div da a.ne'
  rw [e]
  refine ⟨div_pos b a, d.differentiableAt, ?_⟩
  rw [logDeriv_apply, d.deriv]
  field_simp
  ring

theorem energy_integrals (tr : Trajectory) (i N : ℕ) :
    let n := tr.size i N
    let β := tr.β i N
    energy tr i N =
      -(3 / (4 * Real.pi ^ 2)) *
        ((∫ U : Config n, coefficient plaquetteP U *
            ((Magnetic.gaugeDensity β U : ℂ) * Magnetic.berezin U 0 1) ∂linkMeasure n).re /
          (Magnetic.vacuum n β 0).re -
        (∫ U : Config n, coefficient plaquette U *
            ((gaugeDensity β U : ℂ) * vacuum U 0) ∂linkMeasure n).re /
          (denominator (n := n) β 0).re) / tr.side i ^ 4 := by
  intro n β
  have m := (real_moments n 1 β).2.2
  simp only [iteratedDeriv_one, pow_one] at m
  rw [energy, (ratio_derivative (tr.lattice i N) β).2.2, m.1, m.2, zP_real, zA_real]

#print axioms PhysicalSector.weight_at_real
#print axioms PhysicalSector.plaquetteP
#print axioms PhysicalSector.real_moments
#print axioms PhysicalSector.ratio_derivative
#print axioms PhysicalSector.energy_integrals
end PhysicalSector
