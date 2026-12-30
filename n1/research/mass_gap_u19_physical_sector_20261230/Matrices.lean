import PhysicalSector.Concentration
import PhysicalSector.Reflection
import LatticeDag.FieldNodes

/-! The rank test uses mixed two- and four-point functions only, at
strict positive times and their reflections. -/
noncomputable section
open Filter MeasureTheory GoT LatticeGap LatticeDag.FieldNodes Module
open scoped Topology ComplexConjugate
namespace PhysicalSector

/-- The probes and columns may change with the tolerance. Within each
experiment, every row uses the same list of differentiated columns. -/
def MixedRank (P : Points) (o : Ops) : Prop :=
  ∀ n, ∃ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ),
    finrank ℂ (Label.dim n) ≤ d + finrank ℂ ↥(freeNull ⊓ Label.dim n) ∧ A.det ≠ 0 ∧
    ∀ ε > (0 : ℝ), ∃ (V : Fin d → Label.dim n) (W : Fin d → Label) (x : Fin d → Fin 2 → E4),
      (∀ i, (∀ j k, j < k → x i j 0 < x i k 0) ∧ ∀ j, 0 < x i j 0) ∧
      ∀ i j, let B := ![W i, o.der 0 (V j)]
             (P 4 (reflected Zero.refl (x i)) (reflected o.star B)).re + ‖A i j‖^2 -
               2 * (P 2 (x i) B * conj (A i j)).re < ε

theorem nonsingular {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ} {d : ℕ}
    (F : ℕ → Λ → Matrix (Fin d) (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (det : A.det ≠ 0)
    (h : ∀ n i j, Integrable (fun a => ‖F n a i j - A i j‖^2) μ ∧
      (∫ a, ‖F n a i j - A i j‖^2 ∂μ) < 1 / ((n : ℝ) + 1)) :
    ∀ᵐ a ∂μ, ∃ n, (F n a).det ≠ 0 := by
  obtain ⟨r, _, good⟩ := simultaneous (μ := μ) (ι := Fin d × Fin d)
    (fun n i a => F n a i.1 i.2) (fun i => A i.1 i.2)
    (fun n i => (h n _ _).1)
    (fun i => squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun n => (h n _ _).2.le) tendsto_one_div_add_atTop_nhds_zero_nat)
  filter_upwards [good] with a ha
  have l : Tendsto (fun n => F (r n) a) atTop (𝓝 A) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ha (i, j)
  have t : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ => M.det) :=
    Continuous.matrix_det continuous_id
  obtain ⟨n, hn⟩ := (((t.tendsto A).comp l).eventually_ne det).exists
  exact ⟨r n, hn⟩

#print axioms PhysicalSector.MixedRank
#print axioms PhysicalSector.nonsingular
end PhysicalSector
