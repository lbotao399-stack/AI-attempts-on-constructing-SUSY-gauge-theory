import ChargeCalibration.FrameChange
import XuGap.OriginalU05PeriodicComplement851

namespace ChargeCalibration
open Filter Topology GoT XuGap.NativeSchwartz

/-- One partition of unity as in Vacuum energy (10). Entries are
already cutoff limits at fixed volume. -/
structure Cover (m V : ℝ) where
  n : ℕ
  χ : Fin n → ℝ
  A : Fin 4 → Fin n → M2
  P : Fin 4 → Fin n → M2
  complement : Fin 4 → Fin n → M2
  total : ∑ j, χ j = V
  conserved : ∀ μ j, complement μ j = 0
  derivative : ∀ μ j, P μ j = -complement μ j
  contact : ∀ μ j, A μ j = (m * χ j) • literalT μ

abbrev Stress := Fin 4 → Fin 4 → ℂ
noncomputable def stressTrace (Θ : Stress) : ℝ := ∑ μ, (Θ μ μ).re

variable {a m r V : ℝ} {Θ : Stress}

noncomputable def contrast (p : Cover m V) (r : ℝ) (μ : Fin 4) : M2 :=
  ∑ j, (p.P μ j - r • p.A μ j)

theorem contrast_eq (p : Cover m V) (r : ℝ) (μ : Fin 4) :
    contrast p r μ = (-r*m*V) • literalT μ :=
  originalU05PeriodicComplement851 Finset.univ (literalT μ) m r V p.χ
    (p.P μ) (p.complement μ) (p.A μ) p.total
    (fun j _ => p.conserved μ j) (fun j _ => p.derivative μ j) (fun j _ => p.contact μ j)

/-- Identification in the quotient, with the errors in (12) allowed to
vanish as the partition is refined. No assumption on the trace value. -/
def ContactLimit (a m r V : ℝ) (Θ : Stress) : Prop :=
  ∃ p : ℕ → Cover m V, ∀ μ,
    Tendsto (fun q => contrast (p q) r μ) atTop
      (𝓝 (∑ ν, ((a : ℂ) * Θ μ ν) • literalT ν))

theorem literal_identity (h : ContactLimit a m r V Θ) (μ : Fin 4) :
    ∑ ν, ((a : ℂ) * Θ μ ν) • literalT ν = (-r*m*V) • literalT μ := by
  obtain ⟨p, hp⟩ := h
  apply tendsto_nhds_unique (hp μ)
  simpa only [contrast_eq] using
    (tendsto_const_nhds (x := (-r*m*V) • literalT μ) (f := atTop (α := ℕ)))

/-- Move both sides out of the literal U01 frame by the same
right multiplication, before extracting stress coefficients. -/
theorem contact_identity (h : ContactLimit a m r V Θ) (μ : Fin 4) :
    ∑ ν, ((a : ℂ) * Θ μ ν) • tm ν = (-r*m*V) • tm μ := by
  have he := congrArg (fun X : M2 => X * dotted) (literal_identity h μ)
  simpa only [Finset.sum_mul, smul_mul_assoc, change_dotted] using he

end ChargeCalibration

#print axioms ChargeCalibration.contrast_eq
#print axioms ChargeCalibration.literal_identity
#print axioms ChargeCalibration.contact_identity
