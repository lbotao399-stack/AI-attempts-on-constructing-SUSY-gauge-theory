import TwistedVacuum.Positive

/-! Average a positive form by integrating a single extra sample. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
variable {K : X → X → ℝ} {n : ℕ}


def energy (K : X → X → ℝ) (x : Fin n → X) : ℝ := ∑ i, ∑ j, K (x i) (x j)

def row (μ : Measure X) (K : X → X → ℝ) (x : X) : ℝ := ∫ y, K x y ∂μ

def total (μ : Measure X) (K : X → X → ℝ) : ℝ := ∫ x, row μ K x ∂μ

def diag (μ : Measure X) (K : X → X → ℝ) : ℝ := ∫ x, K x x ∂μ

def residual (μ : Measure X) (K : X → X → ℝ) (m : ℕ) (x : Fin n → X) : ℝ :=
  energy K x + 2 * (m : ℝ) * ∑ i, row μ K (x i) +
    (m : ℝ) * diag μ K + (m : ℝ) * (m - 1 : ℝ) * total μ K

omit [MeasurableSpace X] in
theorem energy_cons (hs : ∀ x y, K x y = K y x) (x : Fin n → X) (y : X) :
    energy K (Fin.cons y x) = K y y + 2 * (∑ i, K (x i) y) + energy K x := by
  have e : ∑ i, K y (x i) = ∑ i, K (x i) y :=
    Finset.sum_congr rfl fun i _ => hs y (x i)
  unfold energy
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ, Finset.sum_add_distrib]
  rw [e]
  ring

theorem residual_zero (h : ∀ (r : ℕ) (v : Fin r → X), Positive (fun i j => K (v i) (v j)))
    (x : Fin n → X) : 0 ≤ residual μ K 0 x := by
  simpa [form, energy, residual] using h n x (fun _ => 1)

#print axioms TwistedVacuum.energy
#print axioms TwistedVacuum.row
#print axioms TwistedVacuum.total
#print axioms TwistedVacuum.diag
#print axioms TwistedVacuum.residual
#print axioms TwistedVacuum.energy_cons
#print axioms TwistedVacuum.residual_zero

end TwistedVacuum
end
