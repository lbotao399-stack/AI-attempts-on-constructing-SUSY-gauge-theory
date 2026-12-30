import StressReadings.Sampling
import StressReadings.Equivalence

/-! Stress translations in a mixture and almost all its sectors, using compact vacuum averages. -/
noncomputable section
open LatticeDag.Sectors
open MeasureTheory Filter Topology Set GoT XuGap LatticeGap LatticeGap.U13
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {T : Theory}
variable {D : Decomposition T}

theorem square_average (S : Sampling T) (hf : Fields T) (ha : Averages D)
    (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) (i : Slot S) :
    Integrable (fun a => square S (D.F a) i) D.μ ∧
    (∫ a, square S (D.F a) i ∂D.μ) = square S (whole T) i :=
  average_sq hf ha hF (row_compact S i)

theorem square_transfer (S : Sampling T) (hf : Fields T) (ha : Averages D)
    (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) (i : Slot S) :
    square S (whole T) i = 0 ↔ ∀ᵐ a ∂D.μ, square S (D.F a) i = 0 := by
  obtain ⟨hi,he⟩ := square_average S hf ha hF i
  rw [← he]
  exact integral_eq_zero_iff_of_nonneg (fun a => square_nonneg S (D.F a) i) hi

theorem charge_transfer (S : Sampling T) (hf : Fields T) (ha : Averages D)
    (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) :
    StressCharge T ↔ ∀ᵐ a ∂D.μ, StressCharge (D.F a).theory := by
  have m : StressCharge T ↔ ∀ i : Slot S, square S (whole T) i = 0 :=
    square_iff S (whole T) hf
  rw [m]
  simp_rw [square_transfer S hf ha hF]
  rw [← ae_all_iff]
  exact eventually_congr (hF.mono fun a h => (square_iff S (D.F a) h).symm)

/-- No cone, irreducibility, locality, energy-zero or stress-conservation hypothesis. -/
theorem charge_iff_ae (hL : LabelSpaces T) (hf : Fields T) (ha : Averages D)
    (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) :
    StressCharge T ↔ ∀ᵐ a ∂D.μ, StressCharge (D.F a).theory := by
  obtain ⟨S⟩ := sampling_exists T hL
  exact charge_transfer S hf ha hF

/-- The small wall table only needs locality in the mixture. -/
theorem diagonal_iff_ae (Q : Table T) (hL : LabelSpaces T) (hf : Fields T)
    (hl : Locality T) (even : ∀ μ ν, T.par (T.Θ μ ν) = T.Θ μ ν)
    (cons : ∀ ν, ∑ μ, T.der μ (T.Θ μ ν) = 0) (ha : Averages D)
    (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) :
    (∀ i, reading Q (whole T) i = 0) ↔ ∀ᵐ a ∂D.μ, StressCharge (D.F a).theory :=
  (theory_iff Q hf hl even cons).symm.trans (charge_iff_ae hL hf ha hF)

#print axioms StressReadings.square_average
#print axioms StressReadings.square_transfer
#print axioms StressReadings.charge_transfer
#print axioms StressReadings.charge_iff_ae
#print axioms StressReadings.diagonal_iff_ae

end StressReadings
