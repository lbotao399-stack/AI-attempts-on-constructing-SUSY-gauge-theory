import SelectedSector.Vacuum
import XuGap.ActualFarLiteralStrong

/-! Specialization to the actual four-axis grid. Its common displacement
drops out of the scalar readings, although the means retain it. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]

def difference (n : ℕ) (i j : ActualGridIndex n) : FourMomentum :=
  -actualFarPoint n (actualGridTuple n i) + actualFarPoint n (actualGridTuple n j)

theorem grid_mass (n : ℕ) :
    ((actualFarN n : ℝ)⁻¹)^4 * Fintype.card (ActualGridIndex n) = 1 := by
  have hp : (actualFarN n : ℝ) ≠ 0 := by exact_mod_cast (actualFarN_pos n).ne'
  simp only [ActualGridIndex,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  rw [show (actualFarN n : ℝ) * (actualFarN n * (actualFarN n * (actualFarN n : ℝ))) =
    (actualFarN n : ℝ)^4 by ring,← mul_pow,inv_mul_cancel₀ hp,one_pow]

variable (S : JointSpectrum H) (T : ∀ l, JointSpectrum (K l))

theorem vacuum_on_grid (Ω : H) (v : ∀ l, K l) (hΩ : S.cut 0 Ω = Ω)
    (h : Read μ Ω v Ω v)
    (hr : ∀ n i j, Read μ Ω v (S.U (difference n i j) Ω)
      (fun l => (T l).U (difference n i j) (v l))) :
    ∀ᵐ l ∂μ, (T l).cut 0 (v l) = v l :=
  vacuum_from_means S T Ω v hΩ h ActualGridIndex
    (fun n i => actualFarPoint n (actualGridTuple n i)) (fun n => ((actualFarN n : ℝ)⁻¹)^4)
    grid_mass hr (fun l => actualFarLiteral_strong (T l) (v l))

theorem ground_on_grid (u : H) (v Ω : ∀ l, K l)
    (hn : ∀ᵐ l ∂μ, ‖Ω l‖ = 1) (hΩ : ∀ᵐ l ∂μ, (T l).cut 0 (Ω l) = Ω l)
    (hV : Integrable (fun l => ‖⟪Ω l,v l⟫_ℂ‖^2) μ)
    (hE : (∫ l, ‖⟪Ω l,v l⟫_ℂ‖^2 ∂μ) = ‖S.cut 0 u‖^2)
    (hr : ∀ n i j, Read μ u v (S.U (difference n i j) u)
      (fun l => (T l).U (difference n i j) (v l))) :
    ∀ᵐ l ∂μ, (T l).cut 0 (v l) = ⟪Ω l,v l⟫_ℂ • Ω l :=
  ground_from_translations S T u v Ω hn hΩ hV hE ActualGridIndex
    (fun n i => actualFarPoint n (actualGridTuple n i)) (fun n => ((actualFarN n : ℝ)⁻¹)^4)
    grid_mass hr (actualFarLiteral_strong S u)

#print axioms XuGap.SelectedSector.difference
#print axioms XuGap.SelectedSector.grid_mass
#print axioms XuGap.SelectedSector.vacuum_on_grid
#print axioms XuGap.SelectedSector.ground_on_grid
end XuGap.SelectedSector
