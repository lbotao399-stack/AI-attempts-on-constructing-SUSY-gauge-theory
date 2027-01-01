import SeaRoster.Result

/-! A diagonal matching cannot survive an odd occupation of any union of heights. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSquare

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths hiding expansion
open SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
variable {α γ : Type*} {d : ℕ} (flag : γ → Bool)
variable {Q : α → α → γ → γ → ℝ}

theorem even_cost (diag : ∀ f g c e, c ≠ e → Q f g c e = 0)
    (f : Fin (2*d) → α) (p : Fin (2*d) → γ)
    (nonzero : majorant Q d f p ≠ 0) : Even (SeaRoster.count flag p) := by
  let sign := fun c => (-1 : ℝ)^(flag c).toNat
  have e : ∀ a b c q, Q a b c q = sign c * sign q * Q a b c q := by
    intro a b c q
    by_cases k : c = q
    · subst q
      unfold sign
      cases flag c <;> norm_num
    rw [diag a b c q k,mul_zero]
  have v := majorant_scale sign e d f p
  have t : ((-1:ℝ)^SeaRoster.count flag p) = 1 := by
    rw [SeaRoster.count,← Finset.prod_pow_eq_pow_sum]
    exact mul_right_cancel₀ nonzero (by rw [one_mul];exact v.symm)
  rcases Nat.even_or_odd (SeaRoster.count flag p) with h|h
  · exact h
  rw [h.neg_one_pow] at t
  norm_num at t

theorem even_gate (diag : ∀ f g c e, c ≠ e → Q f g c e = 0)
    (s : ℕ) (f : Fin (2*d) → α) (p : Fin (2*d) → γ)
    (nonzero : majorant Q d f p ≠ 0) (gate : 2*s ≤ SeaRoster.count flag p + 1) :
    2*s ≤ SeaRoster.count flag p := by
  obtain ⟨m,h⟩ := even_cost flag diag f p nonzero
  omega

#print axioms XuGap.SeaSquare.even_cost
#print axioms XuGap.SeaSquare.even_gate

end XuGap.SeaSquare
