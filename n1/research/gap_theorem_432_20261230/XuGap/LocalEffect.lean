import XuGap.GraphApprox

/-!
# A quantitative form of vacuum separation for one local field

The set Λ specifies tests for localization. The diagonal pairs are the
commutant of the local algebra. One extra pair implements grading.
For an odd field the two entries in that pair have opposite signs.
-/

noncomputable section

open scoped InnerProductSpace

open ContinuousLinearMap

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev LocalTests (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  Set ((H →L[ℂ] H) × (H →L[ℂ] H))

structure OrthogonalBand (P : H →L[ℂ] H) : Prop where
  contraction : ‖P‖ ≤ 1
  hermitian : ∀ x y, ⟪P x,y⟫_ℂ = ⟪x,P y⟫_ℂ
  idem : ∀ x, P (P x) = P x

variable {P : H →L[ℂ] H} {Ω : H} {Λ : LocalTests H} {ρ : ℝ}

theorem OrthogonalBand.apply (p : OrthogonalBand P) (x : H) : ‖P x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using P.le_of_opNorm_le p.contraction x

variable [CompleteSpace H]

variable {S : FieldGraph H} {z : H} {t r : ℝ}

end XuGap
