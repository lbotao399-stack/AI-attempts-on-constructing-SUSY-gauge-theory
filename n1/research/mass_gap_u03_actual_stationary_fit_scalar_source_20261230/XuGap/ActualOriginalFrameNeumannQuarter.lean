import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
namespace XuGap
noncomputable section
variable {R:Type*} [NormedRing R] [CompleteSpace R]
/-- Exact actual (9.12) inverse derivative from its quarter cap in
any one of the primary compatible normed operator algebras. The
inverse is the same Neumann series, two-sided with norm ≤ 4/3. -/
theorem actualOriginalFrameNeumannQuarter (A:R)
    (hOne:‖(1:R)‖≤1) (hCap:‖1-A‖≤1/4) :
    ∃ B:R, A*B=1 ∧ B*A=1 ∧ ‖B‖≤4/3 := by
  let E : R := 1-A
  have hE:‖E‖<1 := lt_of_le_of_lt hCap (by norm_num)
  let B:R := ∑' n:ℕ,E^n
  have he:1-E=A:=by dsimp [E]; noncomm_ring
  have hAB:A*B=1:=by
    rw [←he]
    exact mul_neg_geom_series E hE
  have hBA:B*A=1:=by
    rw [←he]
    exact geom_series_mul_neg E hE
  have hb:B=1+E*B:=by
    calc
      B=(A*B)+E*B:=by dsimp [E];noncomm_ring
      _=_:=by rw [hAB]
  have hn:=norm_add_le (1:R) (E*B)
  rw [←hb] at hn
  have hp:=norm_mul_le E B
  have hq:=mul_le_mul_of_nonneg_right hCap (norm_nonneg B)
  change ‖E‖*‖B‖≤(1/4:ℝ)*‖B‖ at hq
  refine ⟨B,hAB,hBA,?_⟩
  linarith only [hn,hOne,hp,hq]
#print axioms actualOriginalFrameNeumannQuarter
end
end XuGap
