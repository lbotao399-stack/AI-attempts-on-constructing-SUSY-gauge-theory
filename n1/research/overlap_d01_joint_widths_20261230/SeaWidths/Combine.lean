import SeaWidths.Polar
import SeaWidths.Length

/-! Sharp addition of a bounded measurable summand. Both costs are taken under the same positive sea law. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaWidths

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}

include hs in
theorem expansion (hf : Controlled s f A) (hw : Controlled s w B) :
    budget s (f+w) = budget s f + 2*(balanced s f w).re + budget s w := by
  rw [← controlled_diag hs (control_add hf hw),← controlled_diag hs hf,← controlled_diag hs hw,
    add_fst hs hf hw (control_add hf hw),add_snd hs hf hf hw,add_snd hs hw hf hw,balanced]
  simp [Complex.div_re]
  ring

include hs in
theorem interference (hf : Controlled s f A) (hw : Controlled s w B) :
    |(balanced s f w).re| ≤ length s f * length s w := by
  apply bound_of_square (budget_nonneg hs f)
  apply discriminant (budget_nonneg hs f)
  intro t
  have hp := budget_nonneg hs ((t:ℂ) • f + w)
  rw [expansion hs (control_scale hf (t:ℂ)) hw,controlled_scale hs _ hf,scalar_left,
    Complex.re_ofReal_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,← mul_assoc 2] at hp
  exact hp

include hs in
theorem combine (hf : Controlled s f A) (hw : Controlled s w B)
    {p q : ℝ} (hp : budget s f ≤ p) (hq : budget s w ≤ q) :
    budget s (f+w) ≤ (Real.sqrt p + Real.sqrt q)^2 := by
  have hm : (balanced s f w).re ≤ Real.sqrt p * Real.sqrt q :=
    le_trans ((le_abs_self _).trans (interference hs hf hw))
      (mul_le_mul (Real.sqrt_le_sqrt hp) (Real.sqrt_le_sqrt hq)
        (positive _ _) (Real.sqrt_nonneg _))
  rw [expansion hs hf hw,add_sq,Real.sq_sqrt ((budget_nonneg hs f).trans hp),
    Real.sq_sqrt ((budget_nonneg hs w).trans hq)]
  linarith

#print axioms XuGap.SeaWidths.expansion
#print axioms XuGap.SeaWidths.interference
#print axioms XuGap.SeaWidths.combine

end XuGap.SeaWidths
