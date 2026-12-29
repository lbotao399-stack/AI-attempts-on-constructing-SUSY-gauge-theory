import XuGap.ActualFarLiteralReadStrict
import XuGap.ActualFarGridSymbolLimit
noncomputable section
open Filter Topology MeasureTheory
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S:JointSpectrum H)

theorem actualFarLiteral_zeroCut:S.read actualZeroMomentumSymbol=S.cut 0:=by
  apply S.congr actualZeroMomentumSymbol_bounded (energySymbol_bounded 0)
  intro p hf
  by_cases hp:p=0
  · subst p
    simp [actualZeroMomentumSymbol,energySymbol]
  · have hp0:0<p.1:=by
      by_contra! hn
      apply hp
      exact Prod.ext (le_antisymm hn ((norm_nonneg p.2).trans hf))
        (norm_eq_zero.mp (le_antisymm (hf.trans hn) (norm_nonneg _)))
    simp [actualZeroMomentumSymbol,energySymbol,hp,not_le.mpr hp0]

/-- Exact strong convergence of the literal finite physical far grid
to the true common ground projection including the forward cone. -/
theorem actualFarLiteral_strong (v:H):
    Tendsto (fun n=>actualFarMeanLiteral S n v) atTop (𝓝 (S.cut 0 v)):=by
  have hLim (p:FourMomentum):Tendsto (fun n=>actualFarLiteralSymbol n p) atTop
      (𝓝 (actualZeroMomentumSymbol p)):=by
    simp_rw [actualFarLiteralSymbol_eq]
    exact actualFarSymbol_tendsto p
  have hBound (n:ℕ) (p:FourMomentum):‖actualFarLiteralSymbol n p-actualZeroMomentumSymbol p‖≤2:=by
    rw [actualFarLiteralSymbol_eq]
    have hz:‖actualZeroMomentumSymbol p‖≤1:=by
      unfold actualZeroMomentumSymbol
      split <;> simp
    exact (norm_sub_le _ _).trans ((add_le_add (actualFarSymbol_bound n p) hz).trans_eq (by norm_num))
  have h:=S.strong actualFarLiteralSymbol actualZeroMomentumSymbol actualFarLiteralSymbol_bounded_strict
    actualZeroMomentumSymbol_bounded (K:=2) hBound hLim v
  simp_rw [actualFarLiteral_read_strict,actualFarLiteral_zeroCut] at h
  exact h

#print axioms XuGap.actualFarLiteral_zeroCut
#print axioms XuGap.actualFarLiteral_strong
end XuGap
