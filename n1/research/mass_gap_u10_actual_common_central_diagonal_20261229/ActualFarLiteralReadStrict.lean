import XuGap.ActualFarLiteralSymbol
import XuGap.ActualFarWeightedRead
noncomputable section
open MeasureTheory
namespace XuGap

theorem actualFarLiteralSymbol_bounded_strict (n:ℕ):BoundedSymbol (actualFarLiteralSymbol n):=by
  have hm:Measurable (actualFarLiteralSymbol n):=
    actualFarWeightedSymbol_measurable (I:=ActualGridIndex n) (((actualFarN n:ℝ)⁻¹)^4)
      (fun j=>actualFarPoint n (actualGridTuple n j))
  refine ⟨hm,1,?_⟩
  rw [actualFarLiteralSymbol_eq]
  exact actualFarSymbol_bound n

variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S:JointSpectrum H)

theorem actualFarLiteral_read_strict (n:ℕ) (v:H):
    S.read (actualFarLiteralSymbol n) v=actualFarMeanLiteral S n v:=
  actualFarWeightedRead (I:=ActualGridIndex n) S (((actualFarN n:ℝ)⁻¹)^4)
    (fun j=>actualFarPoint n (actualGridTuple n j)) v

#print axioms XuGap.actualFarLiteralSymbol_bounded_strict
#print axioms XuGap.actualFarLiteral_read_strict
end XuGap
