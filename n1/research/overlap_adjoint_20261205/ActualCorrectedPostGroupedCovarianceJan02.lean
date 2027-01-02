import B7ActualOldColorPathGaugeAlgebra432
import ActualOccupiedCountableCorrectedCompression432

/-! The actual grouped compression operator subtracts a transported
flat block at its literal lifted displacement. Color covariance thus
uses flat scalar identity per label and the true endpoint transport,
not a separately summed flat matrix. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open Matrix
open scoped Matrix
noncomputable section

theorem actualCorrectedGroupedResidualColorAlgebraJan02
    (R S A B V W:ActualColorBlock)(c:ℂ)
    (hB:B=R*A*Sᴴ)(hW:W=R*V*Sᴴ):
    (c • (1:ActualColorBlock))*W-B=
      R*((c • (1:ActualColorBlock))*V-A)*Sᴴ:=by
  rw [hB,hW,Matrix.mul_sub,Matrix.sub_mul]
  simp [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]

theorem actualCorrectedGroupedOutputColorAlgebraJan02
    (R S A B V W:ActualColorBlock)(c:ℂ)
    (hB:B=R*A*Sᴴ)(hW:W=R*V*Sᴴ):
    B-(c • (1:ActualColorBlock))*W=
      R*(A-(c • (1:ActualColorBlock))*V)*Sᴴ:=by
  rw [hB,hW,Matrix.mul_sub,Matrix.sub_mul]
  simp [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]

variable {N M:ℕ+}{Read:Type}

/-- Literal actual grouped inverse residual per physical label.
The shape-mapped flat coefficients are unchanged and scalar;
the actual canonical comparison path either has correct endpoint
covariance or its flat coefficient is zero. No assertion about
endpoint-invalid structural labels from numerical cancellation. -/
theorem actualCorrectedCompressionGroupedResidualCovarianceJan02
    (F F':ActualCompressionRawFlatPaths (Read:=Read) (SpinCompression N M))
    (L:ℕ)(V Vf:Paper.GaugeField N)
    (r r':(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)
    (R:SpinCompression N M→ActualColorBlock)
    (i j:SpinCompression N M)(p:F.raw.Path i j)(p':F'.raw.Path i j)
    (c:ℂ)
    (hRaw:F'.raw.coeff i j p'=R i*F.raw.coeff i j p*(R j)ᴴ)
    (hFlat:F.flat.coeff i j (F.shape i j p)=c • (1:ActualColorBlock))
    (hFlat':F'.flat.coeff i j (F'.shape i j p')=c • (1:ActualColorBlock))
    (hT:c≠0→
      Paper.adjoint (actualOccupiedPaperTransport Vf (actualSpinCompressionFineSite L i)
        (canonicalRoute (F'.raw.lift i j p')))=
      R i*Paper.adjoint (actualOccupiedPaperTransport V (actualSpinCompressionFineSite L i)
        (canonicalRoute (F.raw.lift i j p)))*(R j)ᴴ):
    (actualCompressionGroupedResidual F' L Vf r' a).coeff i j p'=
      R i*(actualCompressionGroupedResidual F L V r a).coeff i j p*(R j)ᴴ:=by
  unfold actualCompressionGroupedResidual
  dsimp only []
  rw [hFlat,hFlat']
  by_cases hc:c=0
  · simp [hc,hRaw,Matrix.mul_neg,Matrix.neg_mul]
  · exact actualCorrectedGroupedResidualColorAlgebraJan02 _ _ _ _ _ _ _ hRaw (hT hc)

/-- Literal actual one-root trace invariant, before contour integration.
No sum over other compressed spin roots and no diagonal color index
selection before trace. -/
theorem actualCorrectedContourRootTraceCovarianceJan02
    (R A B:ActualColorBlock)(hR:Rᴴ*R=1)(hB:B=R*A*Rᴴ):
    Matrix.trace B=Matrix.trace A:=by
  rw [hB,Matrix.trace_mul_comm,←Matrix.mul_assoc,hR,Matrix.one_mul]

end
end Step17Source.Occupied.Marked
