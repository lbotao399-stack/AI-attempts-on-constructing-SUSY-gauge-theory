import ActualOldCompleteUsedReadMarginal432

/-! Actual old complete used-coordinate marginal with the
literal centered Z scale g=y^-1/2. Exact normalized complex
Gaussian on the real held variables. One union, one marginal,
one normalizer. This does not supply integrability or marked
rare/score weight of an arbitrary full coefficient. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open Matrix MeasureTheory
noncomputable section
open scoped BigOperators Matrix
variable {J:Type}[Fintype J][DecidableEq J]

theorem actualOldQuadraticScale432 (Q:Matrix J J ℝ)(r:ℝ)(z:J→ℝ):
    originalRealQuadratic944 (r•Q) z=r*originalRealQuadratic944 Q z:=by
  unfold originalRealQuadratic944
  rw [Matrix.smul_mulVec,dotProduct_smul] <;> rfl

/-- The normalization in the original complex Gaussian is its
own integral, so moving y^-1 from Q into beta is exact including
the partition phase, not just absolute Gaussian bounds. -/
theorem actualOldDensityScale432 (Q:Matrix J J ℝ)(r:ℝ)(b:ℂ)(z:J→ℝ):
    actualComplexDensity (r•Q) b z=actualComplexDensity Q (b*r) z:=by
  have he:∀x:J→ℝ,
      Complex.exp (-b*(originalRealQuadratic944 (r•Q) x:ℂ)/2)=
        Complex.exp (-(b*r)*(originalRealQuadratic944 Q x:ℂ)/2):=by
    intro x
    rw [actualOldQuadraticScale432]
    push_cast
    congr 1
    ring
  have hz:originalComplexPartition944 (r•Q) b=
      originalComplexPartition944 Q (b*r):=by
    unfold originalComplexPartition944
    simp_rw [he]
  unfold actualComplexDensity
  rw [he,hz]

variable {n:ℕ}[NeZero n]{I R:Type}[Fintype I][DecidableEq I][Fintype R]

/-- Exact full-to-used physical Gaussian density for the actual
complete physical raw-link set S (e.g. source union from
ActualOldCompleteUsedReadMarginal432). Integrating unused
coordinates is not a new fit or a principal precision cut. -/
theorem actualOldCompleteUsedGaussianDensity432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (S:Finset (Link n))(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)
    (hCov:(w.cov A).PosDef)
    (z:actualOldUsedCoordinates432 w S→ℝ):
    let used:=actualOldUsedCoordinates432 w S
    (∫ u:{i:I // i∉used}→ℝ,
      actualComplexDensity (y⁻¹•(w.cov A)⁻¹) β
        (Sum.elim z u∘(actualUsedUnusedEquiv used).symm))=
      actualComplexDensity (actualHeldLocalPrecision w A used y) β z:=by
  intro used
  simp_rw [actualOldDensityScale432]
  unfold actualHeldLocalPrecision
  rw [actualOldDensityScale432]
  have hb:0<(β*(y⁻¹:ℝ)).re:=by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_pos hβ (inv_pos.2 hy)
  exact actualUsedMarginalFromFullWindows w A used hCov _ hb z

/-- All already registered raw/X/P1 coefficient reads are a
function F of the same selected z by actualOldCompleteReadAgreement.
Thus this exact used marginal can be multiplied by that SINGLE
full coefficient, not by separate per-role marginals. Any true
guard/score/ratio dependence must be included in S before using
this theorem. -/
theorem actualOldCompleteUsedGaussianFactor432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (S:Finset (Link n))(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)
    (hCov:(w.cov A).PosDef)
    (z:actualOldUsedCoordinates432 w S→ℝ)
    (F:(actualOldUsedCoordinates432 w S→ℝ)→ℂ):
    let used:=actualOldUsedCoordinates432 w S
    (∫u:{i:I // i∉used}→ℝ,F z *
      actualComplexDensity (y⁻¹•(w.cov A)⁻¹) β
        (Sum.elim z u∘(actualUsedUnusedEquiv used).symm))=
      F z*actualComplexDensity (actualHeldLocalPrecision w A used y) β z:=by
  intro used
  rw [integral_const_mul,actualOldCompleteUsedGaussianDensity432 w A S y hy β hβ hCov z]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldCompleteUsedGaussianDensity432
#print axioms Step17Source.Occupied.Marked.actualOldCompleteUsedGaussianFactor432
