import ActualOldOrdinaryUncutFlatPhysicalRows432
import OriginalActualNativeAdjointPathLipschitz851
import OriginalActualRepairPathCompatibility851

/-! Actual original retained path coefficient weak estimate, using
only the genuine positive/negative predecessor read list of the
path in its common local gauge. Omitted paths remain their entire
actual flat coefficient, no shortened route. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdjointPathLipschitz851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

theorem actualOldLocalWeakRouteChord432(U:Config n)(x:Site n)(p:List Step)(d:ℝ)
    (hd:0≤d)(hRead:∀e∈actualRouteReads x p,chord (U e)≤d):
    chord (signedTransport U x p)≤(p.length:ℝ)*d:=by
  induction p generalizing x with
  | nil=>
    simp [signedTransport,chord,traceReal,Matrix.trace,Fin.sum_univ_two]
  | cons s p ih=>
    have hTail:∀e∈actualRouteReads (stepEnd x s) p,chord (U e)≤d:=by
      intro e he
      exact hRead e (by simp [actualRouteReads,he])
    have hStep:chord (stepUnit U x s)≤d:=by
      cases s with
      | inl j=>exact hRead (x,j) (by simp [actualRouteReads])
      | inr j=>simpa [stepUnit,chordInv] using hRead (retreat x j,j) (by simp [actualRouteReads])
    have h:=nativeChordMul (stepUnit U x s) (signedTransport U (stepEnd x s) p)
    simp only [signedTransport,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [ih (stepEnd x s) hTail]

theorem actualOldLocalWeakAdjointEntry432(U:Config n)(x:Site n)(p:List Step)(d:ℝ)(a b:Fin 3)
    (hd:0≤d)(hRead:∀e∈actualRouteReads x p,chord (U e)≤d):
    |gaugeTransportEntry U x p a b-(if a=b then 1 else 0)|≤2*(p.length:ℝ)*d:=by
  have h:=actualAdjointEntryChord (signedTransport U x p) 1 a b
  have hOne:=congrArg (fun M:Matrix (Fin 3) (Fin 3) ℂ=>(M a b).re) adjoint_one
  have hOne':adjColor (1:SU2) a b=(if a=b then 1 else 0):=by
    simpa [adMatrix,Matrix.one_apply] using hOne
  have hh:=actualOldLocalWeakRouteChord432 U x p d hd hRead
  simp only [adMatrix,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,inv_one,mul_one,hOne'] at h
  exact h.trans (by linarith)

theorem actualOldWeakRetainedPathCoefficient432{A B:Type}(F:FlatSymbol A B)
    (z:LiftVector)(U:Config n)(R:ℕ)(x:Site n)(p:List Step)(a:A)(b:B)(ca cb:Fin 3)
    (d:ℝ)(hd:0≤d)(hRead:∀e∈actualRouteReads x p,chord (U e)≤d):
    |actualPrescribedGaugePathCoefficient F z U R x p a b ca cb-
       (if p.length≤R then actualPhysicalFourierCoefficient F z a b*(if ca=cb then 1 else 0) else 0)|≤
      |actualPhysicalFourierCoefficient F z a b|*2*(p.length:ℝ)*d:=by
  unfold actualPrescribedGaugePathCoefficient
  split
  · rw [←mul_sub,abs_mul]
    have h:=mul_le_mul_of_nonneg_left (actualOldLocalWeakAdjointEntry432 U x p d ca cb hd hRead)
      (abs_nonneg (actualPhysicalFourierCoefficient F z a b))
    nlinarith
  · simp
    positivity

/-- If a whole original path is outside the cutoff, its comparison
against the uncut physical flat cover costs at most its actual
full real Fourier coefficient. -/
theorem actualOldWholeOmittedPathCoefficient432{A B:Type}(F:FlatSymbol A B)
    (z:LiftVector)(U:Config n)(R:ℕ)(x:Site n)(p:List Step)(a:A)(b:B)(ca cb:Fin 3)
    (hCut:R<p.length):
    |actualPrescribedGaugePathCoefficient F z U R x p a b ca cb-
      actualPhysicalFourierCoefficient F z a b*(if ca=cb then 1 else 0)|≤
      |actualPhysicalFourierCoefficient F z a b|:=by
  simp only [actualPrescribedGaugePathCoefficient,if_neg (not_le.mpr hCut),zero_sub,abs_neg]
  by_cases h:ca=cb <;> simp [h]
end
end Step17Source.Occupied.Marked
