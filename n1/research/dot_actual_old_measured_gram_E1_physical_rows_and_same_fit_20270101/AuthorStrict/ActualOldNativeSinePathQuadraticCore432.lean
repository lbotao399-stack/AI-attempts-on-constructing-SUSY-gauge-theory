import OriginalActualNativeAdjointPathLipschitz851
import OriginalActualRepairPathCompatibility851
import OriginalActualNativeGroupedPathPrice851
import OriginalActualNativeQuaternionChord851

/-! Actual original physical sine cochain may be used instead
of a global logarithm in the local flat Taylor comparison.
Negative reads are the true stored predecessor, and the entire
ordered path has a second-order compact matrix remainder.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeQuaternionChord851 XuGap.ActualNativeAdjointPathLipschitz851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualRepairPathCompatibility851
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldLocalWeakRouteChord432(U:Config n)(x:Site n)(p:List Step)(d:ℝ)
    (hd:0≤d)(hRead:∀e∈actualRouteReads x p,chord (U e)≤d):
    chord (signedTransport U x p)≤(p.length:ℝ)*d:=by
  induction p generalizing x with
  | nil=>
    simp only [signedTransport,List.length_nil,Nat.cast_zero,zero_mul]
    unfold chord traceReal
    rw [show fundamental (1:SU2)=(1:Mat2) from rfl]
    norm_num [Matrix.trace,Fin.sum_univ_two]
  | cons s p ih=>
    have hTail:∀e∈actualRouteReads (stepEnd x s) p,chord (U e)≤d:=by
      intro e he
      exact hRead e (by simp [actualRouteReads,he])
    have hStep:chord (stepUnit U x s)≤d:=by
      cases s with
      | inl j=>exact hRead (x,j) (by simp [actualRouteReads,stepStoredLink])
      | inr j=>simpa [stepUnit,chordInv] using hRead (retreat x j,j) (by simp [actualRouteReads,stepStoredLink])
    have h:=nativeChordMul (stepUnit U x s) (signedTransport U (stepEnd x s) p)
    simp only [signedTransport,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [ih (stepEnd x s) hTail]


theorem actualOldColorCoeffOne432(a:Fin 3):colorCoeff (1:Mat2) a=0:=by
  simp [colorCoeff,traceReal,colorBasis_trace]

theorem actualOldColorCoeffNorm432(A:Mat2)(a:Fin 3):|colorCoeff A a|≤‖A‖:=by
  have h:=traceRealNorm (colorBasis a*A)
  have h':‖colorBasis a*A‖≤‖A‖:=by
    exact (norm_mul_le _ _).trans_eq (by rw [physicalColorBasisNorm,one_mul])
  unfold colorCoeff
  rw [abs_mul]
  norm_num
  linarith

theorem actualOldSineInverse432(u:SU2)(a:Fin 3):curvature u⁻¹ a= -curvature u a:=by
  unfold curvature
  rw [fund_inv]
  rcases colorCoeff_formula (fundamental u) with ⟨h0,h1,h2⟩
  rcases colorCoeff_formula (star (fundamental u)) with ⟨h0',h1',h2'⟩
  fin_cases a <;> simp [h0,h1,h2,h0',h1',h2',Matrix.star_apply,Complex.conj_re,Complex.conj_im] <;> ring

theorem actualOldSineProductQuadratic432(u v:SU2)(a:Fin 3):
    |curvature (u*v) a-curvature u a-curvature v a|≤chord u*chord v:=by
  have he:fundamental (u*v)=fundamental u+fundamental v-1+
      (fundamental u-1)*(fundamental v-1):=by rw [fund_mul];noncomm_ring
  have hc:colorCoeff (fundamental u+fundamental v-1) a=
      colorCoeff (fundamental u) a+colorCoeff (fundamental v) a:=by
    have hm:colorCoeff (fundamental u+fundamental v-1+1) a=
        colorCoeff (fundamental u+fundamental v-1) a:=by
      rw [colorCoeff_add,actualOldColorCoeffOne432,add_zero]
    rw [sub_add_cancel,colorCoeff_add] at hm
    exact hm.symm
  unfold curvature
  rw [he,colorCoeff_add,hc]
  have h:=actualOldColorCoeffNorm432 ((fundamental u-1)*(fundamental v-1)) a
  have hp:‖(fundamental u-1)*(fundamental v-1)‖≤chord u*chord v:=by
    refine (norm_mul_le _ _).trans_eq ?_
    rw [norm_sub_rev (fundamental u) 1,norm_sub_rev (fundamental v) 1,
      fundamentalChordNorm,fundamentalChordNorm]
  have hz:colorCoeff (fundamental u) a+colorCoeff (fundamental v) a+
    colorCoeff ((fundamental u-1)*(fundamental v-1)) a-
      colorCoeff (fundamental u) a-colorCoeff (fundamental v) a=
    colorCoeff ((fundamental u-1)*(fundamental v-1)) a:=by ring
  rw [hz]
  exact h.trans hp

theorem actualOldSineSignedPathQuadratic432(U:Config n)(x:Site n)(p:List Step)
    (a:Fin 3)(ε:ℝ)(hε:0≤ε)
    (hweak:∀e∈actualRouteReads x p,chord (U e)≤ε):
    |curvature (signedTransport U x p) a-
      sumSigned (fun e=>curvature (U e) a) x p|≤(p.length:ℝ)^2*ε^2/2:=by
  induction p generalizing x with
  | nil=>simp [signedTransport,sumSigned,curvature,fund_one,actualOldColorCoeffOne432]
  | cons s p ih=>
    have hTail:∀e∈actualRouteReads (stepEnd x s) p,chord (U e)≤ε:=by
      intro e he
      exact hweak e (by simp [actualRouteReads,he])
    have hStep:chord (stepUnit U x s)≤ε:=by
      cases s with
      | inl j=>exact hweak (x,j) (by simp [actualRouteReads,stepStoredLink])
      | inr j=>simpa [stepUnit,chordInv] using hweak (retreat x j,j) (by simp [actualRouteReads,stepStoredLink])
    have hs:curvature (stepUnit U x s) a=stepVal (fun e=>curvature (U e) a) x s:=by
      cases s <;> simp [stepUnit,stepVal,actualOldSineInverse432]
    have hP:=actualOldLocalWeakRouteChord432 U (stepEnd x s) p ε hε hTail
    have hProd:=actualOldSineProductQuadratic432 (stepUnit U x s) (signedTransport U (stepEnd x s) p) a
    have hProd':|curvature (stepUnit U x s*signedTransport U (stepEnd x s) p) a-
      curvature (stepUnit U x s) a-curvature (signedTransport U (stepEnd x s) p) a|≤
      ε*((p.length:ℝ)*ε):=hProd.trans (mul_le_mul hStep hP (Real.sqrt_nonneg _) hε)
    simp only [sumSigned,signedTransport,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [←hs]
    have he:curvature (stepUnit U x s*signedTransport U (stepEnd x s) p) a-
      (curvature (stepUnit U x s) a+sumSigned (fun e=>curvature (U e) a) (stepEnd x s) p)=
      (curvature (stepUnit U x s*signedTransport U (stepEnd x s) p) a-
        curvature (stepUnit U x s) a-curvature (signedTransport U (stepEnd x s) p) a)+
      (curvature (signedTransport U (stepEnd x s) p) a-
        sumSigned (fun e=>curvature (U e) a) (stepEnd x s) p):=by ring
    rw [he]
    exact (abs_add_le _ _).trans (by nlinarith [hProd',ih (stepEnd x s) hTail,sq_nonneg ε])

end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldSineSignedPathQuadratic432
