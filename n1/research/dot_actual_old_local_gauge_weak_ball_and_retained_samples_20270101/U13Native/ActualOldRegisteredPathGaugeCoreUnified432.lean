import OriginalActualPhysicalFlatSymbolEntry851
import ActualOldLocalGaugeStoredTransportCore432
import ActualOldNativeCurvatureAdjointCore432

/-! Actual gauge-covariant canonical physical coefficients, preserving
the complete finite lift and original physical path cutoff. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {n:ℕ}[NeZero n]
local notation "Ad" => actualOldNativeAdjointReal432

theorem actualOldGaugeTransportColorBlock432(U:Config n)(g:Site n→SU2)
    (x:Site n)(p:List Step):
    (Matrix.of (fun a b : Fin 3=>gaugeTransportEntry (actualOldLocalGaugeField432 g U) x p a b ) )=
      Ad (g x)*(Matrix.of (fun a b : Fin 3=>gaugeTransportEntry U x p a b ) )*(Ad (g (endSigned x p)))ᵀ:=by
  change Ad (signedTransport (actualOldLocalGaugeField432 g U) x p)=_
  rw [actualOldLocalGaugeTransport432,actualOldNativeAdjointRealMul432,
    actualOldNativeAdjointRealMul432,actualOldNativeAdjointRealInv432]
  rfl

theorem actualOldGaugePathCoefficientBlock432{A B:Type}(F:FlatSymbol A B)(U:Config n)
    (g:Site n→SU2)(R:ℕ)(z:LiftVector)(x:Site n)(p:List Step)(a:A)(b:B):
    (Matrix.of (fun i j : Fin 3=>actualPrescribedGaugePathCoefficient F z (actualOldLocalGaugeField432 g U) R x p a b i j ) )=
      Ad (g x)*(Matrix.of (fun i j : Fin 3=>actualPrescribedGaugePathCoefficient F z U R x p a b i j ) )*
        (Ad (g (endSigned x p)))ᵀ:=by
  by_cases h:p.length≤R
  · simp only [actualPrescribedGaugePathCoefficient,if_pos h]
    change actualPhysicalFourierCoefficient F z a b •
      (Matrix.of (fun i j : Fin 3=>gaugeTransportEntry (actualOldLocalGaugeField432 g U) x p i j ) )=_
    rw [actualOldGaugeTransportColorBlock432]
    change _=Ad (g x)*(actualPhysicalFourierCoefficient F z a b • (Matrix.of (fun i j=>gaugeTransportEntry U x p i j)))*(Ad (g (endSigned x p)))ᵀ
    rw [mul_smul_comm,smul_mul_assoc]
  · simp only [actualPrescribedGaugePathCoefficient,if_neg h]
    change (0:Matrix (Fin 3) (Fin 3) ℝ)=Ad (g x)*0*(Ad (g (endSigned x p)))ᵀ
    simp

theorem actualOldGaugeCanonicalCoefficientBlock432{A B:Type}(F:FlatSymbol A B)(U:Config n)
    (g:Site n→SU2)(R:ℕ)(x y:Site n)(a:A)(b:B):
    (Matrix.of (fun i j : Fin 3=>actualCanonicalGaugeCoefficient F (actualOldLocalGaugeField432 g U) R x y a b i j ) )=
      Ad (g x)*(Matrix.of (fun i j : Fin 3=>actualCanonicalGaugeCoefficient F U R x y a b i j ) )*(Ad (g y))ᵀ:=by
  classical
  let p:=fun u:Fin 4→Fin (2*R+1)=>canonicalRoute (boundedLiftVector R u)
  let A0:=fun u:Fin 4→Fin (2*R+1)=>
    if (p u).length≤R∧endSigned x (p u)=y then
      (actualPhysicalFourierCoefficient F (boundedLiftVector R u) a b)•
        (Matrix.of (fun i j : Fin 3=>gaugeTransportEntry U x (p u) i j ) ) else (0:Matrix (Fin 3) (Fin 3) ℝ)
  let A1:=fun u:Fin 4→Fin (2*R+1)=>
    if (p u).length≤R∧endSigned x (p u)=y then
      (actualPhysicalFourierCoefficient F (boundedLiftVector R u) a b)•
        (Matrix.of (fun i j : Fin 3=>gaugeTransportEntry (actualOldLocalGaugeField432 g U) x (p u) i j ) )
      else (0:Matrix (Fin 3) (Fin 3) ℝ)
  have hA:∀u,A1 u=Ad (g x)*A0 u*(Ad (g y))ᵀ:=by
    intro u
    by_cases h:(p u).length≤R∧endSigned x (p u)=y
    · simp only [A1,A0,h,if_true]
      rw [actualOldGaugeTransportColorBlock432,h.2]
      change _=Ad (g x)*(actualPhysicalFourierCoefficient F (boundedLiftVector R u) a b • (Matrix.of (fun i j=>gaugeTransportEntry U x (p u) i j)))*(Ad (g y))ᵀ
      rw [mul_smul_comm,smul_mul_assoc]
      simp
    · simp [A1,A0,h]
  have hsum:∑u,A1 u=Ad (g x)*(∑u,A0 u)*(Ad (g y))ᵀ:=by
    simp only [Matrix.mul_sum,Matrix.sum_mul]
    exact Finset.sum_congr rfl (fun u _=>hA u)
  have hs0:(Matrix.of (fun i j=>actualCanonicalGaugeCoefficient F U R x y a b i j))=∑u,A0 u:=by
    ext i j
    simp only [actualCanonicalGaugeCoefficient,Matrix.of_apply,Matrix.sum_apply,A0,p]
    apply Finset.sum_congr rfl
    intro u _
    split <;> simp [Matrix.smul_apply]
  have hs1:(Matrix.of (fun i j=>actualCanonicalGaugeCoefficient F (actualOldLocalGaugeField432 g U) R x y a b i j))=∑u,A1 u:=by
    ext i j
    simp only [actualCanonicalGaugeCoefficient,Matrix.of_apply,Matrix.sum_apply,A1,p]
    apply Finset.sum_congr rfl
    intro u _
    split <;> simp [Matrix.smul_apply]
  rw [hs0,hs1,hsum]

end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldGaugeTransportColorBlock432
#print axioms Step17Source.Occupied.Marked.actualOldGaugePathCoefficientBlock432
#print axioms Step17Source.Occupied.Marked.actualOldGaugeCanonicalCoefficientBlock432
