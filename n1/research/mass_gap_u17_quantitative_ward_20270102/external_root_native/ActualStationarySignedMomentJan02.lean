import ActualStationarySignedAxialIncidence432

/-! Exact constant formal curvature reading of the actual signed square
roster. Source-only until replay with the strict original donor.
This does not identify the missing native measured inc decoder. -/
namespace XuGap.ActualStationarySignedAxialIncidence432
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativeSignedPathStokes948 ActualNativeAdditiveAxialCurl851
noncomputable section
variable {n:ℕ} [NeZero n]

def formalStepAxis : Step → Fin 4
  | .inl i => i
  | .inr i => i

def formalStepSign : Step → ℝ
  | .inl _ => 1
  | .inr _ => -1

def formalSquareMoment (F:Fin 4→Fin 4→ℝ) (h:StationarySquareHit n):ℝ :=
  (h.sign:ℝ)*F h.first h.second

theorem actualSignedSquareMoment
    (F:Fin 4→Fin 4→ℝ)(x:Site n)(s t:Step):
    formalSquareMoment F (actualStationarySignedSquare x s t)=
      formalStepSign s*formalStepSign t*F (formalStepAxis s) (formalStepAxis t) := by
  rcases s with i|i <;> rcases t with j|j <;>
    simp [formalSquareMoment,actualStationarySignedSquare,formalStepAxis,formalStepSign]

theorem actualSignedHitsMoment
    (F:Fin 4→Fin 4→ℝ)(x:Site n)(s:Step)(p:List Step):
    ((actualStationarySignedHits x s p).map (formalSquareMoment F)).sum=
      formalStepSign s *
        (p.map (fun t => formalStepSign t * F (formalStepAxis s) (formalStepAxis t))).sum := by
  induction p generalizing x with
  | nil => simp [actualStationarySignedHits]
  | cons t p ih =>
    simp only [actualStationarySignedHits,List.map_cons,List.sum_cons]
    rw [actualSignedSquareMoment,ih]
    ring

end
end XuGap.ActualStationarySignedAxialIncidence432
#print axioms XuGap.ActualStationarySignedAxialIncidence432.actualSignedSquareMoment
#print axioms XuGap.ActualStationarySignedAxialIncidence432.actualSignedHitsMoment
