import ActualStationarySignedAxialIncidence432

/-! Construct original allowed signed centered incidence roster on actual
native Site, Link and Step. Source candidate (not the missing measured
ActualStationaryAxisIncidence type). The true measured root/route choice
must be registered before substituting this bank. -/
namespace XuGap.ActualStationarySignedAxialIncidence432
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativeSignedPathStokes948 ActualNativeAdditiveAxialCurl851
noncomputable section
variable {n:ℕ}[NeZero n]

/-- Original allowed signed nearest lift, with positive tie. If the
actual selected history records a different tie, use its actual roster. -/
def centeredAxisLift (root x:Site n)(j:Fin 4):ℤ :=
  let d := ((coord x j).val+n-(coord root j).val)%n
  if 2*d≤n then (d:ℤ) else (d:ℤ)-(n:ℤ)

def signedAxisRun (j:Fin 4)(d:ℤ):List Step :=
  List.replicate d.natAbs (if 0≤d then Sum.inl j else Sum.inr j)

def centeredAxisRoute (root x:Site n):List Step :=
  (List.ofFn fun i:Fin 4=>signedAxisRun i (centeredAxisLift root x i)).flatten

def centeredAxisBefore (root x:Site n)(j:Fin 4):List Step :=
  ((List.ofFn fun i:Fin 4=>if i<j then signedAxisRun i (centeredAxisLift root x i)
    else []).flatten)

def centeredAxisPrefix (root x:Site n)(j:Fin 4):List Step :=
  centeredAxisBefore root x j ++ signedAxisRun j (centeredAxisLift root x j)

def centeredAxisTail (root x:Site n)(j:Fin 4):List Step :=
  ((List.ofFn fun i:Fin 4=>if j<i then signedAxisRun i (centeredAxisLift root x i)
    else []).flatten)

def centeredActualOrdinaryHits (root:Site n)(e:Link n):List (StationarySquareHit n) :=
  (actualStationarySignedHits
    (endSigned root (centeredAxisPrefix root e.1 e.2)) (Sum.inl e.2)
    (centeredAxisTail root e.1 e.2)).map
    (fun h=>{h with sign := -h.sign})

/-- The centered representative may wrap at half the period, even when
the physical stored link does not cross the coordinate seam. Keep the
full actual positive period path at the prefix prior to its j-run. -/
def centeredActualWinding (root:Site n)(e:Link n):Option (Site n × List Step) :=
  if centeredAxisLift root e.1 e.2=((n/2:ℕ):ℤ) then
    some (endSigned root (centeredAxisBefore root e.1 e.2),List.replicate n (Sum.inl e.2))
  else none

def centeredActualIncidenceEval (a:Cochain n)(root:Site n)(e:Link n):ℝ :=
  ((centeredActualOrdinaryHits root e).map (StationarySquareHit.eval a)).sum +
    match centeredActualWinding root e with
    | none=>0
    | some (x,p)=>signedAdditivePath a x p

end
end XuGap.ActualStationarySignedAxialIncidence432
