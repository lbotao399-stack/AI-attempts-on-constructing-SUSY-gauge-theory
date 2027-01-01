import ActualOrdinaryPhysicalSignedMesh432
import ActualHistorySignedCoordinateMetric432
import ActualOrdinaryBarePositiveRowGram432

/-! Complete actual signed direct curvature Gram pairing in a
single real physical mesh mode. The two ordered directions are
only a proof reindex of the six true sorted physical faces. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualSignedLinkPhase432 (h:ActualHistorySignedCoordinate432)(p:HistMomentum)(i:Fin 4):ℂ:=
  if h.2 i then 1 else -Complex.exp (-Complex.I*p (h.1 i))

theorem actualSignedQPhase432 (h:ActualHistorySignedCoordinate432)(p:HistMomentum)(i:Fin 4):
    histQ (actualHistorySignedMomentum432 h p) i=actualSignedLinkPhase432 h p i*histQ p (h.1 i):=by
  unfold histQ actualHistorySignedMomentum432 actualSignedLinkPhase432
  by_cases hi:h.2 i
  · simp [hi]
  · simp only [hi,if_false,mul_neg]
    have he:Complex.exp (-Complex.I*p (h.1 i))*Complex.exp (Complex.I*p (h.1 i))=1:=by
      rw [←Complex.exp_add]
      simp
    linear_combination -he

theorem actualSignedLinkPhaseUnit432 (h:ActualHistorySignedCoordinate432)(p:HistMomentum)
    (hr:∀i,(p i).im=0)(i:Fin 4):
    star (actualSignedLinkPhase432 h p i)*actualSignedLinkPhase432 h p i=1:=by
  unfold actualSignedLinkPhase432
  by_cases hi:h.2 i
  · simp [hi]
  · simp only [hi,if_false,map_neg,neg_mul_neg]
    have hR:star (p (h.1 i))=p (h.1 i):=by apply Complex.ext <;> simp [hr]
    rw [←Complex.exp_conj,map_mul,map_neg,Complex.conj_I,hR,neg_neg,←Complex.exp_add]
    simp

def actualSignedMomentumAmplitude432 (h:ActualHistorySignedCoordinate432)
    (p:HistMomentum)(v:Fin 4→ℂ)(i:Fin 4):ℂ:=
  actualSignedLinkPhase432 h p i*v (h.1 i)

def actualOrderedPhysicalCurl432 (p:HistMomentum)(v:Fin 4→ℂ)(i j:Fin 4):ℂ:=
  histQ p i*v j-histQ p j*v i

theorem actualSignedOrderedCurl432 (h:ActualHistorySignedCoordinate432)(p:HistMomentum)
    (v:Fin 4→ℂ)(i j:Fin 4):
    actualOrderedPhysicalCurl432 (actualHistorySignedMomentum432 h p)
      (actualSignedMomentumAmplitude432 h p v) i j=
    actualSignedLinkPhase432 h p i*actualSignedLinkPhase432 h p j*
      actualOrderedPhysicalCurl432 p v (h.1 i) (h.1 j):=by
  unfold actualOrderedPhysicalCurl432 actualSignedMomentumAmplitude432
  rw [actualSignedQPhase432,actualSignedQPhase432]
  ring

theorem actualSignedOrderedCurlPair432 (h:ActualHistorySignedCoordinate432)(p:HistMomentum)
    (hr:∀i,(p i).im=0)(u v:Fin 4→ℂ)(i j:Fin 4):
    star (actualOrderedPhysicalCurl432 (actualHistorySignedMomentum432 h p)
        (actualSignedMomentumAmplitude432 h p u) i j)*
      actualOrderedPhysicalCurl432 (actualHistorySignedMomentum432 h p)
        (actualSignedMomentumAmplitude432 h p v) i j=
      star (actualOrderedPhysicalCurl432 p u (h.1 i) (h.1 j))*
        actualOrderedPhysicalCurl432 p v (h.1 i) (h.1 j):=by
  rw [actualSignedOrderedCurl432,actualSignedOrderedCurl432]
  simp only [map_mul]
  have hi:=actualSignedLinkPhaseUnit432 h p hr i
  have hj:=actualSignedLinkPhaseUnit432 h p hr j
  calc
    _=(star (actualSignedLinkPhase432 h p i)*actualSignedLinkPhase432 h p i)*
      (star (actualSignedLinkPhase432 h p j)*actualSignedLinkPhase432 h p j)*
      (star (actualOrderedPhysicalCurl432 p u (h.1 i) (h.1 j))*
        actualOrderedPhysicalCurl432 p v (h.1 i) (h.1 j)):=by ring
    _=_:=by rw [hi,hj,one_mul,one_mul]

def actualHistoryPairFace432 (i j:Fin 4)(h:i≠j):HistFace 2:=
  ⟨{i,j},by simp [h]⟩

def actualHistoryOrderedFaceWeight432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)(i j:Fin 4):ℂ:=
  if h:i=j then 0 else actualRegularHentry S p (actualHistoryPairFace432 i j h)

theorem actualHistorySignedPairFace432 (h:ActualHistorySignedCoordinate432)(i j:Fin 4)(hij:i≠j):
    actualHistorySignedFace432 h (actualHistoryPairFace432 i j hij)=
      actualHistoryPairFace432 (h.1 i) (h.1 j) (fun he=>hij (h.1.injective he)):=by
  apply Subtype.ext
  simp [actualHistorySignedFace432,actualHistoryPairFace432]

theorem actualHistorySignedOrderedFaceWeight432 (S:ActualDiagonalPoleSplit)(h:ActualHistorySignedCoordinate432)
    (hS:ActualHistorySignedSplit432 S h)(p:HistMomentum)(i j:Fin 4):
    actualHistoryOrderedFaceWeight432 S (actualHistorySignedMomentum432 h p) i j=
      actualHistoryOrderedFaceWeight432 S p (h.1 i) (h.1 j):=by
  unfold actualHistoryOrderedFaceWeight432
  by_cases hij:i=j
  · subst j; simp
  · have hp:h.1 i≠h.1 j:=fun he=>hij (h.1.injective he)
    simp only [hij,hp,dif_neg]
    rw [actualHistorySignedHentry432 S h hS,actualHistorySignedPairFace432]

def actualHistoryOrderedCurvatureGram432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)(u v:Fin 4→ℂ):ℂ:=
  (1/2:ℂ)*∑i:Fin 4,∑j:Fin 4,
    actualHistoryOrderedFaceWeight432 S p i j*
      (star (actualOrderedPhysicalCurl432 p u i j)*actualOrderedPhysicalCurl432 p v i j)

theorem actualHistorySignedOrderedGram432 (S:ActualDiagonalPoleSplit)(h:ActualHistorySignedCoordinate432)
    (hS:ActualHistorySignedSplit432 S h)(p:HistMomentum)(hr:∀i,(p i).im=0)(u v:Fin 4→ℂ):
    actualHistoryOrderedCurvatureGram432 S (actualHistorySignedMomentum432 h p)
      (actualSignedMomentumAmplitude432 h p u) (actualSignedMomentumAmplitude432 h p v)=
      actualHistoryOrderedCurvatureGram432 S p u v:=by
  unfold actualHistoryOrderedCurvatureGram432
  simp_rw [actualHistorySignedOrderedFaceWeight432 S h hS,
    actualSignedOrderedCurlPair432 h p hr]
  congr 1
  trans ∑i:Fin 4,∑j:Fin 4,actualHistoryOrderedFaceWeight432 S p (h.1 i) j*
    (star (actualOrderedPhysicalCurl432 p u (h.1 i) j)*actualOrderedPhysicalCurl432 p v (h.1 i) j)
  · apply Finset.sum_congr rfl
    intro i _
    exact h.1.sum_comp _
  · exact h.1.sum_comp _

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistorySignedOrderedGram432
