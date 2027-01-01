import B7ActualOldLiteralHistoryPrimitiveExternalFiber432
import ActualOldHistoryPhysicalCell432
import ActualOldHistorySameXCompression432

/-! Literal current variable m column, free end and compression
contour corrector external-spin geometry. The compression summand
is retained; only its spin is forgotten. A Fourier coefficient
can depend on spin; the actual route, lift and read cannot. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
noncomputable section
variable {N M:ℕ+}{Read:Type}

def actualOldCompressionPhysicalEndpoint432:
    SpinCompression N M→Paper.Lattice N⊕Paper.Lattice M
  | .inl i=>.inl i.val.1
  | .inr i=>.inr i.val.1

theorem actualOldCompressionSameFiberSite432 (L:ℕ)
    (i j:SpinCompression N M)
    (h:actualOldCompressionPhysicalEndpoint432 i=actualOldCompressionPhysicalEndpoint432 j):
    actualSpinCompressionFineSite L i=actualSpinCompressionFineSite L j:=by
  cases i <;> cases j <;>
    simp_all [actualOldCompressionPhysicalEndpoint432,actualSpinCompressionFineSite]

theorem actualOldCompressionSameFiberOffset432 (L:ℕ)(hL:0<L)
    (i j:SpinCompression N M)
    (h:actualOldCompressionPhysicalEndpoint432 i=actualOldCompressionPhysicalEndpoint432 j):
    actualSpinCompressionOffset L hL i=actualSpinCompressionOffset L hL j:=by
  cases i <;> cases j <;>
    simp_all [actualOldCompressionPhysicalEndpoint432,actualSpinCompressionOffset,
      actualSpinCompressionCellIndex]

theorem actualOldCompressionSameFiberLift432 (L:ℕ)(hL:0<L)
    (i i' j j':SpinCompression N M)
    (hi:actualOldCompressionPhysicalEndpoint432 i=actualOldCompressionPhysicalEndpoint432 i')
    (hj:actualOldCompressionPhysicalEndpoint432 j=actualOldCompressionPhysicalEndpoint432 j')
    (z:LiftVector):
    actualSpinCompressionLift L hL i j z=actualSpinCompressionLift L hL i' j' z:=by
  simp only [actualSpinCompressionLift,
    actualOldCompressionSameFiberOffset432 L hL i i' hi,
    actualOldCompressionSameFiberOffset432 L hL j j' hj]

def actualOldHistoryCellCorrectorExternal432
    (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)(ζ:ℂ)
    (V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    ActualOldColorPathExternalFiber432
      (actualOldHistoryCellCorrectorBank432 (N:=N)(M:=M) hs s ζ V cut readMap a)
      actualOldCompressionPhysicalEndpoint432 actualOldCompressionPhysicalEndpoint432 where
  shape _ _ _ _ _ _:=Equiv.refl _
  sameLift i i' j j' hi hj p:=actualOldCompressionSameFiberLift432 s.L s.positive i i' j j' hi hj p
  sameRead i i' j j' hi hj p:=by
    change (actualOccupiedPaperReadList (actualSpinCompressionFineSite s.L i)
      (canonicalRoute (actualSpinCompressionLift s.L s.positive i j p))).flatMap readMap=
      (actualOccupiedPaperReadList (actualSpinCompressionFineSite s.L i')
      (canonicalRoute (actualSpinCompressionLift s.L s.positive i' j' p))).flatMap readMap
    rw [actualOldCompressionSameFiberSite432 s.L i i' hi,
      actualOldCompressionSameFiberLift432 s.L s.positive i i' j j' hi hj p]
  sameWeight i i' j j' hi hj p:=by
    change Real.exp (a*(canonicalRoute (actualSpinCompressionLift s.L s.positive i j p)).length)=
      Real.exp (a*(canonicalRoute (actualSpinCompressionLift s.L s.positive i' j' p)).length)
    rw [actualOldCompressionSameFiberLift432 s.L s.positive i i' j j' hi hj p]

def actualOldHistoryCurrentSExternal432
    (s:ActualSmoothOccupiedStep)(X:Paper.GaugeField N)(cut:Paper.Lattice N)
    (a:ℝ)(readMap:(Paper.Lattice N×Fin 4)→List Read):
    ActualOldColorPathExternalFiber432
      (actualOldHistoryCurrentS432 (N:=N)(M:=M) s X cut a readMap)
      Prod.fst Prod.fst where
  shape i i' j j' hi hj:=by
    rcases i with ⟨x,c⟩
    rcases i' with ⟨x',c'⟩
    rcases j with ⟨y,d⟩
    rcases j' with ⟨y',d'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    exact Equiv.refl _
  sameRead i i' j j' hi hj p:=by
    rcases i with ⟨x,c⟩
    rcases i' with ⟨x',c'⟩
    rcases j with ⟨y,d⟩
    rcases j' with ⟨y',d'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl
  sameLift i i' j j' hi hj p:=by
    rcases i with ⟨x,c⟩
    rcases i' with ⟨x',c'⟩
    rcases j with ⟨y,d⟩
    rcases j' with ⟨y',d'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl
  sameWeight i i' j j' hi hj p:=by
    rcases i with ⟨x,c⟩
    rcases i' with ⟨x',c'⟩
    rcases j with ⟨y,d⟩
    rcases j' with ⟨y',d'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl

def actualOldHistoryFreeParticleExternal432
    (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
    (X:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    ActualOldColorPathExternalFiber432
      (actualOldHistoryFreeParticleEndBank432 (N:=N)(M:=M) hs s X cut readMap a)
      Prod.fst Prod.fst where
  shape i i' j j' hi hj:=by
    rcases i with ⟨x,c⟩
    rcases i' with ⟨x',c'⟩
    rcases j with ⟨y,d⟩
    rcases j' with ⟨y',d'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    exact Equiv.refl _
  sameRead i i' j j' hi hj p:=by
    rcases i with ⟨x,c⟩
    rcases i' with ⟨x',c'⟩
    rcases j with ⟨y,d⟩
    rcases j' with ⟨y',d'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl
  sameLift i i' j j' hi hj p:=by
    rcases i with ⟨x,c⟩
    rcases i' with ⟨x',c'⟩
    rcases j with ⟨y,d⟩
    rcases j' with ⟨y',d'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl
  sameWeight i i' j j' hi hj p:=by
    rcases i with ⟨x,c⟩
    rcases i' with ⟨x',c'⟩
    rcases j with ⟨y,d⟩
    rcases j' with ⟨y',d'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl

def actualOldHistoryFreeHoleExternal432
    (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
    (X:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    ActualOldColorPathExternalFiber432
      (actualOldHistoryFreeHoleEndBank432 (N:=N)(M:=M) hs s X cut readMap a)
      Prod.fst Prod.fst where
  shape i i' j j' hi hj:=by
    rcases i with ⟨x,c⟩
    rcases i' with ⟨x',c'⟩
    rcases j with ⟨y,d⟩
    rcases j' with ⟨y',d'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    exact Equiv.refl _
  sameRead i i' j j' hi hj p:=by
    rcases i with ⟨x,c⟩
    rcases i' with ⟨x',c'⟩
    rcases j with ⟨y,d⟩
    rcases j' with ⟨y',d'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl
  sameLift i i' j j' hi hj p:=by
    rcases i with ⟨x,c⟩
    rcases i' with ⟨x',c'⟩
    rcases j with ⟨y,d⟩
    rcases j' with ⟨y',d'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl
  sameWeight i i' j j' hi hj p:=by
    rcases i with ⟨x,c⟩
    rcases i' with ⟨x',c'⟩
    rcases j with ⟨y,d⟩
    rcases j' with ⟨y',d'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl

end
end Step17Source.Occupied.Marked
