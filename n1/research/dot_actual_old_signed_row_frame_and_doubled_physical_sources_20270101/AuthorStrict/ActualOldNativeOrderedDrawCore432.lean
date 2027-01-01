import ActualOldNativeFineModeIndexEquiv432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
-- Exact declaration-only split from ActualOrdinaryA0NativeStationaryMeanLiftMultiplicity432.
abbrev ActualA0NativeOrderedDraw432(L J:ℕ):Type:=Fin J→Fin 4→Fin L
def actualA0NativeOrderedDrawOffset432(L J:ℕ)(d:ActualA0NativeOrderedDraw432 L J):LiftVector:=
  fun k=>∑j:Fin J,(((d j k).val:ℤ)-(((L-1)/2:ℕ):ℤ))
end Step17Source.Occupied.Marked
