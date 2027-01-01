import Step05ActualNativeSignedGradient432
import ActualOldNativeWaveEndpointCore432

/-! The actual signed affine cut acts on the exact finite native
plane wave by one constant phase and the signed-permuted momentum. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

def rawTopNativeSignedMesh432(h:RawTopOrdinarySignedChannel432)(m:LiftVector):LiftVector:=
  fun i=>if h.2 i then m (h.1 i) else -m (h.1 i)

def rawTopNativeSignedIntegerDisplace432(h:RawTopOrdinarySignedChannel432)(x:Site N.val):LiftVector:=
  fun j=>if h.2 (h.1.symm j) then ((coord x (h.1.symm j)).val:ℤ)
    else -((coord x (h.1.symm j)).val:ℤ)

theorem rawTopNativeSignedSiteShift432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(x:Site N.val):
    toNativeSite (rawTopOrdinarySignedNativeSite432 N cut center h x)=
      actualOldNativePeriodicLift432
        (toNativeSite (rawTopOrdinarySignedNativeSite432 N cut center h (rawTopOrdinaryNativeOfCoord432 N 0)))
        (rawTopNativeSignedIntegerDisplace432 h x):=by
  funext j
  change actualOldNativeCoord432 _ j=actualOldNativeCoord432 _ j+_
  unfold rawTopOrdinarySignedNativeSite432
  simp only [rawTopNativeRawOfCoordInv432,rawTopOrdinaryCutCoord432,
    rawTopNativeRawCoordEq432,rawTopNativeSignedIntegerDisplace432]
  simp only [Pi.zero_apply]
  by_cases hb:h.2 (h.1.symm j)
  · simp [hb,actualOldNativeCoord432]
    ring
  · simp [hb,actualOldNativeCoord432]
    ring

theorem rawTopNativeSignedWavePhase432(h:RawTopOrdinarySignedChannel432)(m:LiftVector)(x:Site N.val):
    Complex.exp (Complex.I*(dotLift (actualPhysicalMeshMomentum432 N m)
      (rawTopNativeSignedIntegerDisplace432 h x):ℂ))=
      actualOldNativePeriodicWave432 (rawTopNativeSignedMesh432 h m) x:=by
  unfold dotLift actualOldNativePeriodicWave432 actualPhysicalCenteredMeshWave432
  push_cast
  simp only [Int.cast_zero,sub_zero]
  rw [Finset.mul_sum,Complex.exp_sum,←Equiv.prod_comp h.1]
  apply Finset.prod_congr rfl
  intro i _
  unfold rawTopNativeSignedIntegerDisplace432 actualPhysicalMeshMomentum432 rawTopNativeSignedMesh432
  simp only [Equiv.symm_apply_apply]
  have hx:((toNativeSite x i).val:ℕ)=(coord x i).val:=by
    exact ZMod.val_natCast_of_lt (coord x i).isLt
  rw [hx]
  by_cases hb:h.2 i <;> simp [hb] <;> congr 1 <;> ring

theorem rawTopNativeSignedWaveRead432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(m:LiftVector)(x:Site N.val):
    actualOldNativePeriodicWave432 m (rawTopOrdinarySignedNativeSite432 N cut center h x)=
      actualOldNativePeriodicWave432 m (rawTopOrdinarySignedNativeSite432 N cut center h
        (rawTopOrdinaryNativeOfCoord432 N 0))*
      actualOldNativePeriodicWave432 (rawTopNativeSignedMesh432 h m) x:=by
  unfold actualOldNativePeriodicWave432 at *
  rw [rawTopNativeSignedSiteShift432]
  rw [actualPhysicalCenteredMeshWaveShift432]
  rw [rawTopNativeSignedWavePhase432]
  rfl
theorem rawTopNativeSignedSiteInjective432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432):
    Function.Injective (rawTopOrdinarySignedNativeSite432 N cut center h):=by
  intro x y hxy
  apply (actualOldNativeSiteEquiv432 N).injective
  funext i
  change actualOldNativeCoord432 x i=actualOldNativeCoord432 y i
  have he:=congrArg (fun z:Site N.val=>actualOldNativeCoord432 z (h.1 i)) hxy
  unfold rawTopOrdinarySignedNativeSite432 at he
  simp only [rawTopNativeRawOfCoordInv432,Equiv.symm_apply_apply,rawTopOrdinaryCutCoord432,
    rawTopNativeRawCoordEq432] at he
  by_cases hb:h.2 i
  · simp [hb] at he
    linear_combination he
  · simp [hb] at he
    exact he

def rawTopNativeSignedSiteEquiv432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432):Site N.val≃Site N.val:=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (rawTopNativeSignedSiteInjective432 cut center h))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedWaveRead432
