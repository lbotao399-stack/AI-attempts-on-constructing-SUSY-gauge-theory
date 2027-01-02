import OriginalActualNativeCanonicalLiftPath851
import OriginalActualGeneratedSeedGeometry851

/-! Literal first declaration prefix of ActualOldUncutPhysicalCellEquivCore432.
The original unrelated cell equivalence imported a duplicate native Site
definition in the coherent ordinary graph. These are the exact unchanged
physical residue declarations; full physical cell equivalence is separate. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851
abbrev MidResidue (L:ℕ):=Fin 4→Fin L
def registeredResidue {n:ℕ}(L:ℕ)(hL:0<L)(x:Site n):MidResidue L:=
  fun i=>⟨((coord x i).val+(L-1)/2)%L,Nat.mod_lt _ hL⟩
def actualCenteredMidResidue (L:ℕ)(r:MidResidue L):LiftVector:=
  fun μ=>((r μ).val:ℤ)-(((L-1)/2:ℕ):ℤ)
end Step17Source.Occupied.HardTwo
