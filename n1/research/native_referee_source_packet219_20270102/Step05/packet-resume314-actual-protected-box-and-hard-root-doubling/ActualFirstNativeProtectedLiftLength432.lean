import ActualFirstOrderedRouteLength432
import ActualFirstNativeLocalCoverGradient432
import ActualFirstSharedSiteBondRecordCore432

/-! The common literal protected patch lift supplies the entire
root and pair route counts before period, including every FrameOrder.
No period-dependent hLen or additional path bound once actual lifted
patch box P has been registered. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
variable (N:ℕ+){I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem actualFirstNativeProtectedLiftLength432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(P:ℕ)
    (h:∀x i,|D.lift x i|≤(P:ℤ)):
    (∀x:I,(canonicalRoute (D.lift x)).length≤4*P) ∧
    (∀x u o,(actualOrderedLiftRoute o (D.lift u-D.lift x)).length≤8*P):=
  ⟨fun x=>actualFirstNativeCanonicalLengthBound432 P (D.lift x) (h x),
    fun x u o=>actualFirstOrderedPairLength432 o (D.lift u) (D.lift x) P (h u) (h x)⟩

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeProtectedLiftLength432
