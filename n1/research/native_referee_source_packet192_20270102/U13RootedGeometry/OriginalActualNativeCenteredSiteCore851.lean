import XuGap.ActualFiniteSU2OverlapU01
import OriginalActualNativeCanonicalLiftPath851
import Mathlib.Tactic

/-! Exact native centered torus site/parent geometry extracted before
owner/frozen row wrappers. Original namespaces and definitions. -/
namespace XuGap.ActualNativeFaceSelectorBall851
abbrev Site (n:ℕ):=Fin 4→ZMod n
end XuGap.ActualNativeFaceSelectorBall851
namespace XuGap.ActualGeneratedSeedGeometry851
open ActualFiniteSU2OverlapU01
noncomputable section
abbrev NativeSite (n:ℕ):=ActualNativeFaceSelectorBall851.Site n
variable {n m:ℕ}[NeZero n][NeZero m]

def toNativeSite (x:ActualFiniteSU2OverlapU01.Site m):NativeSite m:=
  fun μ=>((coord x μ).val:ZMod m)

/-- Literal centered cell parent (odd L, n=L*m in the physical fit).
ZMod handles a wrap after adding the half-cell shift. -/
def nativeCenteredParent (L:ℕ)(x:ActualFiniteSU2OverlapU01.Site n):NativeSite m:=
  fun μ=>(((coord x μ).val+(L-1)/2)/L:ℕ)

omit [NeZero n] [NeZero m] in
theorem nativeCenteredParentVal (L:ℕ)(x:ActualFiniteSU2OverlapU01.Site n)(μ:Fin 4):
    (nativeCenteredParent (m:=m) L x μ).val=(((coord x μ).val+(L-1)/2)/L)%m:=by
  simp [nativeCenteredParent,ZMod.val_natCast]

end
end XuGap.ActualGeneratedSeedGeometry851
#print axioms XuGap.ActualGeneratedSeedGeometry851.nativeCenteredParentVal
