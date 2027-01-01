import ActualOldNativeTreeRelativeFinePlaquettesComplete432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldOffsetCenteredBounds432(L:ℕ)(hL:0<L)(x:Site n)(j:Fin 4):
    0≤actualOldNativeCenteredOffset432 L x j+(((L-1)/2:ℕ):ℤ) ∧
    actualOldNativeCenteredOffset432 L x j+(((L-1)/2:ℕ):ℤ)<(L:ℤ):=by
  unfold actualOldNativeCenteredOffset432
  have h:=Nat.mod_lt ((coord x j).val+(L-1)/2) hL
  omega

end
end Step17Source.Occupied.Marked
