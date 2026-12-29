import XuGap.ActualStationaryNativeFundamentalDeckWord944

/-! A physical short lifted query roster with the same positive
forward-edge base deck for every repeated occurrence admits an
actual local corrected Config. This is an extension only on the
retained query keys, not a global fundamental magnetic trivialization. -/
namespace XuGap.ActualStationaryLocalCorrectedFundamental944
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config SU2)
open XuGap.NativePTransitions947
open XuGap.ActualStationaryNativePhysicalStep948
open XuGap.ActualStationaryFundamentalDeckCorrection944
noncomputable section
variable {n:ℕ} {I:Type*}

def localCorrected (A:Config n) (q:I→Query n) (k:I→Shift):Config n:=
  by
    classical
    exact fun z=> if h:∃ i,q i=z then trueCoverLink A z.1 z.2 (k (Classical.choose h)) else A z

theorem localCorrected_at (A:Config n) (q:I→Query n) (k:I→Shift)
    (hk:∀ i j,q i=q j→k i=k j) (i:I):
    localCorrected A q k (q i)=trueCoverLink A (q i).1 (q i).2 (k i):=by
  classical
  unfold localCorrected
  rw [dif_pos (show ∃ j,q j=q i from ⟨i,rfl⟩)]
  congr 1
  exact hk _ i (Classical.choose_spec (show ∃ j,q j=q i from ⟨i,rfl⟩))

theorem localCorrected_off (A:Config n) (q:I→Query n) (k:I→Shift) (z:Query n)
    (h:¬∃ i,q i=z):
    localCorrected A q k z=A z:=by
  classical
  unfold localCorrected
  exact dif_neg h

end
end XuGap.ActualStationaryLocalCorrectedFundamental944
#print axioms XuGap.ActualStationaryLocalCorrectedFundamental944.localCorrected_at
#print axioms XuGap.ActualStationaryLocalCorrectedFundamental944.localCorrected_off
