import XuGap.ActualStationaryReflectedJet948
import XuGap.ActualNativeQuaternionicMatrix

/-! Original physical and native anti-linear symplectic reality.
The literal reflected spin coordinate has phases; conjugating the
linear matrix alone would not be the correct anti-linear map. -/
noncomputable section
namespace XuGap.ActualStationaryReflectedPair948
open scoped Matrix BigOperators
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op spinJ)
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeQuaternionicMatrix
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualStationaryReflectedJet948
variable {n:ℕ} [NeZero n]
local notation "NMat" => Matrix (FullIndex n) (FullIndex n) ℂ

def pairPhysical : Op n := fun i j =>
  if i.1=j.1 ∧ i.2.2=j.2.2 then spinJ i.2.1 j.2.1 else 0

/-- Pulled anti-linear map uses the phase at the input, not its
conjugate. This is exactly SpinRead.physical_pair. -/
theorem pairPhysical_entry (i j:Slot n):
    pairPhysical i j = spinPhase i.2.1 * jMatrix n (nativeSlot n i) (nativeSlot n j) * spinPhase j.2.1 := by
  rcases i with ⟨x,s,c⟩
  rcases j with ⟨y,t,d⟩
  by_cases hxy:x=y
  · subst y
    by_cases hcd:c=d
    · subst d
      fin_cases s <;> fin_cases t <;>
        simp [pairPhysical,spinJ,jMatrix,jRev,jSign,nativeSlot,spinLabel,spinPhase,
          XuGap.ActualNativeBandSpinReality.spinSign,Complex.I_mul_I]
    · fin_cases s <;> fin_cases t <;>
        simp [pairPhysical,hcd,jMatrix,jRev,nativeSlot,spinLabel]
  · have hn:neutralSite n x≠neutralSite n y:=fun h=>hxy ((neutralSite n).injective h)
    fin_cases s <;> fin_cases t <;>
      simp [pairPhysical,hxy,hn,jMatrix,jRev,nativeSlot,spinLabel]

end XuGap.ActualStationaryReflectedPair948
end
#print axioms XuGap.ActualStationaryReflectedPair948.pairPhysical_entry
