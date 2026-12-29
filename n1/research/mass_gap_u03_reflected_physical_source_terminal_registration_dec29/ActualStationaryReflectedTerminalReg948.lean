import XuGap.ActualStationaryReflectedFiberEntry948
import XuGap.ActualStationaryReflectedRoster948
import XuGap.ActualStationaryNativeRoster948

/-! Register the same physical pretransport COp row on the native
terminal roster, retaining actual endpoints and literal countable
label. The block conjugation is isometric, hence no new root budget. -/
noncomputable section
namespace XuGap.ActualStationaryReflectedTerminalReg948
open scoped Matrix BigOperators
open XuGap.MagneticGrid
open XuGap.ActualNativeQColor XuGap.ActualNativeColorMatrix XuGap.ActualNativeTorusWeight
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualStationaryReflectedFiber948 XuGap.ActualStationaryReflectedFiberEntry948
open XuGap.ActualStationaryReflectedRoster948
open XuGap.ActualStationaryGeneratedRoster948 XuGap.ActualStationaryNativeRoster948
open XuGap.ActualFiniteSU2OverlapU01 (Slot)
variable {n:ℕ} [NeZero n] {M L R:Type*}
local notation "PSite" => XuGap.ActualFiniteSU2OverlapU01.Site

def pushBlocks {T:Type*} (A:PSite n→PSite n→T → COp):Site n→Site n→T → COp:=
  fun x y l=>fiberPush (A ((neutralSite n).symm x) ((neutralSite n).symm y) l)

theorem pushBlocks_norm {T:Type*} (A:PSite n→PSite n→T → COp)
    (x y:Site n) (l:T):‖pushBlocks A x y l‖=‖A ((neutralSite n).symm x) ((neutralSite n).symm y) l‖:=
  fiberPush_norm _

theorem reflected_terminal_reg (A:Family (Slot n) M L 1) (B:Family (Slot n) M R 2) (u:M→ℂ)
    (r:FullIndex n→FullIndex n → (L⊕R)→ℕ) (w:FullIndex n→FullIndex n → (L⊕R)→Bool)
    (U F V:PSite n→PSite n → (L⊕R) → COp)
    (h:∀ i j l, preCoeff A B i j l =
      colorEntry (U i.1 j.1 l * F i.1 j.1 l * V i.1 j.1 l) (i.2.2,i.2.1) (j.2.2,j.2.1)):
    ∀ i j l,(nativeTerm (pushFamily A) (pushFamily B) u r w i j l).coef =
      colorEntry (pushBlocks U i.1 j.1 l * pushBlocks F i.1 j.1 l * pushBlocks V i.1 j.1 l) i.2 j.2 := by
  intro i j l
  have hh := h ((nativeSlot n).symm i) ((nativeSlot n).symm j) l
  have he:(nativeTerm (pushFamily A) (pushFamily B) u r w i j l).coef =
    star (spinPhase ((nativeSlot n).symm i).2.1) *
    preCoeff A B ((nativeSlot n).symm i) ((nativeSlot n).symm j) l *
    spinPhase ((nativeSlot n).symm j).2.1 := by cases l <;> rfl
  rw [he,hh]
  simp only [pushBlocks,←fiberPush_mul,reflected_fiber_entry]
  rfl

end XuGap.ActualStationaryReflectedTerminalReg948
end
#print axioms XuGap.ActualStationaryReflectedTerminalReg948.pushBlocks_norm
#print axioms XuGap.ActualStationaryReflectedTerminalReg948.reflected_terminal_reg
