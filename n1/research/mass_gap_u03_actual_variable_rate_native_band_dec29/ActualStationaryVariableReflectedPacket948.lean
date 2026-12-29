import XuGap.ActualStationaryReflectedTerminalCtor948
import XuGap.ActualStationaryVariableTerminalBoth948
import XuGap.ActualStationaryVariableReflectedRegister948

/-! The entire actual native terminal packet from one physical
terminal source. Original root registration, actual radius, winding
and mark sizes stay binding; no new native coefficient premise. -/
noncomputable section
namespace XuGap.ActualStationaryVariableReflectedPacket948
open scoped Matrix BigOperators
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Slot)
open XuGap.ActualNativeQColor XuGap.ActualNativeColorMatrix XuGap.ActualNativeTorusWeight
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeStationaryRows
open XuGap.ActualStationaryReflectedDistance948 XuGap.ActualStationaryReflectedRoster948
open XuGap.ActualStationaryReflectedTerminalReg948 XuGap.ActualStationaryReflectedBlockCost948
open XuGap.ActualStationaryGeneratedRoster948 XuGap.ActualStationaryNativeRoster948
open XuGap.ActualStationaryCompleteHistoryCtor948 XuGap.ActualStationaryCompleteTerminalRegister948
open XuGap.ActualStationaryCompleteCombinedTerminal948 XuGap.ActualStationaryCOpPretransport948
open XuGap.ActualStationaryCOpPacketCtor948
open XuGap.ActualStationaryCompleteRosterHistory948
open XuGap.ActualStationaryVariableTerminalRegister948 XuGap.ActualStationaryVariableTerminalBoth948
open XuGap.ActualStationaryReflectedTerminalCtor948
variable {n:ℕ} [NeZero n] {M L R:Type*} {a1 a2 ε W:ℝ}
local notation "PSite" => XuGap.ActualFiniteSU2OverlapU01.Site
local notation "Ix" => FullIndex n
def variableReflectedPacket (T1:RootedRoster 1 a1) (T2:RootedRoster 2 a2) (A:Family (Slot n) M L 1) (B:Family (Slot n) M R 2) (u:M→ℂ)
    (F1:PSite n → PSite n → L → COp) (F2:PSite n → PSite n → R → COp)
    (U V:PSite n → PSite n → (L⊕R) → COp)
    (r1:PSite n→PSite n→L→ℕ) (r2:PSite n→PSite n→R→ℕ)
    (w:Slot n→Slot n→L⊕R→Bool)
    (reg1:RateFreeRegistration T1 (pushBlocks F1) (pushRadius r1))
    (reg2:RateFreeRegistration T2 (pushBlocks F2) (pushRadius r2))
    (hU:∀ x y l,‖U x y l‖≤1) (hV:∀ x y l,‖V x y l‖≤1)
    (hReg:∀ i j l,preCoeff A B i j l =
      colorEntry (U i.1 j.1 l * Sum.elim (F1 i.1 j.1) (F2 i.1 j.1) l * V i.1 j.1 l) (i.2.2,i.2.1) (j.2.2,j.2.1))
    (hr:∀ i j l,(originalDist i.1 j.1:ℝ)≤4*(nativeTerm A B u (physR r1 r2) w i j l).radius)
    (hf:∀ i j l,‖(nativeTerm A B u (physR r1 r2) w i j l).first‖≤
      (if (nativeTerm A B u (physR r1 r2) w i j l).winding then W else ε))
    (hs:∀ i j l z,(nativeTerm A B u (physR r1 r2) w i j l).second=some z→‖z‖≤
      (if (nativeTerm A B u (physR r1 r2) w i j l).winding then W else ε))
    (hw:∀ i j l,(nativeTerm A B u (physR r1 r2) w i j l).winding=true→n≤
      (nativeTerm A B u (physR r1 r2) w i j l).radius)
    : Packet (n:=n) (M:=M) (L:=L) (R:=R) (min a1 a2) (T1.mass+T2.mass) ε W where
  A:=pushFamily A
  B:=pushFamily B
  u:=u
  F:=combineF (pushBlocks F1) (pushBlocks F2)
  U:=pushBlocks U
  V:=pushBlocks V
  r:=combineR (pushRadius r1) (pushRadius r2)
  w:=pushW w
  hU:=fun x y l=>(pushBlocks_norm U x y l).trans_le (hU _ _ _)
  hV:=fun x y l=>(pushBlocks_norm V x y l).trans_le (hV _ _ _)
  hReg:=by
    intro i j l
    have hh:=reflected_terminal_reg A B u (actualR (combineR (pushRadius r1) (pushRadius r2))) (pushW w)
      U (fun x y l=>Sum.elim (F1 x y) (F2 x y) l) V hReg i j l
    cases l <;> exact hh
  hS:=(variable_terminal_both T1 T2 _ _ _ _ reg1 reg2).1
  hrow:=(variable_terminal_both T1 T2 _ _ _ _ reg1 reg2).2.1
  hcol:=(variable_terminal_both T1 T2 _ _ _ _ reg1 reg2).2.2
  hr:=by
    intro i j l
    rw [term_read]
    change (torusNatDist n i.1 j.1:ℝ)≤4*(nativeTerm A B u (physR r1 r2) w ((nativeSlot n).symm i) ((nativeSlot n).symm j) l).radius
    rw [←reflected_distance i j]
    exact hr _ _ _
  first:=by
    intro i j l
    rw [term_read]
    exact hf _ _ _
  second:=by
    intro i j l z hz
    rw [term_read] at hz ⊢
    exact hs _ _ _ _ hz
  wind:=by
    intro i j l hz
    rw [term_read] at hz ⊢
    exact hw _ _ _ hz

end XuGap.ActualStationaryVariableReflectedPacket948
end
#print axioms XuGap.ActualStationaryVariableReflectedPacket948.variableReflectedPacket
