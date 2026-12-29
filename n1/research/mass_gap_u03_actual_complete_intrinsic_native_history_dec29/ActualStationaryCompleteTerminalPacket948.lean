import XuGap.ActualStationaryCompleteCombinedTerminal948
import XuGap.ActualStationaryCOpPacketCtor948

/-! End-to-end original terminal counted COp packet on a single
canonical actual stationary history. Per-level and terminal source
masses are the same exact rooted labels. No separate given native
terminal row cost. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteTerminalPacket948
open scoped Matrix BigOperators
open XuGap.ActualNativeQColor XuGap.ActualNativeColorMatrix
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryGeneratedRoster948 XuGap.ActualStationaryNativeRoster948
open XuGap.ActualStationaryCompleteHistoryCtor948 XuGap.ActualStationaryCompleteTerminalRegister948
open XuGap.ActualStationaryCompleteCombinedTerminal948
open XuGap.ActualStationaryCOpPretransport948 XuGap.ActualStationaryCOpPacketCtor948
open XuGap.ActualStationaryCountableNative948
variable {n:ℕ} [NeZero n] {Hist M L R:Type*}
local notation "Index" => FullIndex n

structure Terminal (P:ActualHistory Hist) (h:Hist) (ε W:ℝ) where
  A : Family Index M L 1
  B : Family Index M R 2
  u : M→ℂ
  F1 : Site n → Site n → L → COp
  F2 : Site n → Site n → R → COp
  U : Site n → Site n → (L⊕R) → COp
  V : Site n → Site n → (L⊕R) → COp
  r1 : Site n→Site n→L→ℕ
  r2 : Site n→Site n→R→ℕ
  w : Index→Index→L⊕R→Bool
  reg1 : Registration (P.r1 h (P.depth h)) F1 r1
  reg2 : Registration (P.r2 h (P.depth h)) F2 r2
  hU : ∀ x y l,‖U x y l‖≤1
  hV : ∀ x y l,‖V x y l‖≤1
  hReg : ∀ i j l,(nativeTerm A B u (actualR (combineR r1 r2)) w i j l).coef=
    colorEntry (U i.1 j.1 l*combineF F1 F2 i.1 j.1 l*V i.1 j.1 l) i.2 j.2
  hr : ∀ i j l,(torusNatDist n i.1 j.1:ℝ)≤4*(nativeTerm A B u (actualR (combineR r1 r2)) w i j l).radius
  first : ∀ i j l,‖(nativeTerm A B u (actualR (combineR r1 r2)) w i j l).first‖≤
    (if (nativeTerm A B u (actualR (combineR r1 r2)) w i j l).winding then W else ε)
  second : ∀ i j l z,(nativeTerm A B u (actualR (combineR r1 r2)) w i j l).second=some z→‖z‖≤
    (if (nativeTerm A B u (actualR (combineR r1 r2)) w i j l).winding then W else ε)
  wind : ∀ i j l,(nativeTerm A B u (actualR (combineR r1 r2)) w i j l).winding=true→
      n≤(nativeTerm A B u (actualR (combineR r1 r2)) w i j l).radius
  hA : A.absRead u
  hB : B.absRead u

variable {P:ActualHistory Hist} {h:Hist} {ε W:ℝ}
def Terminal.packet (Z:Terminal (n:=n) (M:=M) (L:=L) (R:=R) P h ε W):
    Packet (n:=n) (M:=M) (L:=L) (R:=R) P.a (P.original.terminalCost h) ε W := by
  let budget:=actual_terminal_both P h Z.F1 Z.F2 Z.r1 Z.r2 Z.reg1 Z.reg2
  exact ⟨Z.A,Z.B,Z.u,combineF Z.F1 Z.F2,Z.U,Z.V,combineR Z.r1 Z.r2,Z.w,
    Z.hU,Z.hV,Z.hReg,budget.1,budget.2.1,budget.2.2,Z.hr,Z.first,Z.second,Z.wind⟩

def Terminal.rows (Z:Terminal (n:=n) (M:=M) (L:=L) (R:=R) P h ε W):
    NativeRows n (L⊕R) (12*P.original.terminalCost h) P.a ε W :=
  Z.packet.toNative

theorem Terminal.actual_read (Z:Terminal (n:=n) (M:=M) (L:=L) (R:=R) P h ε W):
    Z.rows.raw=Z.A.read Z.u+Z.B.read Z.u :=
  Z.packet.same_raw Z.hA Z.hB

end XuGap.ActualStationaryCompleteTerminalPacket948
end

#print axioms XuGap.ActualStationaryCompleteTerminalPacket948.Terminal.rows
#print axioms XuGap.ActualStationaryCompleteTerminalPacket948.Terminal.actual_read
