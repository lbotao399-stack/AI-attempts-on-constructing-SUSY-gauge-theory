import XuGap.ActualStationaryReflectedBlockCost948
import XuGap.ActualStationaryReflectedDistance948
import XuGap.ActualStationaryCompleteTerminalPacket948

/-! The entire actual native terminal packet from one physical
terminal source. Original root registration, actual radius, winding
and mark sizes stay binding; no new native coefficient premise. -/
noncomputable section
namespace XuGap.ActualStationaryReflectedTerminalCtor948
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
open XuGap.ActualStationaryCompleteTerminalPacket948
variable {n:ℕ} [NeZero n] {M L R Hist:Type*}
local notation "PSite" => XuGap.ActualFiniteSU2OverlapU01.Site
local notation "Ix" => FullIndex n
def pushW (w:Slot n→Slot n→L⊕R→Bool):Ix→Ix→L⊕R→Bool:=
  fun i j l=>w ((nativeSlot n).symm i) ((nativeSlot n).symm j) l

def physR (r1:PSite n→PSite n→L→ℕ) (r2:PSite n→PSite n→R→ℕ)
    (i j:Slot n) (l:L⊕R):ℕ:=Sum.elim (r1 i.1 j.1) (r2 i.1 j.1) l

theorem term_read (A:Family (Slot n) M L 1) (B:Family (Slot n) M R 2) (u:M→ℂ)
    (r1:PSite n→PSite n→L→ℕ) (r2:PSite n→PSite n→R→ℕ)
    (w:Slot n→Slot n→L⊕R→Bool) (i j:Ix) (l:L⊕R):
    nativeTerm (pushFamily A) (pushFamily B) u (actualR (combineR (pushRadius r1) (pushRadius r2))) (pushW w) i j l =
      let p:=nativeTerm A B u (physR r1 r2) w ((nativeSlot n).symm i) ((nativeSlot n).symm j) l
      {p with coef:=star (spinPhase ((nativeSlot n).symm i).2.1)*p.coef*spinPhase ((nativeSlot n).symm j).2.1} := by
  cases l <;> rfl

variable {P:ActualHistory Hist} {h:Hist} {ε W:ℝ}

def reflectedTerminal (A:Family (Slot n) M L 1) (B:Family (Slot n) M R 2) (u:M→ℂ)
    (F1:PSite n → PSite n → L → COp) (F2:PSite n → PSite n → R → COp)
    (U V:PSite n → PSite n → (L⊕R) → COp)
    (r1:PSite n→PSite n→L→ℕ) (r2:PSite n→PSite n→R→ℕ)
    (w:Slot n→Slot n→L⊕R→Bool)
    (reg1:Registration (P.r1 h (P.depth h)) (pushBlocks F1) (pushRadius r1))
    (reg2:Registration (P.r2 h (P.depth h)) (pushBlocks F2) (pushRadius r2))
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
    (hA:A.absRead u) (hB:B.absRead u):
    Terminal (n:=n) (M:=M) (L:=L) (R:=R) P h ε W where
  A:=pushFamily A
  B:=pushFamily B
  u:=u
  F1:=pushBlocks F1
  F2:=pushBlocks F2
  U:=pushBlocks U
  V:=pushBlocks V
  r1:=pushRadius r1
  r2:=pushRadius r2
  w:=pushW w
  reg1:=reg1
  reg2:=reg2
  hU:=fun x y l=>(pushBlocks_norm U x y l).trans_le (hU _ _ _)
  hV:=fun x y l=>(pushBlocks_norm V x y l).trans_le (hV _ _ _)
  hReg:=by
    intro i j l
    have hh:=reflected_terminal_reg A B u (actualR (combineR (pushRadius r1) (pushRadius r2))) (pushW w)
      U (fun x y l=>Sum.elim (F1 x y) (F2 x y) l) V hReg i j l
    cases l <;> exact hh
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
  hA:=pushFamily_abs_read A u hA
  hB:=pushFamily_abs_read B u hB

end XuGap.ActualStationaryReflectedTerminalCtor948
end
#print axioms XuGap.ActualStationaryReflectedTerminalCtor948.term_read
#print axioms XuGap.ActualStationaryReflectedTerminalCtor948.reflectedTerminal
