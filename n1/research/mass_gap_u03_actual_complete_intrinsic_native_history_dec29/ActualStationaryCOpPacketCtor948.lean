import XuGap.ActualStationaryCOpNativeBudget948

/-! Bundled literal physical block data and native geometry.
The native row constructor receives actual derived COp coefficient
and rooted budget without duplicating the term source. -/
noncomputable section
namespace XuGap.ActualStationaryCOpPacketCtor948
open scoped Matrix BigOperators
open XuGap.ActualNativeColorMatrix XuGap.ActualNativeQColor
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryGeneratedRoster948 XuGap.ActualStationaryNativeRoster948
open XuGap.ActualStationaryCountableNative948 XuGap.ActualStationaryNativeRosterCtor948
open XuGap.ActualStationaryCOpPretransport948 XuGap.ActualStationaryCOpNativeBudget948
variable {n:ℕ} [NeZero n] {M L R:Type*}
local notation "Index" => FullIndex n
local notation "Blocks" => Site n → Site n → (L⊕R) → COp

structure Packet (a T ε W:ℝ) where
  A : Family Index M L 1
  B : Family Index M R 2
  u : M→ℂ
  F : Blocks
  U : Blocks
  V : Blocks
  r : Site n→Site n→L⊕R→ℕ
  w : Index→Index→L⊕R→Bool
  hU : ∀ x y l,‖U x y l‖≤1
  hV : ∀ x y l,‖V x y l‖≤1
  hReg : ∀ i j l,(nativeTerm A B u (actualR r) w i j l).coef=
      colorEntry (U i.1 j.1 l*F i.1 j.1 l*V i.1 j.1 l) i.2 j.2
  hS : ∀ x y,Summable (fun l=>‖F x y l‖*((1+(r x y l:ℝ))*Real.exp (a*r x y l)))
  hrow : ∀ x,∑ y,∑' l,‖F x y l‖*((1+(r x y l:ℝ))*Real.exp (a*r x y l))≤T
  hcol : ∀ y,∑ x,∑' l,‖F x y l‖*((1+(r x y l:ℝ))*Real.exp (a*r x y l))≤T
  hr : ∀ i j l,(torusNatDist n i.1 j.1:ℝ)≤4*(nativeTerm A B u (actualR r) w i j l).radius
  first : ∀ i j l,‖(nativeTerm A B u (actualR r) w i j l).first‖≤
      (if (nativeTerm A B u (actualR r) w i j l).winding then W else ε)
  second : ∀ i j l z,(nativeTerm A B u (actualR r) w i j l).second=some z→‖z‖≤
      (if (nativeTerm A B u (actualR r) w i j l).winding then W else ε)
  wind : ∀ i j l,(nativeTerm A B u (actualR r) w i j l).winding=true→
      n≤(nativeTerm A B u (actualR r) w i j l).radius

variable {a T ε W:ℝ}

def Packet.toNative (P:Packet (n:=n) (M:=M) (L:=L) (R:=R) a T ε W) :
    NativeRows n (L⊕R) (12*T) a ε W := by
  let hbudget:=actual_COp_native_budget P.A P.B P.u P.F P.r P.w a T P.hS P.hrow P.hcol
  let hcoef:=actual_COp_native_coef P.A P.B P.u P.F P.U P.V P.r P.w P.hU P.hV P.hReg
  exact ⟨actualZ P.F,nativeTerm P.A P.B P.u (actualR P.r) P.w,P.hr,hcoef,P.first,P.second,P.wind,
    hbudget.1,hbudget.2.1,hbudget.2.2⟩

theorem Packet.same_raw (P:Packet (n:=n) (M:=M) (L:=L) (R:=R) a T ε W)
    (ha:P.A.absRead P.u) (hb:P.B.absRead P.u):
    P.toNative.raw=P.A.read P.u+P.B.read P.u :=
  native_raw_same P.A P.B P.u (actualR P.r) P.w ha hb

end XuGap.ActualStationaryCOpPacketCtor948
end

#print axioms XuGap.ActualStationaryCOpPacketCtor948.Packet.toNative
#print axioms XuGap.ActualStationaryCOpPacketCtor948.Packet.same_raw
