import XuGap.ActualStationaryNativeRosterCtor948

noncomputable section
namespace XuGap.ActualStationaryNativeRosterCtorRead948
open scoped Matrix BigOperators
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeStationaryRows XuGap.ActualStationaryCountableRows948
open XuGap.ActualStationaryCountableNative948
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryNativeRoster948
open XuGap.ActualStationaryNativeRosterRead948

set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 10000
variable {n:ℕ} [NeZero n] {M L R:Type*}
variable (A:Family (FullIndex n) M L 1) (B:Family (FullIndex n) M R 2)
variable (u:M→ℂ) (r:FullIndex n→FullIndex n→L⊕R→ℕ)
variable (w:FullIndex n→FullIndex n→L⊕R→Bool)
variable (z:FullIndex n→FullIndex n→L⊕R→ℂ) (C a ε U:ℝ)
local notation "T" => nativeTerm A B u r w

/-- Actual marked slot constructor. The literal source supplies these
geometric witnesses before taking the absolutely convergent row read. -/
theorem nativeRows_read
    (hr : ∀ i j l, (torusNatDist n i.1 j.1 : ℝ) ≤ 4*(T i j l).radius)
    (hc : ∀ i j l, ‖(T i j l).coef‖ ≤ ‖z i j l‖)
    (h1 : ∀ i j l, ‖(T i j l).first‖ ≤ if (T i j l).winding then U else ε)
    (h2 : ∀ i j l v, (T i j l).second = some v → ‖v‖ ≤ if (T i j l).winding then U else ε)
    (hw : ∀ i j l, (T i j l).winding = true → n ≤ (T i j l).radius)
    (hs : ∀ i j, Summable (fun l => rootedCost a (z i j l) (T i j l).radius))
    (hl : ∀ i, ∑ j, ∑' l, rootedCost a (z i j l) (T i j l).radius ≤ C)
    (hR : ∀ j, ∑ i, ∑' l, rootedCost a (z i j l) (T i j l).radius ≤ C) :
    A.absRead u → B.absRead u →
    (XuGap.ActualStationaryNativeRosterCtor948.nativeRows A B u r w z C a ε U hr hc h1 h2 hw hs hl hR).raw=A.read u+B.read u := by
  intro ha hb
  exact same_native_rows A B u r w _ rfl ha hb

end XuGap.ActualStationaryNativeRosterCtorRead948
end
#print axioms XuGap.ActualStationaryNativeRosterCtorRead948.nativeRows_read
