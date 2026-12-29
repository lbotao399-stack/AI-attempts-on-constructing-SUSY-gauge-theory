import XuGap.ActualStationaryNativeRoster948
import XuGap.ActualStationaryCountableNative948

/-! The actual NativeRows provider's geometry remains literal source.
Exact row read agrees with the generated countable packet on the
same one/two ordered curvature slots. -/
noncomputable section
namespace XuGap.ActualStationaryNativeRosterRead948
open scoped Matrix BigOperators
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCountableNative948
open XuGap.ActualStationaryNativeRoster948
variable {n:ℕ} [NeZero n] {M L R:Type*}

theorem same_native_rows (A:Family (FullIndex n) M L 1) (B:Family (FullIndex n) M R 2)
    (u:M→ℂ) (r:FullIndex n→FullIndex n→L⊕R→ℕ)
    (w:FullIndex n→FullIndex n→L⊕R→Bool)
    {C a ε U:ℝ} (rows:NativeRows n (L⊕R) C a ε U)
    (hLit:rows.t=nativeTerm A B u r w)
    (ha:A.absRead u) (hb:B.absRead u) :
    rows.raw=A.read u+B.read u := by
  rw [NativeRows.raw,hLit]
  exact native_raw_same A B u r w ha hb

end XuGap.ActualStationaryNativeRosterRead948
end
#print axioms XuGap.ActualStationaryNativeRosterRead948.same_native_rows
