import ActualFirstCompactNativeMIDInput432
import ActualOldNativeFirstSignedRawMIDRead432

/-! The exact original doubled Paper hard MID read identifies the
previously checked whole compact log-input with both literal physical
raw stored links. The source curve is the same physical inserted
field via the original cut coordinate map. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Topology
open Filter
noncomputable section
set_option quotPrecheck false
variable (N:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local notation "A"=>ActualFrameInput (N*2).val

def actualFirstCompactPhysicalHardRoot432(y:Site N.val):Site (N*2).val:=
    (siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN y))

theorem actualFirstCompactMIDSamePhysicalRead432(V:ℝ→Paper.GaugeField (N*2))(a:A)
    (hV:∀t,sourceConfig (N*2) cutF (V t)=actualOldPhysicalInsertedField432 (fun _=>1) (t • a))(t:ℝ):
    actualFirstRawMIDConfig432 N cutN (V t)=
      actualFirstCompactNativeMIDField432 N (actualFirstCompactPhysicalHardRoot432 N cutF cutN) a t:=by
  funext e
  rw [actualFirstMIDNativeLinkRead432 N cutF cutN (V t) e,hV t]
  unfold actualFirstCompactNativeMIDField432 actualFirstCompactOrderedPair432 actualOldPhysicalInsertedField432 actualFirstCompactPhysicalHardRoot432
  simp only [mul_one,Pi.smul_apply]
  rfl

theorem actualFirstCompactMIDSamePhysicalLogRead432(V:ℝ→Paper.GaugeField (N*2))(a:A)
    (hV:∀t,sourceConfig (N*2) cutF (V t)=actualOldPhysicalInsertedField432 (fun _=>1) (t • a)):
    ∀ᶠ t in 𝓝 (0:ℝ),actualOldPhysicalInsertedField432 (fun _=>1)
      (actualFirstCompactNativeMIDLogInput432 N (actualFirstCompactPhysicalHardRoot432 N cutF cutN) a t)=
      actualFirstRawMIDConfig432 N cutN (V t):=by
  filter_upwards [actualFirstCompactNativeMIDLogInputReentry432 N (actualFirstCompactPhysicalHardRoot432 N cutF cutN) a] with t ht
  rw [ht,actualFirstCompactMIDSamePhysicalRead432 N cutF cutN V a hV t]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstCompactMIDSamePhysicalRead432
#print axioms Step17Source.Occupied.HardTwo.actualFirstCompactMIDSamePhysicalLogRead432
