import ActualBufferedPhysicalTape432
/-! Same original tape opposite plane is the actual half-period
of each lattice, not an independently chosen new support band.
The base period grows by the genuine Vale.grows law. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scree YM.CF.Scroll YM.CF.Brace YM.CF.Dial YM.CF.Buffered YM.CF.Vale YM.Lattice
noncomputable section
set_option maxHeartbeats 500000
theorem actualBufferedTapeOppositePlane432(m B L:Side)(k:ℕ):
    actualBufferedPlaneAt432 ((Vale.cell m B L 0).val:ℤ) L k=
      ((Vale.cell m B L k).val:ℤ):=by
  induction k with
  | zero=>simp [actualBufferedPlaneAt432]
  | succ k ih =>
    rw [←actualBufferedPlaneStep432,ih,Vale.grows m B L k]
    change (L.val:ℤ)*((Vale.cell m B L k).val:ℤ)=(((Vale.cell m B L k).val*L.val:ℕ):ℤ)
    push_cast
    ring
end
end Paper
#print axioms Paper.actualBufferedTapeOppositePlane432
