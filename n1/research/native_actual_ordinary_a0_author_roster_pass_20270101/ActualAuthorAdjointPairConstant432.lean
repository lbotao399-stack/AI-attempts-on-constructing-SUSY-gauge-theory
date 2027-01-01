import YM.CF.Lattice.Slow

/-! Literal SU(2) adjoint pair is independent of the physical
unit reference vector. Actual source uses pairM _ = pairing. -/
namespace YM.CF.Lat
open Lattice SU SU.Pair
noncomputable section

theorem actualAuthorAdjointLocalPairConstant432 (x y : Vect) :
    localPair x = localPair y := rfl

theorem actualAuthorAdjointCfieldConstant432 {N : Side}
    (v w : Site N → Vect) : Cfield v = Cfield w := by
  unfold Cfield
  congr 1

end
end YM.CF.Lat
