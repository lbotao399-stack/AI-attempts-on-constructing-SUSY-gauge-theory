import PhysicalSector.Differences
import LatticeGap.Nonfree

/-! Raw ordered moments of Gaussian fields in a single vacuum.
The mean and each of the two-point functions may depend on the vacuum. -/

noncomputable section
open MeasureTheory GoT LatticeGap LatticeGap.Zero
open scoped InnerProductSpace
namespace PhysicalSector
variable {T : Theory}

theorem mv_add (x y : E4) (h : Test) : mv (x+y) h = mv y (mv x h) := by
  ext z
  simp only [mv_apply, sub_sub, add_comm x y]

theorem shifted_mean (W : Wightman T) (V : T.L) (f : Test) (x : E4) :
    mean T (T.field V (mv x f)) = mean T (T.field V f) := by
  unfold mean
  rw [← (T.U.trans x).inner_map_map (T.Ω : T.H) (T.field V f T.Ω : T.H),
    W.vacuum_trans, field_mv W, vac_mv W]

theorem shifted_pair (W : Wightman T) (U V : T.L) (f g : Test) (x : E4) :
    mean T (T.field U (mv x f) * T.field V (mv x g)) = mean T (T.field U f * T.field V g) := by
  unfold mean
  simp only [Module.End.mul_apply]
  rw [← (T.U.trans x).inner_map_map (T.Ω : T.H) (T.field U f _ : T.H),
    W.vacuum_trans, field_mv W]
  congr 4
  refine Subtype.ext ?_
  change _ = T.U.trans x (T.field V g T.Ω : T.H)
  rw [field_mv W, vac_mv W]

theorem mean_sub (A B : Module.End ℂ T.U.smooth) :
    mean T (A - B) = mean T A - mean T B := by
  simp only [mean, LinearMap.sub_apply, Submodule.coe_sub, inner_sub_right]

theorem mean_smul (z : ℂ) (A : Module.End ℂ T.U.smooth) :
    mean T (z • A) = z * mean T A := by
  simp only [mean, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right]

theorem centred_pair (W : Wightman T) (U V : T.L) (f g : Test) (x : E4) :
    mean T (centred T U (mv x f) * centred T V (mv x g)) =
      mean T (centred T U f * centred T V g) := by
  simp only [centred, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    mean_sub, mean_smul, shifted_mean W, shifted_pair W]

/-- Telescope the four subtractions before any fields are permuted. -/
theorem four_sub (A B C D : Module.End ℂ T.U.smooth) :
    let A' := A - mean T A • 1
    let B' := B - mean T B • 1
    let C' := C - mean T C • 1
    let D' := D - mean T D • 1
    mean T (A * B * C * D) =
      mean T (A' * B' * C' * D') +
      mean T (mean T A • (B * C * D)) +
      mean T (mean T B • (A' * C * D)) +
      mean T (mean T C • (A' * B' * D)) +
      mean T (mean T D • (A' * B' * C')) := by
  simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    mean_sub, mean_smul]
  ring

#print axioms PhysicalSector.mv_add
#print axioms PhysicalSector.shifted_mean
#print axioms PhysicalSector.shifted_pair
#print axioms PhysicalSector.mean_sub
#print axioms PhysicalSector.mean_smul
#print axioms PhysicalSector.centred_pair
#print axioms PhysicalSector.four_sub
end PhysicalSector
