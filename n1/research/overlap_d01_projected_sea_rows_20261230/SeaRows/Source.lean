import SeaRows.Rows
import XuGap.ExteriorEquation

/-! The original field order and the left-source order. Eliminate one last argument directly in the admitted finite exterior algebra at positive mass. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]
variable {β m : ℝ} {U : Config n} (h : Active β U m)

open OriginalMeasure.Occupied hiding raw

def raised (U : Config n) (m : ℝ) (g : Row n) : Row n :=
  g ᵥ* (raw U m * -charge)

include h in
theorem raised_inverse (g : Row n) : raised U m g ᵥ* majoranaMatrix U m = g := by
  have q : (-charge : Op n) * charge = 1 := by rw [neg_mul,charge_square,neg_neg]
  rw [raised,majoranaMatrix,Matrix.vecMul_vecMul,mul_assoc (raw U m),
    ← mul_assoc (-charge),q,one_mul,left_inverse h,Matrix.vecMul_one]

include h in
theorem remove_last (g : Row n) (a : Bra (Slot n)) :
    fieldKet U m (OriginalMeasure.Occupied.raw g a) = fieldKet U m (remove (raised U m g) a) := by
  have e := field_contract (m:=m) h.1 (raised U m g) a
  rw [raised_inverse h] at e
  exact e

include h in
theorem two_field (f g : Row n) :
    fieldWord U m 2 ![f,g] = line (raw U m) g f * vacuum U m := by
  have e : fieldWord U m 2 ![f,g] = fieldKet U m
      (OriginalMeasure.Occupied.raw g (OriginalMeasure.Occupied.raw f 1)) := by
    rw [← field_read]
    simp [blade,raw_apply,gen,ExteriorAlgebra.ιMulti_succ_apply,Matrix.vecTail]
  rw [e,remove_last h,remove_raw,remove_empty,map_zero,sub_zero,map_smul,
    field_empty,smul_eq_mul,raised,line,Matrix.dotProduct_mulVec]

include h in
theorem two_left (f g : Row n) :
    leftSourceCoefficient U m 2 ![f,g] = vacuum U m * line (raw U m) f g := by
  rw [leftSourceCoefficient,two_field h,flip_row (raw_charge h) g f]
  norm_num
  ring

include h in
theorem two_center (f g : Row n) :
    leftSourceCoefficient U m 2 ![f ᵥ* (1-overlap U),g] =
      vacuum U m * line (center U m) f g := by
  rw [two_left h,line,line,Matrix.dotProduct_mulVec (f ᵥ* _),Matrix.vecMul_vecMul,
    ← mul_assoc (1 - overlap U),center_order h,Matrix.dotProduct_mulVec]

include h in
theorem projected_center (f g : Row n) (c : ℝ) :
    leftSourceCoefficient U m 2 ![(f ᵥ* heightProjection U c) ᵥ* (1-overlap U),g] =
      vacuum U m * piece U (center U m) f g c := by
  rw [two_center h,piece,line,line,Matrix.dotProduct_mulVec (f ᵥ* _),Matrix.vecMul_vecMul,
    ← mul_assoc (heightProjection U c),Matrix.dotProduct_mulVec]

include h in
theorem projected_raw (f g : Row n) (c : ℝ) :
    leftSourceCoefficient U m 2 ![f ᵥ* heightProjection U c,g] =
      vacuum U m * piece U (raw U m) f g c := by
  rw [two_left h,piece,line,line,Matrix.dotProduct_mulVec (f ᵥ* _),Matrix.vecMul_vecMul,
    ← mul_assoc (heightProjection U c),Matrix.dotProduct_mulVec]

#print axioms XuGap.SeaRows.raised
#print axioms XuGap.SeaRows.raised_inverse
#print axioms XuGap.SeaRows.remove_last
#print axioms XuGap.SeaRows.two_field
#print axioms XuGap.SeaRows.two_left
#print axioms XuGap.SeaRows.two_center
#print axioms XuGap.SeaRows.projected_center
#print axioms XuGap.SeaRows.projected_raw

end XuGap.SeaRows
