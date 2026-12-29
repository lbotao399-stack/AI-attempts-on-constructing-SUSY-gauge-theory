import XuGap.CompleteSweep

/-!
# Actual massive equation before source scaling
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} [NeZero n] (U : Config n) (m : ℝ)
    (f : Test (Slot n)) (a : Bra (Slot n))

def inserted : Ket (Slot n) :=
  (original U).comp (insertions (m:ℂ) (chargeBasis n))

def direction := f ᵥ* ((1 - overlap U) * charge)

theorem direction_charge : direction U f ᵥ* charge = -(f ᵥ* (1-overlap U)) := by
  rw [direction,Matrix.vecMul_vecMul,mul_assoc,charge_square,mul_neg,mul_one,Matrix.vecMul_neg]

omit [NeZero n] in
theorem row_scale (G : Op n) (t : ℂ) : f ᵥ* (t • G) = t • (f ᵥ* G) := by
  funext i
  simp only [Matrix.vecMul,dotProduct,Pi.smul_apply,Matrix.smul_apply,
    Finset.smul_sum,mul_smul_comm]

theorem split_mass :
    f ᵥ* massive U m = f ᵥ* overlap U + (m:ℂ) • (f ᵥ* (1-overlap U)) := by
  rw [massive,Matrix.vecMul_add,row_scale,row_scale,Matrix.vecMul_sub,Matrix.vecMul_one,
    Complex.ofReal_sub,Complex.ofReal_one]
  module

theorem complement :
    (f ᵥ* massive U m) ᵥ* charge =
      f ᵥ* charge - (1-(m:ℂ)) • direction U f := by
  rw [split_mass,Matrix.add_vecMul,Matrix.vecMul_smul,direction,
    ← Matrix.vecMul_vecMul,Matrix.vecMul_sub,Matrix.vecMul_one,Matrix.sub_vecMul]
  module

theorem move_removal :
    insertions (m:ℂ) (chargeBasis n) (remove (direction U f) a) =
      remove (direction U f) (insertions (m:ℂ) (chargeBasis n) a) -
      (m:ℂ) • centered charge (f ᵥ* (1-overlap U)) (insertions (m:ℂ) (chargeBasis n) a) := by
  rw [full_shift,direction_charge,map_neg,LinearMap.neg_apply,smul_neg]
  abel

variable {U} {β : ℝ} (ha : gaugeDensity β U ≠ 0)
include ha

theorem inserted_equation :
    inserted U m (centered charge (f ᵥ* massive U m) a) =
      -inserted U m (remove (direction U f) a) := by
  rw [inserted,LinearMap.comp_apply,LinearMap.comp_apply,insertions_field,move_removal,
    split_mass,map_add (centered charge),map_smul (centered charge),LinearMap.add_apply,
    LinearMap.smul_apply,map_add,map_smul,map_sub,map_smul,annihilator ha f,direction]
  abel

theorem physical_equation :
    fieldKet U m (centered charge (f ᵥ* massive U m) a) =
      -((1-(m:ℂ)) * fieldKet U m (remove (direction U f) a)) := by
  have h := field_contract (m := m) ha (f ᵥ* charge) a
  rw [Matrix.vecMul_vecMul,majoranaMatrix,← mul_assoc,charge_square,neg_mul,one_mul,
    Matrix.vecMul_neg,map_neg,LinearMap.neg_apply,map_neg] at h
  rw [centered_apply,map_add,complement,map_sub (remove (I := Slot n)),
    map_smul (remove (I := Slot n)),LinearMap.sub_apply,LinearMap.smul_apply,
    map_sub,map_smul,smul_eq_mul,← h]
  ring

#print axioms XuGap.OriginalMeasure.Occupied.Mass.inserted
#print axioms XuGap.OriginalMeasure.Occupied.Mass.direction
#print axioms XuGap.OriginalMeasure.Occupied.Mass.direction_charge
#print axioms XuGap.OriginalMeasure.Occupied.Mass.row_scale
#print axioms XuGap.OriginalMeasure.Occupied.Mass.split_mass
#print axioms XuGap.OriginalMeasure.Occupied.Mass.complement
#print axioms XuGap.OriginalMeasure.Occupied.Mass.move_removal
#print axioms XuGap.OriginalMeasure.Occupied.Mass.inserted_equation
#print axioms XuGap.OriginalMeasure.Occupied.Mass.physical_equation

end XuGap.OriginalMeasure.Occupied.Mass
