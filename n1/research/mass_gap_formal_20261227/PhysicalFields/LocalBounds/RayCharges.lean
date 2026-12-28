import LocalBounds.FrameCoordinates

/-!
Rotating the dotted charge by a spinor rotates its undotted adjoint
by the conjugate coefficients. The mixed relation and trace follow
from the original physical superalgebra.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} (S : Superalgebra D)
    {z p : Z}
local notation "EndD" => Module.End ℂ D

def Compose.undottedCharge (z : Z) := conj z.1 • S.Q 0 + conj z.2 • S.Q 1

def Compose.mixedRay (z p : Z) :=
  conj z.1 • rowGenerator S 0 p + conj z.2 • rowGenerator S 1 p

theorem Compose.charge_pair (z : Z) (x y : D) :
    ⟪undottedCharge S z x,y⟫_ℂ = ⟪x,spinCharge S z y⟫_ℂ := by
  simp only [undottedCharge,spinCharge,LinearMap.add_apply,LinearMap.smul_apply,
    inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,starRingEnd_apply,
    star_star,S.adj]

theorem Compose.mixed_ray (z p : Z) :
    undottedCharge S z * spinCharge S p + spinCharge S p * undottedCharge S z =
      (2:ℂ) • mixedRay S z p := by
  have t (i j : Fin 2) : S.Q i * S.bar j =
      (2:ℂ) • bispinor S.P i j - S.bar j * S.Q i :=
    eq_sub_of_add_eq (S.mixed i j)
  simp only [undottedCharge,spinCharge,mixedRay,rowGenerator,add_mul,mul_add,
    smul_mul_assoc,mul_smul_comm,t]
  module

theorem Compose.equal_chirality (A : Fin 2 → EndD)
    (anti : ∀ i j, A i * A j + A j * A i = 0) (z p : Z) :
    (z.1 • A 0 + z.2 • A 1) * (p.1 • A 0 + p.2 • A 1) +
      (p.1 • A 0 + p.2 • A 1) * (z.1 • A 0 + z.2 • A 1) = 0 := by
  have diag (i : Fin 2) : A i * A i = 0 := by
    have e : (2:ℂ) • (A i * A i) = 0 := by rw [two_smul,anti]
    exact (smul_eq_zero.mp e).resolve_left (by norm_num)
  have off : A 0 * A 1 = -(A 1 * A 0) := eq_neg_of_add_eq_zero_left (anti 0 1)
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,diag,off]
  module

theorem Compose.mixed_trace (hz : det z (perp z) = 1) :
    mixedRay S z z + mixedRay S (perp z) (perp z) = (2:ℂ) • S.P 0 := by
  have h : mixedRay S z z + mixedRay S (perp z) (perp z) =
      (2 * det z (perp z)) • S.P 0 := by
    simp [mixedRay,rowGenerator,perp,det,bispinor]
    module
  rw [h,hz,mul_one]

theorem Compose.mixed_null (z : Z) : mixedRay S z z = vectorGenerator S (direction z) :=
  (null_row S z).symm

theorem Compose.mixed_comm {U : EndD} (h : ∀ i, Commute (S.P i) U) (z p : Z) :
    Commute (mixedRay S z p) U := by
  have a (i j : Fin 2) : Commute (bispinor S.P i j) U := by
    unfold bispinor
    split_ifs
    · exact (h 0).add_left (h 3)
    · exact (h 0).sub_left (h 3)
    · exact (h 1).sub_left ((h 2).smul_left _)
    · exact (h 1).add_left ((h 2).smul_left _)
  have b (i) : Commute (rowGenerator S i p) U :=
    ((a i 0).smul_left _).add_left ((a i 1).smul_left _)
  exact ((b 0).smul_left _).add_left ((b 1).smul_left _)

#print axioms XuGap.Compose.charge_pair
#print axioms XuGap.Compose.mixed_ray
#print axioms XuGap.Compose.equal_chirality
#print axioms XuGap.Compose.mixed_trace
#print axioms XuGap.Compose.mixed_null
#print axioms XuGap.Compose.mixed_comm
end XuGap
