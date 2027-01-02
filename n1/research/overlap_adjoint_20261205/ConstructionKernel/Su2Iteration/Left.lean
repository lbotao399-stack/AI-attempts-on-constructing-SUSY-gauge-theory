import Su2Block.Normal
import XuGap.ExteriorEquation

/-! Conversion of the original right equation to the left Grassmann derivative. The sign comes from the involution, with no inverse of the fermion matrix. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open CliffordAlgebra

def coordinate (i : Slot n) : Module.Dual ℂ (Test (Slot n)) := LinearMap.proj i

theorem coordinate_pairing (i : Slot n) : Occupied.pairing (Pi.single i 1) = coordinate i := by
  apply LinearMap.ext
  intro u
  change Pi.single i 1 ⬝ᵥ u = u i
  rw [single_dotProduct,one_mul]

theorem left_equation [NeZero n] {β : ℝ} {U : Config n} (h : gaugeDensity β U ≠ 0)
    (m : ℝ) (i : Slot n) (p : Bra (Slot n)) :
    fieldKet U m (gen (majoranaMatrix U m i) * p) =
      - fieldKet U m (contractLeft (coordinate i) p) := by
  have he := field_contract (m:=m) h (Pi.single i 1) (involute p)
  rw [raw_apply,Matrix.single_vecMul,one_smul,last_letter,involute_involute] at he
  have hd := delete_right (involute p) (coordinate i)
  rw [involute_involute,← coordinate_pairing] at hd
  rw [he,← coordinate_pairing,hd,map_neg,neg_neg]
  rfl

theorem gen_swap (u v : Test (Slot n)) : gen u * gen v = -(gen v * gen u) :=
  eq_neg_iff_add_eq_zero.mpr (ExteriorAlgebra.ι_add_mul_swap _ _)

theorem coordinate_step (i : Slot n) (u : Test (Slot n)) (p : Bra (Slot n)) :
    contractLeft (coordinate i) (gen u * p) =
      u i • p - gen u * contractLeft (coordinate i) p :=
  contractLeft_ι_mul _ _ _

theorem delete_product (d : Module.Dual ℂ (Test (Slot n))) (p q : Bra (Slot n)) :
    contractLeft d (p * q) = contractLeft d p * q + involute p * contractLeft d q := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap z =>
    rw [contractLeft_algebraMap_mul,contractLeft_algebraMap,zero_mul,zero_add,AlgHom.commutes]
  | add a b ha hb =>
    rw [add_mul,map_add,ha,hb,map_add,map_add,add_mul,add_mul]
    abel
  | ι_mul a u ha =>
    rw [mul_assoc,contractLeft_ι_mul,ha,contractLeft_ι_mul,map_mul,involute_ι,sub_mul,
      smul_mul_assoc,mul_add,neg_mul,neg_mul,mul_assoc,mul_assoc]
    abel

end XuGap.Su2Construction.Block
end
