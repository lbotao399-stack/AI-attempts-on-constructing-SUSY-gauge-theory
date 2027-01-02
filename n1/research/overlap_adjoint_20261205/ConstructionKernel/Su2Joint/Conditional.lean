import Su2Joint.Radius

/-! The actual reverse mean and a square root of the complete conditional covariance, including the identity action on every source tag. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {J : Type} (U : Config (n*3))

def reverseRows : Test (Slot (n*3)) →ₗ[ℂ] Split (n*3) (Slot n) :=
  (spread U).vecMulLinear.prod (mean U)ᵀ.vecMulLinear

def reverseTagged (J : Type) : Test (Slot (n*3) ⊕ J) →ₗ[ℂ] Split (n*3) (Slot n ⊕ J) :=
  ((spread U).vecMulLinear.comp (spin (Slot (n*3)) J)).prod (withTags (mean U)ᵀ.vecMulLinear J)

def conditional : Bra (Slot (n*3)) →ₗ[ℂ] Bra (Slot n) := gaussianMap (reverseRows U)

def tagged (J : Type) : Bra (Slot (n*3) ⊕ J) →ₗ[ℂ] Bra (Slot n ⊕ J) :=
  gaussianMap (reverseTagged U J)

theorem tagged_row [Fintype J] (ρ : Weights J) (u : Test (Slot (n*3) ⊕ J)) :
    len (reverseTagged U J u).1 +
        (rowSize (Slot n) ρ (h:=2) (by norm_num)).cost (reverseTagged U J u).2 ≤
      (rowSize (Slot (n*3)) ρ (h:=2) (by norm_num)).cost u := by
  let v := spin (Slot (n*3)) J u
  let q := tagCost ρ (tags (Slot (n*3)) J u)
  change len (v ᵥ* spread U) + (2 * len (v ᵥ* (mean U)ᵀ) + q) ≤ 2 * len v + q
  rw [← add_assoc]
  exact add_le_add (radius_two U v) le_rfl

variable [NeZero n]

theorem conditional_bound (e : Even n) (p : Bra (Slot (n*3))) :
    exterior (spinSize (Slot n) (h:=2) (by norm_num)) (conditional U p) ≤
      exterior (spinSize (Slot (n*3)) (h:=2) (by norm_num)) p :=
  gaussian_contraction (e.mul_right 3) (spinSize (Slot n) (h:=2) (by norm_num))
    (reverseRows U) (spinSize (Slot (n*3)) (h:=2) (by norm_num)) (fun u => radius_two U u) p

theorem tagged_bound [Fintype J] (ρ : Weights J) (e : Even n) (p : Bra (Slot (n*3) ⊕ J)) :
    exterior (rowSize (Slot n) ρ (h:=2) (by norm_num)) (tagged U J p) ≤
      exterior (rowSize (Slot (n*3)) ρ (h:=2) (by norm_num)) p :=
  gaussian_contraction (e.mul_right 3) (rowSize (Slot n) ρ (h:=2) (by norm_num))
    (reverseTagged U J) (rowSize (Slot (n*3)) ρ (h:=2) (by norm_num)) (tagged_row U ρ) p

end XuGap.Su2Construction.Joint
end
