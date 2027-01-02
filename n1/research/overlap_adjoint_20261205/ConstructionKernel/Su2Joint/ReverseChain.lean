import Su2Joint.AllSources

/-! Iterating the physical conditional map before integration. Normal ordering gives its action on every degree over the same ordered path history. -/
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

variable (r : FixedRegulator)

def backward : (j : ℕ) → Config (Block.period r j) →
    Bra (Slot (Block.period r j)) →ₗ[ℂ] Bra r.slots
  | 0, _ => LinearMap.id
  | j+1, U => (backward j (path (n:=Block.period r j) U)).comp
    (conditional (n:=Block.period r j) U)

variable (j : ℕ) (U : Config (Block.period r j))

theorem back_transfer (p : Bra r.slots) (q : Bra (Slot (Block.period r j))) :
    reference r.geometry.n (p * backward r j U q) =
      reference (Block.period r j) (chain r j U p * q) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [backward,LinearMap.comp_apply,ih,← transfer,chain,LinearMap.comp_apply]; rfl

theorem back_bound (p : Bra (Slot (Block.period r j))) :
    exterior (spinSize r.slots (h:=2) (by norm_num)) (backward r j U p) ≤
      exterior (spinSize (Slot (Block.period r j)) (h:=2) (by norm_num)) p := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact (ih _ _).trans (conditional_bound U (refined r j).geometry.even _)

theorem back_chart (p : Bra (Slot (Block.period r j))) :
    backward r j U (wick (Block.period r j) (1/2) p) =
      wick r.geometry.n (1/2) (ExteriorAlgebra.map (Block.dilation r j U)ᵀ.vecMulLinear p) := by
  induction j with
  | zero =>
    have h : (1 : Op r.geometry.n).vecMulLinear = LinearMap.id :=
      LinearMap.ext fun u => Matrix.vecMul_one u
    rw [backward,Block.dilation,Matrix.transpose_one,h,ExteriorAlgebra.map_id]
    rfl
  | succ j ih =>
    erw [backward,LinearMap.comp_apply,conditional_chart,ih,← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map,Block.dilation,Matrix.transpose_mul]
    congr 3
    exact LinearMap.ext fun v => Matrix.vecMul_vecMul v _ _

theorem back_one : backward r j U 1 = 1 := by
  simpa only [wick_one,map_one] using back_chart r j U 1

theorem back_row (u : Test (Slot (Block.period r j))) :
    backward r j U (gen u) = gen (u ᵥ* (Block.dilation r j U)ᵀ) := by
  have h := back_chart r j U (gen u)
  rw [wick_letter,show ExteriorAlgebra.map (Block.dilation r j U)ᵀ.vecMulLinear (gen u) =
    gen (u ᵥ* (Block.dilation r j U)ᵀ) from ExteriorAlgebra.map_apply_ι _ _,wick_letter] at h
  exact h

theorem back_pair (u v : Test (Slot (Block.period r j))) :
    backward r j U (gen u * gen v) =
      gen (u ᵥ* (Block.dilation r j U)ᵀ) * gen (v ᵥ* (Block.dilation r j U)ᵀ) +
      ((1/2:ℂ) * contactForm (Block.period r j) u v -
       (1/2:ℂ) * contactForm r.geometry.n (u ᵥ* (Block.dilation r j U)ᵀ)
        (v ᵥ* (Block.dilation r j U)ᵀ)) • (1:Bra r.slots) := by
  have h := back_chart r j U (gen u * gen v)
  have he (w) : ExteriorAlgebra.map (Block.dilation r j U)ᵀ.vecMulLinear (gen w) =
    gen (w ᵥ* (Block.dilation r j U)ᵀ) := ExteriorAlgebra.map_apply_ι _ _
  rw [wick_pair,map_sub,map_smul,back_one,map_mul (ExteriorAlgebra.map _),he,he,wick_pair] at h
  rw [eq_add_of_sub_eq h,sub_smul]
  abel

end XuGap.Su2Construction.Joint
end
