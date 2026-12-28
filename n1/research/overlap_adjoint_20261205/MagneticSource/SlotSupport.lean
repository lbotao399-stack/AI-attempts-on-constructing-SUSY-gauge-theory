import SlotProduct

/-!
# One adjoint path ends at exactly one site
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Op Slot)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite stepVector_opposite opposite_opposite axisBlocks)
open XuGap.ActualNativeTorusWeight (torusShift torusShift_add torusShift_zero)
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualMagneticPathTransport
open XuGap.ActualNativeFinitePath
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeInverseSum (liftFreq radius)
open XuGap.MagneticSpin947 (Spin)
variable {n : ℕ} [NeZero n] {A : Config n} {δ D : ℝ}
open XuGap.ActualNativeBandKernel (KOp KOp_weighted_summable KOp_weighted_uniform)
open XuGap.ActualNativeSobolev (freqEnergy freqEnergy_nonneg)
open XuGap.ActualNativeInverseSum (freq_comparison liftFreq_radius_pos invRadius invRadius_nonneg)
variable {M R : ℝ}

open XuGap.NativeFourierGradient947 (coordinateStep)
variable {B : ℝ} {d : Band A B} {u v w t : Fields n}
open Matrix
variable {s : Selection} {K : ℕ}

omit [NeZero n] in
theorem unit_place (i : RootColor n) (k : Fin 4) (x : Site n) (a : x ≠ i.1) :
    fieldUnit i k x = 0 := by
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro l
  change flatten n (fieldUnit i k) (x,l,j) = 0
  rw [fieldUnit,LinearEquiv.apply_symm_apply,Pi.single_eq_of_ne]
  intro e
  exact a (congrArg Prod.fst e)

theorem path_norm_slot (i : RoutedSlot) (A : Config n) (x : Site n) :
    ‖(i.atSite A x).2‖ ≤ 1 := by
  apply self_inner_test _ zero_le_one
  let v := (i.atSite A x).2
  change ‖⟪v,LinearMap.adjoint (walk A i.path) (fieldUnit (x,i.color) i.spin)⟫_ℂ‖ ≤ 1*‖v‖
  rw [LinearMap.adjoint_inner_right,unit_entry,norm_star,one_mul]
  change ‖pathField A i.path v x i.color i.spin‖ ≤ ‖v‖
  exact (slot_field (pathField A i.path v) (x,i.spin,i.color)).trans_eq (path_isometry _ _ _)

theorem path_slot_support (i : RoutedSlot) (A : Config n) (x : Site n) (y : Site n)
    (k : Fin 4) (j : Fin 3) (a : y ≠ moveBy i.path x) :
    flatten n (i.atSite A x).2 (y,k,j) = 0 := by
  let e := fieldUnit (y,j) k
  have b : pathField A i.path e x = 0 := by
    apply norm_eq_zero.mp
    rw [path_value,along_norm]
    change ‖fieldUnit (y,j) k (moveBy i.path x)‖ = 0
    rw [unit_place _ _ _ (Ne.symm a),norm_zero]
  have c : ⟪(i.atSite A x).2,e⟫_ℂ = 0 := by
    rw [RoutedSlot.atSite,LinearMap.adjoint_inner_left,←inner_conj_symm,unit_entry]
    change star (star (pathField A i.path e x i.color i.spin)) = 0
    simp [b]
  rw [show e = fieldUnit (y,j) k from rfl,unit_entry] at c
  exact star_eq_zero.mp c

theorem routed_cost (i : RoutedSlot) (A : Config n) (x : Site n) :
    slotSum (i.atSite A x).2 ≤ 12 := by
  rw [slotSum,Fintype.sum_prod_type,sum_eq_single (moveBy i.path x)]
  · refine (sum_le_sum fun j _ => (slot_field (i.atSite A x).2
      (moveBy i.path x,j)).trans (path_norm_slot i A x)).trans_eq ?_
    simp
  · intro y _ a
    exact sum_eq_zero fun j _ => by rw [path_slot_support _ _ _ _ _ _ a,norm_zero]
  · simp

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.unit_place
#print axioms XuGap.MagneticGrid.path_norm_slot
#print axioms XuGap.MagneticGrid.path_slot_support
#print axioms XuGap.MagneticGrid.routed_cost
