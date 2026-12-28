import PathTaylor
import KernelTest

/-!
# Shortest lifted paths in the reflected frame
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 advance)
open XuGap.ActualMagneticSignedPaths (Step stepVector axisBlocks)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.NativePTransitions947 (Vec)
open XuGap.MagneticSpin947 (Spin gamma)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin)

def shortest (z : Index) : List Step :=
  axisBlocks (fun i => (z i).toNat) (fun i => (-z i).toNat)

theorem shortest_end (z : Index) : displacement stepVector (shortest z) = z := by
  funext i
  rw [XuGap.ActualMagneticSignedPaths.displacement_balance]
  simp only [XuGap.ActualMagneticSignedPaths.balance,shortest,
    XuGap.ActualMagneticSignedPaths.count_axisBlocks,↓reduceIte,Bool.false_eq_true]
  omega

theorem shortest_length (z : Index) : ((shortest z).length:ℝ) = indexLength z := by
  have h : (shortest z).length = ∑ i : Fin 4, (z i).natAbs := by
    rw [shortest,axisBlocks,List.length_flatMap]
    simp only [List.map_map,show List.finRange 4 = List.ofFn (fun i : Fin 4 => i) from rfl,
      List.map_ofFn,List.sum_ofFn,Function.comp_apply,List.length_append,List.length_replicate]
    apply Finset.sum_congr rfl
    intro i _
    omega
  rw [h,indexLength,Nat.cast_sum]
  simp only [Int.cast_natAbs,Int.cast_abs]

theorem reflected_length (z : Index) : indexLength (winding z) = indexLength z := by
  simp [indexLength,winding,Fin.sum_univ_four]

theorem reflected_entry (z : Index) (i : Fin 4) :
    winding z i = if i = 2 then -z i else z i := by
  fin_cases i <;> rfl

def toSpin : Spin →ₗᵢ[ℂ] Spin where
  toFun v := asSite.symm (toPhysical v)
  map_add' u v := by
    apply PiLp.ext
    intro i
    change toPhysical (u+v) i = toPhysical u i + toPhysical v i
    fin_cases i <;> simp [toPhysical,mul_add]
    ring
  map_smul' c v := by
    apply PiLp.ext
    intro i
    change toPhysical (c • v) i = c * toPhysical v i
    fin_cases i <;> simp [toPhysical] <;> ring
  norm_map' u := by
    have h : ⟪(asSite.symm (toPhysical u) : Spin), asSite.symm (toPhysical u)⟫_ℂ = ⟪u,u⟫_ℂ := by
      conv_lhs => rw [PiLp.inner_apply]; simp only [RCLike.inner_apply']
      exact spin_unitary u u
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
    have a : ‖(asSite.symm (toPhysical u) : Spin)‖^2 = ‖u‖^2 := by exact_mod_cast h
    change ‖(asSite.symm (toPhysical u) : Spin)‖ = ‖u‖
    nlinarith [norm_nonneg (asSite.symm (toPhysical u) : Spin), norm_nonneg u]

theorem spin_surjective : Function.Surjective toSpin := by
  intro v
  refine ⟨toLandau (asSite v),?_⟩
  apply asSite.injective
  exact inverse_right (asSite v)

def fromSpin : Spin ≃ₗᵢ[ℂ] Spin := (LinearIsometryEquiv.ofSurjective toSpin spin_surjective).symm

theorem spin_cancel (v : Spin) : toSpin (fromSpin v) = v :=
  (LinearIsometryEquiv.ofSurjective toSpin spin_surjective).apply_symm_apply _

def readColor (j : Fin 3) : Fiber →ₗ[ℂ] Spin :=
  fromSpin.toLinearEquiv.toLinearMap.comp (PiLp.projₗ 2 (fun _ : Fin 3 => Spin) j)

theorem readColor_norm (j : Fin 3) (v : Fiber) : ‖readColor j v‖ ≤ ‖v‖ := by
  change ‖fromSpin (v j)‖ ≤ ‖v‖
  rw [fromSpin.norm_map]
  exact PiLp.norm_apply_le v j

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.shortest_end
#print axioms XuGap.MagneticGrid.shortest_length
#print axioms XuGap.MagneticGrid.reflected_length
#print axioms XuGap.MagneticGrid.reflected_entry
#print axioms XuGap.MagneticGrid.spin_surjective
#print axioms XuGap.MagneticGrid.spin_cancel
#print axioms XuGap.MagneticGrid.readColor_norm
