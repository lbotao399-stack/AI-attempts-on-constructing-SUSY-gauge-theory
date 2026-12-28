import XuGap.OverlapInverse
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-!
# Functional calculus in a continuous family of finite kernels

Compute the sign extension once in the algebra of continuous functions
on the full compact link space. Point evaluations commute with the
functional calculus. This avoids selecting any continuous eigenframe.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace XuGap

section
variable {S X : Type*} [Fintype S] [DecidableEq S]
  [TopologicalSpace X] [CompactSpace X]

local instance spinCStar : CStarAlgebra (CBlock S) where
  norm_mul_self_le := CStarRing.norm_mul_self_le

theorem continuous_polar_family {A : X → CBlock S}
    (hc : Continuous A) (h : ∀ x, IsSelfAdjoint (A x)) :
    Continuous (fun x => polarSign (A x)) := by
  let a : C(X, CBlock S) := ⟨A,hc⟩
  have ha : IsSelfAdjoint a := by
    rw [isSelfAdjoint_iff]
    exact ContinuousMap.ext (fun x => (h x).star_eq)
  let b := cfc plateauSign a
  have he (x : X) : b x = polarSign (A x) := by
    let φ : C(X, CBlock S) →⋆ₐ[ℝ] CBlock S :=
      { toFun := fun z => z x
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        map_zero' := rfl
        map_one' := rfl
        commutes' := fun _ => rfl
        map_star' := fun _ => rfl }
    have hφ : Continuous φ := continuous_eval_const x
    exact φ.map_cfc plateauSign a plateauSign_continuous.continuousOn hφ ha (h x)
  exact b.continuous.congr he

end

variable {n : ℕ} [NeZero n]

theorem physical_kernel_continuous :
    Continuous (fun U : BoxGauge n => (physicalFrame U).kernel) := by
  have h (i : Fin 4) : Continuous (fun U : BoxGauge n => (physicalFrame U).direction i) := by
    have ha := fullShift_continuous (n := n) i
    have hb := (ha.add ha.star).const_smul (1/2 : ℝ)
    have hc := (ha.sub ha.star).const_smul (1/2 : ℝ)
    exact (continuous_const.sub hb).add (continuous_const.mul hc)
  exact continuous_const.mul (continuous_const.add (continuous_finset_sum _ fun i _ => h i))

theorem physical_sign_continuous :
    Continuous (fun U : BoxGauge n => polarSign (physicalFrame U).kernel) :=
  continuous_polar_family physical_kernel_continuous (fun U => (physicalFrame U).kernel_star)

theorem physicalOverlap_continuous : Continuous (physicalOverlap (n := n)) :=
  (continuous_const.add
    (continuous_const.mul physical_sign_continuous)).const_smul (1/2 : ℝ)

theorem free_has_open_neighbourhood (n : ℕ) [NeZero n] :
    IsOpen {U : BoxGauge n | (physicalOverlap U).det ≠ 0} ∧
      (1 : BoxGauge n) ∈ {U | (physicalOverlap U).det ≠ 0} :=
  ⟨isOpen_ne_fun physicalOverlap_continuous.matrix_det continuous_const, physicalOverlap_free_det n⟩

end XuGap

#print axioms XuGap.continuous_polar_family
#print axioms XuGap.physical_kernel_continuous
#print axioms XuGap.physical_sign_continuous
#print axioms XuGap.physicalOverlap_continuous
#print axioms XuGap.free_has_open_neighbourhood
