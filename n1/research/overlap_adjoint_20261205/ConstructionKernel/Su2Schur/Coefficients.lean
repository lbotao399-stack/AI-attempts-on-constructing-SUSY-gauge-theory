import Su2Schur.Gram
import Su2Joint.Expansion

/-! All orders of the centered and translated polynomial. The decomposition sums over subsets of rows, applying the Gram estimate once per subset. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open CliffordAlgebra
variable {n l : ℕ}


variable {H : Op l} {k : ℕ}

theorem centered_keep (hh : Hᵀ = -H) (u : Test (Slot n)) (p : Joint.Polynomial l (Slot n)) :
    centered n hh (ι _ (keep l (Slot n) u) * p) = gen u * centered n hh p := by
  have h : splitForm n H (keep l (Slot n) u) = 0 := by
    apply LinearMap.ext
    intro w
    change form H 0 w.1 = 0
    rw [map_zero,LinearMap.zero_apply]
  rw [centered_step,h,map_zero,LinearMap.zero_apply,map_zero,sub_zero]
  rfl

theorem new_row (hh : Hᵀ = -H) (s : Size (Slot n)) (f : Fin k → Test (Slot l))
    (w : Split l (Slot n)) (p : Joint.Polynomial l (Slot n)) :
    exterior s (centered n hh (selectedNoise (Slot n) f * (ι _ w * p))) ≤
      exterior s (centered n hh (selectedNoise (Slot n) (Fin.snoc f w.1) * p)) +
      s.cost w.2 * exterior s (centered n hh (selectedNoise (Slot n) f * p)) := by
  have he : ι (0:QuadraticForm ℂ (Split l (Slot n))) w =
      ι _ (center l (Slot n) w.1) + ι _ (keep l (Slot n) w.2) := by
    rw [← map_add]
    simp [center,keep]
  rw [he,add_mul,mul_add,map_add,← mul_assoc (selectedNoise (Slot n) f) (ι _ (center l (Slot n) w.1)),
    ← prefix_last,← mul_assoc (selectedNoise (Slot n) f) (ι _ (keep l (Slot n) w.2)),
    prefix_exchange,smul_mul_assoc,mul_assoc,map_smul,centered_keep]
  apply (exterior_add _ _ _).trans
  apply add_le_add le_rfl
  rw [exterior_scale,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact (exterior_mul _ _ _).trans
    (mul_le_mul_of_nonneg_right (exterior_gen s _) (nonnegative _ _))

variable [NeZero l] {A : Op l} (ha : Aᵀ = -A) (hu : IsUnit A) (M : Matrix (Slot l) (Slot n) ℂ)

include ha hu

theorem prefix_bound (s : Size (Slot n)) {d : ℕ} (f : Fin k → Test (Slot l))
    (g : Fin d → Test (Slot l)) :
    exterior s (centered n (inverse_skew ha)
      (selectedNoise (Slot n) f * ExteriorAlgebra.map (affine M) (blade g))) ≤
      (∏ i, (Real.sqrt ‖A⁻¹‖ * len (f i))) *
      ∏ i, (Real.sqrt ‖A⁻¹‖ * len (g i) + s.cost (g i ᵥ* M)) := by
  induction d generalizing k with
  | zero =>
    rw [blade_nil,map_one,mul_one,Fin.prod_univ_zero,mul_one]
    exact centered_bound A ha hu s f
  | succ d ih =>
    rw [blade_head,map_mul (ExteriorAlgebra.map (affine M)),gen,ExteriorAlgebra.map_apply_ι]
    apply (new_row _ _ _ _ _).trans
    have b := add_le_add (ih (Fin.snoc f (g 0)) (fun i => g i.succ))
      (mul_le_mul_of_nonneg_left (ih f (fun i => g i.succ)) (s.nonneg (g 0 ᵥ* M)))
    refine b.trans_eq ?_
    rw [Fin.prod_univ_castSucc,Fin.prod_univ_succ (fun i =>
      Real.sqrt ‖A⁻¹‖ * len (g i) + s.cost (g i ᵥ* M))]
    simp only [Fin.snoc_castSucc,Fin.snoc_last]
    ring

theorem coefficient_bound {h : ℝ} (hh : 0 < h) (f : Fin k → Test (Slot l)) :
    exterior (spinSize (Slot n) hh) (source (inverse_skew ha) M (blade f)) ≤
      (Real.sqrt ‖A⁻¹‖ + h * ‖M‖)^k * ∏ i, len (f i) := by
  have he := prefix_bound ha hu M (spinSize (Slot n) hh) (fun i : Fin 0 => i.elim0) f
  rw [prefix_empty,one_mul,Fin.prod_univ_zero,one_mul] at he
  apply he.trans
  let b := Real.sqrt ‖A⁻¹‖ + h * ‖M‖
  rw [show b^k = ∏ _ : Fin k, b by simp,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (len_nonneg _)) ((spinSize _ hh).nonneg _)
  intro i _
  change _ + h * len (f i ᵥ* M) ≤ _
  unfold b
  rw [add_mul,mul_assoc h]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (row_unitary_bound M _) hh.le)

end XuGap.Su2Construction.Schur
end
