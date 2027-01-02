import BilinearExpansion
import SignedReading

/-! # Mixed bilinear measurements with the unmodified matrix of the target -/
set_option maxHeartbeats 700000
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff YM.CF YM.CF.Fock
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section
variable {N : ℕ+} {j : ℕ} (cut : Lattice N)
    {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
    (x : Fin j → Lattice N) (hd : Function.Injective x)
    (u : Fin j → Bool) (Z : Matrix Field Field ℂ)
    (hZ : ∀ b i j a, Z (.bilinear b) (.strength i j a) = 0)
include h hd hZ

theorem mixed_signed_reading :
    baseMoment cut μ (column x (fun i => .bilinear (u i)) Z) /
      (massPartition cut μ 0 : ℂ) =
      ∑ b : Fin j → Bool, (∏ i, Z (.bilinear (u i)) (.bilinear (b i))) *
        ((2:ℂ)^j * sigmaSiteMoment cut μ (fun i => (x i,b i))) := by
  let A := fun U : GaugeField (N*2) =>
    (reading (filled (physicalQ N) (physicalJ N))
      (filled (physicalP cut (fermionLinks U)) (physicalJ N))) ∘ₗ
      (rawSource (physicalJ N) (physicalJ_skew N)).toLinearMap
  change (∫ U, A U (column x (fun i => .bilinear (u i)) Z U) ∂μ) / _ = _
  simp_rw [bilinear_column_expand _ x u Z hZ,map_sum,map_smul,smul_eq_mul]
  rw [integral_finsetSum _ (fun b _ => (separated_integrable cut h
    (fun i => (x i,b i)) hd).const_mul _),Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul,mul_div_assoc,← separated_reading cut h (fun i => (x i,b i)) hd]
  rfl

theorem mixed_signed_bound {D : ℝ}
    (hb : ∀ a b : Bool, ‖Z (.bilinear a) (.bilinear b)‖ ≤ D) :
    ‖baseMoment cut μ (column x (fun i => .bilinear (u i)) Z) /
      (massPartition cut μ 0 : ℂ)‖ ≤
      (2*D)^j * ∑ b : Fin j → Bool, ‖sigmaSiteMoment cut μ (fun i => (x i,b i))‖ := by
  rw [mixed_signed_reading cut h x hd u Z hZ,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  have ht : (∏ i, ‖Z (.bilinear (u i)) (.bilinear (b i))‖) ≤ D^j := by
    simpa using (Finset.prod_le_prod (s:=Finset.univ) (f:=fun i =>
      ‖Z (.bilinear (u i)) (.bilinear (b i))‖) (g:=fun _ => D)
      (fun _ _ => norm_nonneg _) (fun _ _ => hb _ _))
  rw [norm_mul,norm_prod,norm_mul,norm_pow,Complex.norm_ofNat,← mul_assoc,
    mul_pow,mul_comm ((2:ℝ)^j)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity)) (norm_nonneg _)

end
end Paper.Occupied
