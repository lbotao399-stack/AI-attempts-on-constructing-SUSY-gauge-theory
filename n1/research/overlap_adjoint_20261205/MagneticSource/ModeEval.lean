import ModeParts

/-!
# Exact evaluation at the center with the constant spin mode separated
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.NativeFourier947 XuGap.NativeFourierParseval947 XuGap.NativeFourierGradient947
open XuGap.NativeSmoothBandGradient947
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeActualSmoothBand947 (smoothBandOperator smoothBandGradient_uniform)
open XuGap.ActualNativeInverseSum XuGap.ActualNativeSobolev
variable {n : ℕ} [NeZero n]

open XuGap.NativeFourierInverse947

theorem mode_recover (v : FlatGrid n) :
    (n:ℂ)^4 • v 0 = ∑ k, mode k v := by
  have e := inverse_transform (asSite v) 0
  have h (k : FlatSite n) : character k 0 = 1 := by
    simp only [character,Pi.zero_apply,mul_zero,AddChar.map_zero_eq_one,prod_const_one]
  simp only [inverseTransform,h,one_smul] at e
  change (n:ℂ)^4 • asSite v 0 = ∑ k, transform (asSite v) k
  rw [←e,smul_inv_smul₀ (pow_ne_zero _ (NeZero.ne _))]

theorem green_restore (m : ℕ) (v : FlatGrid n) :
    (n:ℂ)^4 • v 0 = mode 0 v + ∑ k, green m k (mode k (fullWord (flatSteps n) m v)) := by
  rw [mode_recover,←add_sum_erase _ _ (mem_univ (0:FlatSite n)),
    ←add_sum_erase _ (fun k => green m k (mode k (fullWord (flatSteps n) m v)))
      (mem_univ (0:FlatSite n)),show green m (0:FlatSite n) = 0 by rw [green,dif_pos rfl],
    ContinuousLinearMap.zero_apply,zero_add]
  refine congrArg (mode 0 v + ·) (sum_congr rfl ?_)
  intro k h
  rw [mode_word]
  change mode k v = (green m k * flatSymbol m k) (mode k v)
  rw [(green_spec m k (ne_of_mem_erase h)).1,ContinuousLinearMap.one_apply]

theorem center_eval (m : ℕ) (v e b : FlatGrid n)
    (eq : fullWord (flatSteps n) m v = e+radialTerm b) :
    (n:ℂ)^4 • v 0 = mode 0 v + (∑ k, green m k (mode k e)) +
      ∑ i : Fin 4, ∑ k, centeredGreen m i k (mode k b) := by
  rw [green_restore m v,eq]
  simp only [map_add,sum_add_distrib,mode_parts,add_assoc]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.mode_recover
#print axioms XuGap.MagneticGrid.green_restore
#print axioms XuGap.MagneticGrid.center_eval
