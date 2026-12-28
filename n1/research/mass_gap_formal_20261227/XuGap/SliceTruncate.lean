import XuGap.PolynomialOrbit

/-!
# Finite interval truncations converge in every energy seminorm
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H) (e : GapScale)

def JointSpectrum.sliceIn (n : ℕ) : EnergyInput (S.rescaledPieces e) n where
  includeBand := ((S.rescale e).resolution.slice n).toLinearMap.codRestrict _
    (fun u => (S.same_domain e).le ((S.rescale e).resolution.slice_smooth n u))
  outside k hk v := ((S.rescale e).resolution.input n).outside k hk v
  contract k v := ((S.rescale e).resolution.input n).contract k v

theorem JointSpectrum.sliceIn_sum (n : ℕ) (v : H) :
    (S.sliceIn e n).includeBand v = ∑ j ∈ Finset.range n, S.sliceInput e j v := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact ContinuousLinearMap.sum_apply _ _ _

theorem JointSpectrum.sliceIn_value (j : ℕ) (v : H) :
    (S.sliceIn e (j+1)).includeBand v =
      (S.input ((1+(j:ℝ))*e)).includeBand v := by
  apply Subtype.ext
  change (S.rescale e).resolution.slice (j+1) v = S.cut _ v
  rw [← (S.rescale e).intervals _ (Nat.succ_pos _),S.rescale_cut]
  congr 2
  push_cast
  ring

theorem JointSpectrum.sliceRead (n : ℕ) (u : S.resolution.smooth) :
    (S.rescaledPieces e).read n u = (S.rescale e).resolution.slice n u := by
  rw [EnergyPieces.read,LinearMap.sum_apply,UnitResolution.slice,ContinuousLinearMap.sum_apply]
  rfl

theorem JointSpectrum.sliceTail (r n : ℕ) (u : S.resolution.smooth) :
    (S.rescaledPieces e).p r (u - (S.sliceIn e n).includeBand u) ≤
      (S.rescaledPieces e).p (r+1) u * (1/((n:ℝ)+1)) := by
  let E := S.rescaledPieces e
  apply EnergyPieces.least
  intro k
  change _ * ‖(S.rescale e).resolution.band k ((u:H) -
    (S.rescale e).resolution.slice n u)‖ ≤ _
  rw [map_sub,UnitResolution.band_slice]
  split
  · rw [sub_self,norm_zero,mul_zero]
    exact mul_nonneg (apply_nonneg _ _) (by positivity)
  next h =>
    rw [sub_zero,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    refine le_trans ?_ (E.dom (r+1) k u)
    rw [pow_succ,mul_right_comm (_^r) (1+(k:ℝ))]
    have ht : (n:ℝ) ≤ k := by exact_mod_cast (le_of_not_gt h)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem JointSpectrum.sliceTail_zero (r : ℕ) (u : S.resolution.smooth) :
    Tendsto (fun n => (S.rescaledPieces e).p r (u - (S.sliceIn e n).includeBand u))
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => apply_nonneg _ _) (fun n => S.sliceTail e r n u) ?_
  simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
    ((S.rescaledPieces e).p (r+1) u)

#print axioms XuGap.JointSpectrum.sliceIn_sum
#print axioms XuGap.JointSpectrum.sliceIn_value
#print axioms XuGap.JointSpectrum.sliceRead
#print axioms XuGap.JointSpectrum.sliceTail
#print axioms XuGap.JointSpectrum.sliceTail_zero

end XuGap
