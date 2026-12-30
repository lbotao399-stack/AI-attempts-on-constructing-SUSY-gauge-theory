import XuGap.EnergyDomain
import XuGap.TransferKernel

/-!
# Extension from energy-smooth local states

For a point field the two full interval sums require two extra
energy powers on each external vector, with no transfer decay.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {D : Type*} [AddCommGroup D] [Module ℂ D] {E : EnergyPieces D H}

theorem EnergyPieces.weight_sum (E : EnergyPieces D H) (m n : ℕ) (v : D) :
    (∑ i ∈ Finset.range n, (1+(i:ℝ))^m * ‖E.piece i v‖) ≤ 2*E.p (m+2) v := by
  refine (Finset.sum_le_sum ?_).trans (band_series (apply_nonneg (E.p (m+2)) v) n)
  intro i _
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have h := E.dom (m+2) i v
  rw [pow_add] at h
  exact (mul_right_comm _ _ _).trans_le h

structure PointForm (E : EnergyPieces D H) where
  read : Momentum → D →ₗ⋆[ℂ] D →ₗ[ℂ] ℂ
  continuous : ∀ u v, Continuous fun x => read x u v
  m : ℕ
  C : ℝ
  nonneg : 0 ≤ C
  block : Momentum → ℕ → ℕ → H →L[ℂ] H
  growth : ∀ x j k, ‖block x j k‖ ≤ C * (1+(j:ℝ)+k)^m
  resolve : ∀ x u v, Tendsto (fun n =>
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      ⟪E.piece j u,block x j k (E.piece k v)⟫_ℂ) atTop (𝓝 (read x u v))

variable (F : PointForm E)

theorem PointForm.block_bound (x : Momentum) (u v : D) (j k : ℕ) :
    ‖⟪E.piece j u,F.block x j k (E.piece k v)⟫_ℂ‖ ≤ F.C *
      ((1+(j:ℝ))^F.m * ‖E.piece j u‖) * ((1+(k:ℝ))^F.m * ‖E.piece k v‖) := by
  have hc := F.nonneg
  have h : (1+(j:ℝ)+k)^F.m ≤ (1+(j:ℝ))^F.m*(1+(k:ℝ))^F.m := by
    rw [← mul_pow]
    have e : 0 ≤ (j:ℝ) * k := by positivity
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have b := (F.growth x j k).trans (mul_le_mul_of_nonneg_left h hc)
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    ((F.block x j k).le_of_opNorm_le b _) (norm_nonneg _)).trans_eq ?_)
  ring

theorem PointForm.bound (x : Momentum) (u v : D) :
    ‖F.read x u v‖ ≤ 4*F.C * E.p (F.m+2) u * E.p (F.m+2) v := by
  have hc := F.nonneg
  apply le_of_tendsto (F.resolve x u v).norm
  filter_upwards with n
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => F.block_bound x u v j k)).trans ?_)
  simp_rw [← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum]
  have h := mul_le_mul (mul_le_mul_of_nonneg_left (E.weight_sum F.m n u) hc)
    (E.weight_sum F.m n v) (by positivity) (mul_nonneg hc (mul_nonneg (by norm_num)
      (apply_nonneg _ _)))
  exact h.trans_eq (by ring)

theorem PointForm.approximate {u v : D} {a b : ℕ → D}
    (ha : Tendsto (fun j => E.p (F.m+2) (a j-u)) atTop (𝓝 0))
    (hb : Tendsto (fun j => E.p (F.m+2) (b j-v)) atTop (𝓝 0)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ j x, ‖F.read x (a j) (b j) - F.read x u v‖ ≤ δ j := by
  let p := E.p (F.m+2)
  let d := fun j => p (a j-u)
  let e := fun j => p (b j-v)
  refine ⟨fun j => 4*F.C*d j*(e j+p v) + 4*F.C*p u*e j,?_,?_⟩
  · simpa only [mul_zero,zero_mul,add_zero] using
      ((ha.const_mul (4*F.C)).mul (hb.add_const (p v))).add (hb.const_mul (4*F.C*p u))
  intro j x
  have h : p (b j) ≤ e j + p v := by
    exact (le_of_eq (congrArg p (sub_add_cancel (b j) v).symm)).trans (map_add_le_add _ _ _)
  have h' := (F.bound x (a j-u) (b j)).trans
    (mul_le_mul_of_nonneg_left h (mul_nonneg (mul_nonneg (by norm_num) F.nonneg)
      (apply_nonneg _ _)))
  have h'' := F.bound x u (b j-v)
  rw [map_sub,LinearMap.sub_apply] at h'
  rw [map_sub] at h''
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h' h'')

end XuGap
