import ChargeLimit.FlatWindow

/-! Control of a time primitive from its separated integrand.
Only finite differences pass through the spatial integral. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.Flat
open VacuumSign
variable {K n m p : ℕ} {s t h R J C D L M ρ : ℝ}
variable {A B U : ℝ → ℝ → ℝ} {f g P : ℝ → ℝ}
variable {φ ψ χ ζ : Profile} {j g₄ G : Current}

theorem primitive_bound (hp : Continuous P) (hh : 0 < h)
    (hd : ∀ u ∈ Icc (0:ℝ) h, |Δ m h P u| ≤ J*h^m) :
    |Δ (m+1) h (trace 0 P) 0| ≤ J*h^(m+1) := by
  have hv (u : ℝ) (_ : u ∈ Icc (0:ℝ) h) :
      HasDerivWithinAt (Δ m h (trace 0 P)) (Δ m h P u) (Icc 0 h) u :=
    (diff_deriv hh.le (fun t _ => trace_deriv hp 0 t)).hasDerivWithinAt
  have he := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le hv
    (fun u hu => by rw [Real.norm_eq_abs]; exact hd u hu)
    (left_mem_Icc.mpr hh.le) (right_mem_Icc.mpr hh.le)
  rw [norm_sub_rev,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hh] at he
  rwa [diff_succ,zero_add,pow_succ,← mul_assoc]

structure Band (χ : Profile) (j : Current) (m : ℕ) (D : ℝ) : Prop where
  cont : Continuous χ
  compact : HasCompactSupport χ
  cost : 0 ≤ D
  regular : Continuous (fun p : ℝ × Space => χ p.2 * j p.1 p.2)
  far : ∀ z ∈ tsupport χ, Jet m (fun t => j t z) (Icc 0 (↑m+1)) D

namespace Band
variable (b : Band χ j m D)
include b

lemma integrable (t : ℝ) : Integrable (fun z => χ z * j t z) :=
  (b.regular.comp (Continuous.prodMk_right t)).integrable_of_hasCompactSupport
    (b.compact.mul_right (f':=j t))

lemma continuous : Continuous (VacuumSign.read χ j) := by
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support (f:=fun t z => χ z * j t z) b.compact.isCompact
    b.regular.continuousOn (fun t z _ hz => by simp [image_eq_zero_of_notMem_tsupport hz])

lemma estimate (hh : h ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) h) :
    |Δ m h (VacuumSign.read χ j) t| ≤ (mass χ * D)*h^m := by
  rw [mul_assoc]
  have hi := (b.cont.integrable_of_hasCompactSupport b.compact (μ:=volume)).abs
  refine integrated_bound (u:=fun u z => χ z * j u z) hi hh.1.le
    (fun u _ => b.integrable u) (fun z => ?_)
  rw [diff_factor (χ z) m h (fun u => j u z),abs_mul]
  by_cases hz : z ∈ tsupport χ
  · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine ((b.far z hz).mono (Icc_subset_Icc ht.1 ?_)).remainder hh.1.le
    have hu := mul_le_of_le_one_right (by positivity : 0 ≤ (m:ℝ)) hh.2
    linarith [ht.2,hh.2]
  · simp [image_eq_zero_of_notMem_tsupport hz]

theorem primitive (hh : h ∈ Ioc (0:ℝ) 1) :
    |Δ (m+1) h (trace 0 (VacuumSign.read χ j)) 0| ≤ (mass χ * D)*h^(m+1) :=
  primitive_bound b.continuous hh.1 (fun _ ht => b.estimate hh ht)

end Band
end ChargeLimit.Flat
