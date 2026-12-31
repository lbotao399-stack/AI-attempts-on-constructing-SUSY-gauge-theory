import TargetReconstruction.FluxInputs.Nodes
import TargetReconstruction.BoundaryValues.Tensor

namespace TargetReconstruction.Flux.Ends
open Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {G : Points V} {k : ℕ} {D : Module.End ℂ V}

open Boundary

/-- The physical radius is positive at every index. -/
def rad (R : ℕ) : ℝ := R + (1 : ℝ)

/-- The auxiliary length grows much more slowly than the physical radius. -/
def len (R : ℕ) : ℝ := rad R ^ ((1 : ℝ)/24)

/-- The physical radius is at least one. -/
theorem rad_one (R : ℕ) : 1 ≤ rad R := le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- The physical radius is strictly positive. -/
theorem rad_pos (R : ℕ) : 0 < rad R := one_pos.trans_le (rad_one R)

/-- The auxiliary length is at least one. -/
theorem len_one (R : ℕ) : 1 ≤ len R := Real.one_le_rpow (rad_one R) (by norm_num)

/-- The auxiliary length is strictly positive. -/
theorem len_pos (R : ℕ) : 0 < len R := one_pos.trans_le (len_one R)

/-- The twenty-fourth power recovers the radius. -/
theorem len_pow (R : ℕ) : len R ^ 24 = rad R := by
  rw [len, ← Real.rpow_mul_natCast (rad_pos R).le]
  norm_num

/-- The auxiliary length tends to infinity. -/
theorem len_top : Tendsto len atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/24)).comp
    (tendsto_atTop_mono (fun n : ℕ => (show (n:ℝ) ≤ rad n from le_add_of_nonneg_right one_pos.le))
      tendsto_natCast_atTop_atTop)

/-- Cut the test off between one and two auxiliary lengths. -/
def trunc (R : ℕ) (f : Test) : Test := cut (inv_ne_zero (len_pos R).ne') f

/-- The support of the truncated test is contained in the prescribed ball. -/
theorem trunc_support (R : ℕ) (f : Test) (x : Space) (hx : x ∈ tsupport (trunc R f)) :
    ‖x‖ ≤ 2 * len R := by
  refine closure_minimal (t := {x : Space | ‖x‖ ≤ 2 * len R}) ?_
    (isClosed_le continuous_norm continuous_const) hx
  intro y hy
  have h : (len R)⁻¹ • y ∈ support (bump Space) := by
    intro a
    apply hy
    change (↑(bump Space ((len R)⁻¹ • y)) : ℂ) * f y = 0
    rw [a,ofReal_zero,zero_mul]
  rw [ContDiffBump.support_eq,Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg
    (inv_pos.mpr (len_pos R)).le,inv_mul_eq_div] at h
  exact ((div_lt_iff₀ (len_pos R)).mp h).le

/-- The error vanishes in the open ball of one auxiliary length. -/
theorem trunc_tail (R : ℕ) (f : Test) (x : Space) (hx : x ∈ tsupport (trunc R f - f)) :
    len R ≤ ‖x‖ := by
  refine closure_minimal (t := {x : Space | len R ≤ ‖x‖}) ?_
    (isClosed_le continuous_const continuous_norm) hx
  intro y hy
  by_contra h
  have l : ‖y‖ < len R := not_le.mp h
  have b : bump Space ((len R)⁻¹ • y) = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg
      (inv_pos.mpr (len_pos R)).le,inv_mul_eq_div]
    exact (div_le_one (len_pos R)).mpr l.le
  apply hy
  change (↑(bump Space ((len R)⁻¹ • y)) : ℂ) * f y - f y = 0
  rw [b, ofReal_one, one_mul, sub_self]

/-- Every power of the radius is absorbed by increasing the Schwartz weight of the error. -/
theorem tail_est (f : Test) (p r n R : ℕ) :
    SchwartzMap.seminorm ℂ r n (((rad R ^ p : ℝ) : ℂ) • (trunc R f - f)) ≤
    SchwartzMap.seminorm ℂ (r+24*p) n (trunc R f - f) := by
  let w := trunc R f - f
  rw [← len_pow, ← pow_mul]
  have pos := len_pos R
  rw [map_smul_eq_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  let c := len R ^ (24*p)
  have hc : 0 < c := by unfold c; positivity
  rw [mul_comm (len R ^ (24*p)), ← le_div_iff₀ hc]
  refine SchwartzMap.seminorm_le_bound ℂ r n w (div_nonneg (apply_nonneg _ _) hc.le) fun x => ?_
  by_cases h : x ∈ tsupport w
  · rw [le_div_iff₀ hc]
    calc
      _ ≤ ‖x‖ ^ r * ‖iteratedFDeriv ℝ n w x‖ * ‖x‖ ^ (24*p) := by
        unfold c
        gcongr
        exact trunc_tail R f x h
      _ = ‖x‖ ^ (r+24*p) * ‖iteratedFDeriv ℝ n w x‖ := by rw [pow_add]; ring
      _ ≤ _ := SchwartzMap.le_seminorm ℂ _ _ _ _
  have z := image_eq_zero_of_notMem_tsupport
    (show x ∉ tsupport (iteratedFDeriv ℝ n w) from fun a => h (tsupport_iteratedFDeriv_subset n a))
  rw [z,norm_zero,mul_zero]
  exact div_nonneg (apply_nonneg _ _) hc.le

/-- Scaled truncation errors converge to zero in the Schwartz topology. -/
theorem trunc_fast (f : Test) (p : ℕ) :
    Tendsto (fun R => ((rad R ^ p : ℝ) : ℂ) • (trunc R f - f)) atTop (𝓝 0) := by
  rw [(schwartz_withSeminorms ℂ Space ℂ).tendsto_nhds]
  rintro ⟨r,n⟩ ε hε
  obtain ⟨A,_,hA⟩ := seminorm_cut_sub f (r+24*p) n
  have l : Tendsto (fun R => (len R)⁻¹ * A) atTop (𝓝 0) := by
    simpa using len_top.inv_tendsto_atTop.mul_const A
  filter_upwards [l.eventually_lt_const hε] with R hR
  rw [sub_zero]
  exact (tail_est f p r n R).trans_lt ((hA _ _ (inv_pos.mpr (len_pos R)).le
    (inv_le_one_of_one_le₀ (len_one R))).trans_lt hR)

/-- Truncated tests converge in the Schwartz topology. -/
theorem trunc_lim (f : Test) : Tendsto (fun R => trunc R f) atTop (𝓝 f) := by
  simpa using (trunc_fast f 0).add_const f

end
end TargetReconstruction.Flux.Ends
