import XuGap.ActualSchwartzLimit

noncomputable section

open Filter Topology Metric

open scoped SchwartzMap ContDiff ENat

namespace XuGap

theorem actualSchwartz_multiplier_tendsto (f : 𝓢((EuclideanSpace ℝ (Fin 4)),ℂ))
    (b : ℕ → (EuclideanSpace ℝ (Fin 4)) → ℂ) (hb : ∀ n, (b n).HasTemperateGrowth)
    (hbd : ∀ j, ∃ C : ℝ, 0≤C ∧ ∀ n x,
      ‖iteratedFDeriv ℝ j (fun y => b n y-1) x‖≤C)
    (hzero : ∀ (n : ℕ) x, ‖x‖ < (n:ℝ)+1 → b n =ᶠ[𝓝 x] fun _ => 1) :
    Tendsto (fun n => SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (hb n) f) atTop (𝓝 f) := by
  let fn := fun n => SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (hb n) f
  apply actualSchwartz_cutoff_tendsto f fn
  intro k m
  choose C hC hbound using hbd
  let A : ℝ := ‖ContinuousLinearMap.mul ℝ ℂ‖ *
    ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * SchwartzMap.seminorm ℂ (k+1) i f * C (m-i)
  have hA : 0≤A := by
    dsimp [A]
    exact mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (apply_nonneg _ _)) (hC _))
  refine ⟨A,hA,fun n x => ?_⟩
  have hfn : (⇑(fn n-f) : (EuclideanSpace ℝ (Fin 4)) → ℂ) = fun y => f y * (b n y-1) := by
    funext y
    change f y*b n y-f y=f y*(b n y-1)
    ring
  rw [hfn]
  by_cases hx : ‖x‖<(n:ℝ)+1
  · have heq : (fun y => f y*(b n y-1)) =ᶠ[𝓝 x] fun _ => (0:ℂ) := by
      filter_upwards [hzero n x hx] with y hy
      simp [hy]
    have h' : (fun y => f y*(b n y-1)) =ᶠ[𝓝[Set.univ] x] fun _ => (0:ℂ) := by simpa using heq
    have hh := h'.iteratedFDerivWithin_eq (𝕜:=ℝ) heq.self_of_nhds m
    simp only [iteratedFDerivWithin_univ] at hh
    rw [hh]
    simp
    positivity
  · have hnx : (n:ℝ)+1≤‖x‖ := le_of_not_gt hx
    have hpos : 0<‖x‖ := (by positivity : 0<(n:ℝ)+1).trans_le hnx
    have hh : ContDiff ℝ ∞ (fun y => b n y-1) := (hb n).1.sub contDiff_const
    have hprod := (ContinuousLinearMap.mul ℝ ℂ).norm_iteratedFDeriv_le_of_bilinear f.smooth' hh x
      (n:=m) (show (m : WithTop ℕ∞)≤∞ from WithTop.coe_le_coe.mpr le_top)
    apply (le_div_iff₀ (by positivity : 0<(n:ℝ)+1)).2
    calc
      ‖x‖^k*‖iteratedFDeriv ℝ m (fun y => f y*(b n y-1)) x‖*((n:ℝ)+1)
        ≤ ‖x‖^(k+1)*‖iteratedFDeriv ℝ m (fun y => f y*(b n y-1)) x‖ := by
          rw [pow_succ]
          calc
            _ ≤ ‖x‖^k*‖iteratedFDeriv ℝ m (fun y => f y*(b n y-1)) x‖*‖x‖ :=
              mul_le_mul_of_nonneg_left hnx (by positivity)
            _ = _ := by ring
      _ ≤ A := by
        calc
          _ ≤ ‖x‖^(k+1)*(‖ContinuousLinearMap.mul ℝ ℂ‖ *
            ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ)*‖iteratedFDeriv ℝ i f x‖*‖iteratedFDeriv ℝ (m-i) (fun y => b n y-1) x‖) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = ‖ContinuousLinearMap.mul ℝ ℂ‖ *
            ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ)*(‖x‖^(k+1)*‖iteratedFDeriv ℝ i f x‖)*‖iteratedFDeriv ℝ (m-i) (fun y => b n y-1) x‖ := by
              rw [← mul_assoc,mul_comm (‖x‖^(k+1)),mul_assoc,Finset.mul_sum]
              congr 1
              apply Finset.sum_congr rfl
              intro i hi
              ring
          _ ≤ A := by
            dsimp [A]
            gcongr with i hi
            · exact SchwartzMap.le_seminorm ℂ _ _ _ _
            · exact hbound _ _ _

end XuGap
