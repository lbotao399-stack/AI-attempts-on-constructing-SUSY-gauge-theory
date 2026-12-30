import StressNoise.Extremal

/-! The unit normalized Lipschitz bound is attained by two nonnegative inputs on every fixed interval. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.StressNoise

set_option maxHeartbeats 600000

open XuGap.VacuumStress Calibration

theorem sharp {k δ : ℝ} (hk : 0 ≤ k) (hd : 0 < δ) (hs : δ ≤ 1/4)
    (hb : (4*k+8)*δ ≤ 1/2) :
    (∀ x, 0 ≤ quad (base k) x ∧ 0 ≤ quad (edge k δ) x) ∧
    accurate (read (edge k δ)) (base k) δ ∧
    lowest (edge k δ) k - lowest (base k) k = gain k * δ ∧
    score k (read (edge k δ)) - target k (base k) = δ := by
  refine ⟨fun x => ⟨?_,edge_nn hk hd.le hs x⟩,edge_accuracy _ hd.le,?_,?_⟩
  · have e : edge k 0 = base k := by simp [edge,base]
    rw [← e]
    exact edge_nn hk le_rfl (by norm_num) x
  · rw [edge_low hk hd.le hb,base_low hk]
    ring
  · have hg := gain_pos hk
    have h7 : 7 ≤ gain k := by unfold gain; nlinarith [sq_nonneg k]
    have hl : 1/4/gain k ≤ (1:ℝ)/4 := (div_le_iff₀ hg).mpr (by linarith)
    have hn : 0 ≤ 1/4/gain k := by positivity
    rw [score,target,read_eq,edge_low hk hd.le hb,base_low hk,
      add_div,mul_div_cancel_right₀ _ hg.ne']
    unfold clamp
    rw [max_eq_right (add_nonneg hn hd.le),max_eq_right hn,
      min_eq_right (by linarith : 1/4/gain k + δ ≤ 1),min_eq_right (by linarith : 1/4/gain k ≤ 1)]
    ring

theorem exists_sharp {k : ℝ} (hk : 0 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ u p, accurate u p δ ∧ score k u - target k p = δ := by
  let δ := 1 / (8*k+16)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/4 := (div_le_iff₀ (by positivity : 0 < 8*k+16)).mpr (by linarith)
  have hb : (4*k+8)*δ ≤ 1/2 := by
    unfold δ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  exact ⟨δ,hd,_,_,(sharp hk hd hd' hb).2.1,(sharp hk hd hd' hb).2.2.2⟩

#print axioms XuGap.StressNoise.sharp
#print axioms XuGap.StressNoise.exists_sharp

end XuGap.StressNoise
