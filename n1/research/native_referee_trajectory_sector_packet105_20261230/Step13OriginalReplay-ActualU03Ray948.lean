import XuGap.ActualU03FixedTrajectory948

/-! Actual trial ray through the closed complex box. The original
correction Δ_j depends only on finer coordinates, so its own disk
radius r_{j+1} suffices in the ordinary max norm. -/
noncomputable section
namespace XuGap.ActualU03Ray948
open Set
open XuGap.ActualU03FixedTrajectory948

def ray {N:ℕ} (b b':Trial N) (z:ℂ):Trial N := b+z • (b'-b)

theorem segment_box {N:ℕ} (c:Trial N) (r:Fin (N+1)→ℝ)
    (b b':Trial N) (hb:b∈box c r) (hb':b'∈box c r)
    (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
    ray b b' (t:ℂ)∈box c r := by
  intro s
  have he:ray b b' (t:ℂ) s-c s=((1-t:ℝ):ℂ)*(b s-c s)+(t:ℂ)*(b' s-c s) := by
    simp [ray,Complex.ofReal_sub]; ring
  rw [he]
  have h0:0≤1-t:=sub_nonneg.mpr ht.2
  calc
    _≤‖((1-t:ℝ):ℂ)*(b s-c s)‖+‖(t:ℂ)*(b' s-c s)‖:=norm_add_le _ _
    _=(1-t)*‖b s-c s‖+t*‖b' s-c s‖:=by simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0,abs_of_nonneg ht.1]
    _≤_:=by nlinarith [mul_le_mul_of_nonneg_left (hb s) h0,mul_le_mul_of_nonneg_left (hb' s) ht.1]

theorem ray_tail_inside {N:ℕ} (c:Trial N) (r:Fin (N+1)→ℝ)
    (b b':Trial N) (hb:b∈box c r) (hb':b'∈box c r)
    (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (φ:ℂ) (R:ℝ) (s:Fin (N+1))
    (hφ:‖φ‖*‖b'-b‖≤R) (hR:R≤r s) (hr:0<r s) :
    ‖ray b b' ((t:ℂ)+φ) s-c s‖<3*r s := by
  have hseg:=segment_box c r b b' hb hb' t ht s
  have he : ray b b' ((t:ℂ)+φ) s-c s=ray b b' (t:ℂ) s-c s+φ*(b' s-b s) := by
    simp [ray]; ring
  rw [he]
  have hprod : ‖φ*(b' s-b s)‖≤R := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (b'-b) s) (norm_nonneg _)).trans hφ
  exact (norm_add_le _ _).trans_lt (by linarith)

end XuGap.ActualU03Ray948
end
#print axioms XuGap.ActualU03Ray948.segment_box
#print axioms XuGap.ActualU03Ray948.ray_tail_inside
