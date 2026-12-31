import ChargeLimit.RemoteCluster

/-! A sector-independent bound for the long-distance diagonal.
The envelope is the original fixed pair reading multiplied by one
absolute constant. No uniform bound on individual condensates or
on their approach to the limit is used. -/
noncomputable section
open Paper Filter MeasureTheory FourierTransform
open scoped Topology FourierTransform
namespace ChargeLimit.Ordered
open Physical Tubes GNS
variable {D : Data} {g : Test}

def remoteCost : ℝ := ‖remoteTest.toLp 1 volume‖^2

namespace WightmanData
variable (p : WightmanData D)
include p

theorem single (f : Test) :
    D.moment (singleWord f) = (∫ x, f x) * D.moment (singleWord (Cells.tile standard)) := by
  let W := p.wightman p.energy
  rw [← p.number (kin W)]
  exact onePoint_eq W (.bilinear true) f

theorem single_limit (h : Before g) :
    Tendsto (fun n => (remotePair D g n).re) atTop
      (𝓝 (‖D.moment (singleWord g)‖^2)) := by
  have hh := p.remote_real h
  rw [p.single h.boundaryTest,h.integral_boundary,← p.single g] at hh
  exact hh

lemma pair_size (f : Test) :
    ‖D.moment (pairWord f)‖ = ‖applied (p.wightman p.energy) f‖^2 := by
  let W := p.wightman p.energy
  rw [← p.number (kin W),pair_norm W,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_norm]

theorem remote_bound (h : Before g) (n : ℕ) :
    ‖(remotePair D g n).re‖ ≤ remoteCost * ‖D.euclideanPair (reflect g) g‖ := by
  let W := p.wightman p.energy
  let R := translations (base W)
  have he := p.euclidean_diagonal h (r:=1) one_pos
  simp only [unit_dilation,Before.boundaryTest] at he
  apply (Complex.abs_re_le_norm _).trans
  rw [p.remote_pair h,p.pair_size,remote_vector W,he,p.pair_size,remoteCost,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((R.average remoteTest n).le_of_opNorm_le (R.average_bound _ _) _) 2

end WightmanData
end ChargeLimit.Ordered
