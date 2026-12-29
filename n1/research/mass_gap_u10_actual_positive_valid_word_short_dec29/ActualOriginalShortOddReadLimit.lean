import XuGap.ActualOriginalShortOddReadError
noncomputable section
open Filter Topology
namespace XuGap
variable (r0 r1 r2 r3:ℕ→ℝ)
 (h0:Tendsto r0 atTop (𝓝 0)) (h1:Tendsto r1 atTop (𝓝 0))
 (h2:Tendsto r2 atTop (𝓝 0)) (h3:Tendsto r3 atTop (𝓝 0))
include h0 h1 h2 h3 in
theorem actualOriginalShortOddTwo_tendsto (phys:ℕ→ℂ) (free:ℂ)
    (hBound:∀ᶠ q in atTop,‖phys q-free‖≤r0 q+r1 q+r2 q+r3 q):
    Tendsto phys atTop (𝓝 free):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h:=((h0.add h1).add h2).add h3
  simp only [add_zero] at h
  exact squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) hBound h
include h0 h1 h2 h3 in
theorem actualOriginalShortOddFour_tendsto (phys:ℕ→ℂ) (free:ℂ) (R:ℝ)
    (hBound:∀ᶠ q in atTop,‖phys q-free‖≤r0 q+(r1 q+r2 q+r3 q)+
      3*((r1 q+r2 q+r3 q)*(2*R+(r1 q+r2 q+r3 q)))):
    Tendsto phys atTop (𝓝 free):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hE:=((h1.add h2).add h3)
  simp only [add_zero] at hE
  have hR:=hE.const_add (2*R)
  have ht: Tendsto (fun q=>(r1 q+r2 q+r3 q)*(2*R+(r1 q+r2 q+r3 q))) atTop (𝓝 0):=by
    simpa only [zero_mul] using hE.mul hR
  have hh: Tendsto (fun q=>r0 q+(r1 q+r2 q+r3 q)+3*((r1 q+r2 q+r3 q)*(2*R+(r1 q+r2 q+r3 q)))) atTop (𝓝 0):=by
    simpa only [add_zero,mul_zero] using (h0.add hE).add (ht.const_mul (3:ℝ))
  exact squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) hBound hh
#print axioms actualOriginalShortOddTwo_tendsto
#print axioms actualOriginalShortOddFour_tendsto
end XuGap
