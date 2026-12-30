import Mathlib
namespace XuGap.ActualFixedStopRootSum851
open Filter
open scoped Topology
noncomputable section
/-- Actual physical volume a^-4 and proper two-hit a² leave exp(2s).
A strictly larger physical action exponent pays that remaining root count. -/
theorem root_sum (s β e:ℕ→ℝ)(A theta d c:ℝ)
    (hc:0<c)(hd:0<d)(hs:∀ i:ℕ,(i:ℝ)*c ≤ s i)
    (hmargin:∀ᶠ i in atTop,2*s i-(theta/2)*β i*A+e i≤ -d*s i):
    Summable (fun i=>Real.exp (2*s i-(theta/2)*β i*A+e i)):=by
  have hsumm : Summable (fun i:ℕ=>Real.exp ((i:ℝ)*(-(d*c)))) :=
    Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos (mul_pos hd hc))
  apply hsumm.of_norm_bounded_eventually_nat
  filter_upwards [hmargin] with i hi
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.mpr
  have hh:=mul_le_mul_of_nonpos_left (hs i) (neg_nonpos.mpr hd.le)
  nlinarith only [hi,hh]
/-- Actual common fitted slope and sublinear complete source overhead supply
the eventual strict root gap, not an assumed pointwise uniform slope bound. -/
theorem root_sum_from_fit (s β e:ℕ→ℝ)(A theta b c:ℝ)
    (hc:0<c)(hs:∀ i:ℕ,(i:ℝ)*c ≤ s i)(hs0:∀ i,0<s i)
    (hβ:Tendsto (fun i=>β i/s i) atTop (nhds b))
    (he:Tendsto (fun i=>e i/s i) atTop (nhds 0))
    (hSlope:2<(theta/2)*A*b):
    Summable (fun i=>Real.exp (2*s i-(theta/2)*β i*A+e i)):=by
  let d:=((theta/2)*A*b-2)/2
  have hd:0<d:=by dsimp [d]; linarith
  apply root_sum s β e A theta d c hc hd hs
  have hlim : Tendsto (fun i=>2-(theta/2)*A*(β i/s i)+e i/s i) atTop
      (nhds (2-(theta/2)*A*b)):=by
    have h2 : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (nhds 2):=tendsto_const_nhds
    have hA : Tendsto (fun _ : ℕ => (theta/2)*A) atTop (nhds ((theta/2)*A)):=tendsto_const_nhds
    simpa using (h2.sub (hA.mul hβ)).add he
  have hh:2-(theta/2)*A*b < -d:=by dsimp [d]; linarith
  filter_upwards [hlim.eventually (gt_mem_nhds hh)] with i hi
  have hmul:=mul_le_mul_of_nonneg_right hi.le (hs0 i).le
  have hB:(β i/s i)*s i=β i:=div_mul_cancel₀ _ (hs0 i).ne'
  have hE:(e i/s i)*s i=e i:=div_mul_cancel₀ _ (hs0 i).ne'
  calc
    _ = (2-(theta/2)*A*(β i/s i)+e i/s i)*s i:=by field_simp [(hs0 i).ne'] <;> ring
    _≤_:=hmul
end
end XuGap.ActualFixedStopRootSum851
#print axioms XuGap.ActualFixedStopRootSum851.root_sum_from_fit
#print axioms XuGap.ActualFixedStopRootSum851.root_sum
