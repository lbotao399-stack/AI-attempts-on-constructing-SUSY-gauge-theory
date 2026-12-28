import XuGap.ActualNativeOccupiedUniform
namespace XuGap.NativeActualOccupiedThreshold947
noncomputable section
open XuGap.ActualNativeOccupiedUniform

/-- Uniform sufficient fine threshold for the actual common sign and
stationary graph row bounds. All constants are independent of the odd
width code, sampled base frame, and mesh. -/
theorem occupied_uniform_threshold (Q G m : ℝ) (hQ:0 ≤ Q) (hG:0 ≤ G) (hm:0 ≤ m):
    ∃ N₀:ℕ,∃ C:ℝ,0 ≤ C ∧ ∀ (n:ℕ),0 < n → N₀ ≤ n → 
      ∀ q g:ℝ,0 ≤ q → q ≤ Q*(1/(n:ℝ))^2 → 0 ≤ g → g ≤ G*(1/(n:ℝ))^2 → 
      let a:=(1+12*m*(1+q/(1-q)))/2
      let b:=(1+a)*g*a
      let d:=2*b+b*b+(a+b)*(b*b/(1-b*b))*(a+b)
      let e:=6*m*(q/(1-q))
      q ≤ 1/2 ∧ b ≤ 1/2 ∧ 0 ≤ d+e ∧ d+e ≤ C*(1/(n:ℝ))^2:=by
  let A:ℝ:=(1+24*m)/2
  let B:ℝ:=(1+A)*A*G
  let C:ℝ:=12*m*Q+(3+(4/3)*(A+1/2)^2)*B
  have hA:0 ≤ A:=by unfold A; positivity
  have hB:0 ≤ B:=by unfold B; positivity
  obtain ⟨N₀,hN₀⟩:=exists_nat_gt (2*max Q B+1)
  refine ⟨N₀,C,by unfold C;positivity,?_⟩
  intro n hn hnN q g hq0 hq hg hgs
  let h:ℝ:=1/(n:ℝ)
  let a:ℝ:=(1+12*m*(1+q/(1-q)))/2
  let b:ℝ:=(1+a)*g*a
  have hnR:0 < (n:ℝ):=by exact_mod_cast hn
  have hn1:1 ≤ (n:ℝ):=by exact_mod_cast hn
  have hh:0 ≤ h:=by unfold h; positivity
  have hh1:h ≤ 1:=by unfold h; exact (div_le_one hnR).mpr hn1
  have hh2:h^2 ≤ h:=by nlinarith [mul_le_mul_of_nonneg_left hh1 hh]
  have hN:2*max Q B+1 < (n:ℝ):=hN₀.trans_le (by exact_mod_cast hnN)
  have hqhalf:q ≤ 1/2:=by
    have hhQ:Q*h^2 ≤ Q*h:=mul_le_mul_of_nonneg_left hh2 hQ
    have hqN:2*Q ≤ (n:ℝ):=by linarith [le_max_left Q B]
    have hQhalf:Q*h ≤ 1/2:=by
      unfold h
      rw [mul_one_div]
      exact (div_le_iff₀ hnR).mpr (by linarith)
    exact hq.trans (hhQ.trans hQhalf)
  have hqd:0 < 1-q:=by linarith
  have hqr:0 ≤ q/(1-q):=by positivity
  have hqle:q/(1-q) ≤ 1:=by apply (div_le_iff₀ hqd).mpr; linarith
  have ha:0 ≤ a:=by unfold a; positivity
  have haA:a ≤ A:=by
    unfold a A
    nlinarith [mul_le_mul_of_nonneg_left hqle hm]
  have hbB:b ≤ B*h^2:=by
    unfold b B
    calc
      (1+a)*g*a  ≤  (1+A)*g*A:=by
        apply mul_le_mul _ haA ha (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) hg
      _  ≤  (1+A)*(G*h^2)*A:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgs (by positivity)) hA
      _=(1+A)*A*G*h^2:=by ring
  have hbhalf:b ≤ 1/2:=by
    have hhB:B*h^2 ≤ B*h:=mul_le_mul_of_nonneg_left hh2 hB
    have hbN:2*B ≤ (n:ℝ):=by linarith [le_max_right Q B]
    have hBhalf:B*h ≤ 1/2:=by
      unfold h
      rw [mul_one_div]
      exact (div_le_iff₀ hnR).mpr (by linarith)
    exact hbB.trans (hhB.trans hBhalf)
  exact ⟨hqhalf,hbhalf,occupied_uniform_scalar h q m g Q G hq0 hqhalf hm hg hq hgs hbhalf⟩

end
end XuGap.NativeActualOccupiedThreshold947
#print axioms XuGap.NativeActualOccupiedThreshold947.occupied_uniform_threshold
