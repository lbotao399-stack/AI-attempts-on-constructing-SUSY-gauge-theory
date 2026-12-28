import HeatGram

/-!
# Xu D.6 with the two actual truncation degrees and an explicit exponent
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

def heatPrice (C a ε : ℝ) (D L : ℕ) (t : ℝ) :=
  let r := Real.exp (-t)
  let s := Real.exp (-t/2)
  C * r^(-2*a-ε) * ((r/s)^((D:ℝ)+1/2) + s^((L:ℝ)+1/2))

theorem heat_rate {C a ε p : ℝ} {D L : ℕ} (hC : 0 ≤ C)
    (hd : 4*a+2*ε+4*p ≤ (D:ℝ)+1/2) (hl : 4*a+2*ε+4*p ≤ (L:ℝ)+1/2)
    {t : ℝ} (ht : 0 ≤ t) :
    3 * heatPrice C a ε D L t ≤ (Real.sqrt (6*C) * Real.exp (-p*t))^2 := by
  have r : Real.exp (-t) / Real.exp (-t/2) = Real.exp (-t/2) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  dsimp only [heatPrice]
  rw [r,← Real.exp_mul,← Real.exp_mul,← Real.exp_mul,mul_pow,
    Real.sq_sqrt (by positivity),sq,← Real.exp_add]
  have k (u : ℝ) (hu : 4*a+2*ε+4*p ≤ u+1/2) :
      Real.exp (-t * (-2*a-ε)) * Real.exp (-t/2 * (u+1/2)) ≤ Real.exp (-p*t + -p*t) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hu ht]
  have j := mul_le_mul_of_nonneg_left (add_le_add (k _ hd) (k _ hl))
    (show 0 ≤ 3*C by positivity)
  linarith only [j]

theorem heat_nested_rate {U V : ℝ → ℝ → H →L[ℂ] H} {C a ε p : ℝ} {D L : ℕ}
    (hg : S.cut 0 Ω = Ω) (hc : heatCompatible S (U - V))
    (h : heatNested S Ω U V (heatPrice C a ε D L)) (hC : 0 ≤ C)
    (hd : 4*a+2*ε+4*p ≤ (D:ℝ)+1/2) (hl : 4*a+2*ε+4*p ≤ (L:ℝ)+1/2) :
    heatBound S Ω (U - V) (Real.sqrt (6*C)) p :=
  heat_of_nested hg hc h (Real.sqrt_nonneg _)
    ((eventually_ge_atTop 0).mono fun _ ht => heat_rate hC hd hl ht)

#print axioms XuGap.EnergyUnits.heat_rate
#print axioms XuGap.EnergyUnits.heat_nested_rate

end EnergyUnits
end XuGap
