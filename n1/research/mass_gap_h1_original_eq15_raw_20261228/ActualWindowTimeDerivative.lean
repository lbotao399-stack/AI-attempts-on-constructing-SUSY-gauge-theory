import XuGap.ActualEnergyWindow
import XuGap.BandSlope
import XuGap.ActualPhaseSlopeUniform
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (S : JointSpectrum H)

def actualWindowTime (e : ℝ) (j : ℕ) (t : ℝ) : H→L[ℂ] H :=
  S.U ((e⁻¹*t) • coordinateAxis 0)*actualEnergyWindow S e j

theorem actualWindowTime_zero (e : ℝ) (j : ℕ) :
    actualWindowTime S e j 0=actualEnergyWindow S e j := by
  simp [actualWindowTime,S.U_zero]

theorem actualWindowTime_derivative (e : ℝ) (he : 0<e) (j : ℕ) :
    HasDerivAt (actualWindowTime S e j)
      (Complex.I • (S.read (actualWindowEnergyCap e j)*actualEnergyWindow S e j)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply tendsto_iff_norm_sub_tendsto_zero.2
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have heps : 0<δ/(1+(j:ℝ)+2) := by positivity
  filter_upwards [(actualPhaseSlope_uniform ((j:ℝ)+2) _ heps).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht ht0
  have htne : t≠0 := ht0
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),zero_add,actualWindowTime_zero]
  let W := actualEnergyWindowSymbol e j
  let C := actualWindowEnergyCap e j
  let T := translationWave ((e⁻¹*t) • coordinateAxis 0)
  have hW := actualEnergyWindowSymbol_bounded e j
  have hC := actualWindowEnergyCap_bounded e j
  have hT := translationWave_bounded ((e⁻¹*t) • coordinateAxis 0)
  have h1 : BoundedSymbol (fun _ : FourMomentum => (1:ℂ)) :=
    ⟨measurable_const,1,fun _=>by simp⟩
  let R (p : FourMomentum) :=
    (t:ℂ)⁻¹*(T p*W p-W p)-Complex.I*(C p*W p)
  have hR : BoundedSymbol R :=
    (BoundedSymbol.scale (t:ℂ)⁻¹ ((hT.product hW).diff hW)).diff (BoundedSymbol.scale Complex.I (hC.product hW))
  have hEq : t⁻¹ • (actualWindowTime S e j t-actualEnergyWindow S e j)-
      Complex.I • (S.read C*actualEnergyWindow S e j) = S.read R := by
    unfold R
    rw [S.sub (BoundedSymbol.scale (t:ℂ)⁻¹ ((hT.product hW).diff hW)) (BoundedSymbol.scale Complex.I (hC.product hW)),
      S.scale _ ((hT.product hW).diff hW),S.scale _ (hC.product hW),
      S.sub (hT.product hW) hW,S.mul hT hW,S.mul hC hW]
    rw [← Complex.ofReal_inv,Complex.coe_smul]
    rfl
  rw [hEq]
  refine (S.future_cost hR (by positivity : 0≤δ/(1+(j:ℝ)+2)*((j:ℝ)+2)) ?_).trans_lt ?_
  · intro p hp
    by_cases hWp : W p=0
    · simp [R,hWp]
      positivity
    · have hCeq := actualWindowEnergyCap_eq e he j p hp hWp
      have hW1 : W p=1 := by
        dsimp [W,actualEnergyWindowSymbol] at hWp ⊢
        split
        · rfl
        · exfalso
          exact hWp (by simp [*])
      have hCnorm : |e⁻¹*p.1|≤(j:ℝ)+2 := by
        rw [← Real.norm_eq_abs,← Complex.norm_real,← hCeq]
        unfold actualWindowEnergyCap
        rw [Complex.norm_real,Real.norm_of_nonneg ((Nat.cast_nonneg j).trans (le_max_left _ _))]
        exact max_le (by linarith) (min_le_left _ _)
      have hTphase : T p=timePhase (e⁻¹*p.1) t := by
        unfold T
        rw [axis_wave,component_zero]
        unfold timePhase
        congr 2
        ring_nf
      unfold R
      rw [hW1,show C p=↑(e⁻¹*p.1) from hCeq,hTphase,mul_one,mul_one,← phaseSlope_mul htne,← sub_mul,norm_mul,
        Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (ht _ hCnorm) hCnorm (abs_nonneg _) (by positivity)
  · rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith

#print axioms XuGap.actualWindowTime_zero
#print axioms XuGap.actualWindowTime_derivative
end XuGap
