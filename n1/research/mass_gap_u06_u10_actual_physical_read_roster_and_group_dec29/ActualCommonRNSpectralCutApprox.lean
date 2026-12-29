import XuGap.ActualCommonRNSpectralCompactUnitOriginal
noncomputable section
open Set MeasureTheory Filter Topology
open scoped CompactlySupported
namespace XuGap
/-- Literal sharp energy cutoff approximated from above. The value at
energy exactly e is one at every n, hence no positive-energy atom lost. -/
def actualEnergyRamp (e:ℝ) (n:ℕ) (p:FourMomentum):ℝ:=
  max 0 (min 1 (1-((n:ℝ)+1)*(p.1-e)))
theorem actualEnergyRamp_nonneg (e:ℝ) (n:ℕ) (p:FourMomentum):0≤actualEnergyRamp e n p:=le_max_left _ _
theorem actualEnergyRamp_le (e:ℝ) (n:ℕ) (p:FourMomentum):actualEnergyRamp e n p≤1:=max_le (by norm_num) (min_le_left _ _)
theorem actualEnergyRamp_eventual (e:ℝ) (p:FourMomentum):
    ∀ᶠ n in atTop,(actualEnergyRamp e n p:ℂ)=energySymbol e p:=by
  by_cases hp:p.1≤e
  · exact Eventually.of_forall (fun n=>by
      rw [energySymbol,if_pos hp,actualEnergyRamp,min_eq_left,max_eq_right (by norm_num)]
      · norm_num
      · have hn:0≤(n:ℝ)+1:=by positivity
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr hp)])
  · have h:0<p.1-e:=sub_pos.mpr (lt_of_not_ge hp)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(p.1-e)))] with n hn
    have hh:= (div_le_iff₀ h).mp hn
    rw [energySymbol,if_neg hp,actualEnergyRamp,max_eq_left]
    · norm_num
    · exact (min_le_right _ _).trans (by nlinarith)

def actualContinuousCompact (f:FourMomentum→ℂ) (hf:Continuous f) (n:ℕ):C_c(FourMomentum,ℂ) where
  toContinuousMap:=⟨fun p=>(actualCompactUnit n p:ℂ)*f p,by fun_prop⟩
  hasCompactSupport':=by
    have h:HasCompactSupport (fun p=>(actualCompactUnit n p:ℂ)):=
      (actualCompactUnit n).hasCompactSupport.comp_left Complex.ofReal_zero
    exact h.mul_right

def actualCutContinuousCompact (f:FourMomentum→ℂ) (hf:Continuous f) (e:ℝ) (n:ℕ):C_c(FourMomentum,ℂ):=
  actualContinuousCompact (fun p=>(actualEnergyRamp e n p:ℂ)*f p) (by unfold actualEnergyRamp;fun_prop) n

theorem actualContinuousCompact_cost (f:FourMomentum→ℂ) (hf:Continuous f) (C:ℝ)
    (hC:∀ p,‖f p‖≤C) (n:ℕ) (p:FourMomentum):
    ‖actualContinuousCompact f hf n p‖≤C:=by
  change ‖(actualCompactUnit n p:ℂ)*f p‖≤C
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (actualCompactUnit_pos n p)]
  exact (mul_le_mul_of_nonneg_right (actualCompactUnit_le n p) (norm_nonneg _)).trans (by simpa using hC p)

theorem actualCutContinuousCompact_cost (f:FourMomentum→ℂ) (hf:Continuous f) (C:ℝ)
    (hC:∀ p,‖f p‖≤C) (e:ℝ) (n:ℕ) (p:FourMomentum):
    ‖actualCutContinuousCompact f hf e n p‖≤C:=by
  apply actualContinuousCompact_cost
  intro q
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (actualEnergyRamp_nonneg e n q)]
  exact (mul_le_mul_of_nonneg_right (actualEnergyRamp_le e n q) (norm_nonneg _)).trans (by simpa using hC q)

theorem actualContinuousCompact_eventual (f:FourMomentum→ℂ) (hf:Continuous f) (p:FourMomentum):
    ∀ᶠ n in atTop,actualContinuousCompact f hf n p=f p:=by
  filter_upwards [actualCompactUnit_eventual p] with n hn
  change (actualCompactUnit n p:ℂ)*f p=f p
  rw [hn,Complex.ofReal_one,one_mul]

theorem actualCutContinuousCompact_eventual (f:FourMomentum→ℂ) (hf:Continuous f) (e:ℝ) (p:FourMomentum):
    ∀ᶠ n in atTop,actualCutContinuousCompact f hf e n p=energySymbol e p*f p:=by
  filter_upwards [actualCompactUnit_eventual p,actualEnergyRamp_eventual e p] with n hn hm
  change (actualCompactUnit n p:ℂ)*((actualEnergyRamp e n p:ℂ)*f p)=_
  rw [hn,Complex.ofReal_one,hm,one_mul]
#print axioms XuGap.actualEnergyRamp_eventual
#print axioms XuGap.actualContinuousCompact_cost
#print axioms XuGap.actualCutContinuousCompact_cost
#print axioms XuGap.actualContinuousCompact_eventual
#print axioms XuGap.actualCutContinuousCompact_eventual
end XuGap
