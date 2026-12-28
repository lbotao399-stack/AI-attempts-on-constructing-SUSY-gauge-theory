import XuGap.PhysicalBand
import XuGap.AxisMotion
import XuGap.ActualPhaseSlopeUniform
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (S : JointSpectrum H)

def actualEnergyWindowSymbol (e : ℝ) (j : ℕ) (p : FourMomentum) : ℂ :=
  if p.1≤e*(j+2) ∧ (j=0 ∨ e*j<p.1) then 1 else 0

theorem actualEnergyWindowSymbol_bounded (e : ℝ) (j : ℕ) :
    BoundedSymbol (actualEnergyWindowSymbol e j) := by
  refine ⟨?_,1,fun p=>by unfold actualEnergyWindowSymbol; split <;> simp⟩
  unfold actualEnergyWindowSymbol
  apply Measurable.ite
  · apply (measurableSet_le measurable_fst measurable_const).inter
    by_cases hj : j=0 <;> simp only [hj,true_or,false_or]
    · exact MeasurableSet.univ
    · exact measurableSet_lt measurable_const measurable_fst
  · exact measurable_const
  · exact measurable_const

def actualEnergyWindow (e : ℝ) (j : ℕ) := S.read (actualEnergyWindowSymbol e j)

theorem actualEnergyWindow_contract (e : ℝ) (j : ℕ) : ‖actualEnergyWindow S e j‖≤1 :=
  S.cost (actualEnergyWindowSymbol_bounded e j) 1
    (fun p=>by unfold actualEnergyWindowSymbol; split <;> simp)

theorem actualEnergyWindow_eq (e : ℝ) (he : 0≤e) (j : ℕ) :
    actualEnergyWindow S e j = S.cut (e*(j+2))-if j=0 then 0 else S.cut (e*j) := by
  unfold actualEnergyWindow
  by_cases hj : j=0
  · rw [if_pos hj,sub_zero]
    exact S.congr (actualEnergyWindowSymbol_bounded e j) (energySymbol_bounded _) (fun p hp => by
      simp [actualEnergyWindowSymbol,energySymbol,hj])
  · rw [if_neg hj]
    change S.read _ = S.read _ - S.read _
    rw [← S.sub (energySymbol_bounded _) (energySymbol_bounded _)]
    apply S.congr (actualEnergyWindowSymbol_bounded e j) ((energySymbol_bounded _).diff (energySymbol_bounded _))
    intro p hp
    have hl : e*(j:ℝ)≤e*(j+2:ℝ) := mul_le_mul_of_nonneg_left (by linarith) he
    unfold actualEnergyWindowSymbol energySymbol
    by_cases h1 : p.1≤e*(j:ℝ)
    · simp [hj,h1,h1.trans hl,not_lt.mpr h1]
    · by_cases h2 : p.1≤e*(j+2:ℝ)
      · simp [hj,h1,h2,lt_of_not_ge h1]
      · simp [hj,h1,h2]

def actualWindowEnergyCap (e : ℝ) (j : ℕ) (p : FourMomentum) : ℂ :=
  ↑(max (j:ℝ) (min ((j:ℝ)+2) (e⁻¹*p.1)))

theorem actualWindowEnergyCap_bounded (e : ℝ) (j : ℕ) :
    BoundedSymbol (actualWindowEnergyCap e j) := by
  refine ⟨(Complex.continuous_ofReal.comp (continuous_const.max
    (continuous_const.min (continuous_const.mul continuous_fst)))).measurable,(j:ℝ)+2,fun p => ?_⟩
  rw [actualWindowEnergyCap,Complex.norm_real,Real.norm_of_nonneg ((Nat.cast_nonneg j).trans (le_max_left _ _))]
  exact max_le (by linarith) (min_le_left _ _)

theorem actualWindowEnergyCap_eq (e : ℝ) (he : 0<e) (j : ℕ) (p : FourMomentum)
    (hp : ‖p.2‖≤p.1) (h : actualEnergyWindowSymbol e j p ≠0) :
    actualWindowEnergyCap e j p=↑(e⁻¹*p.1) := by
  have hmem : p.1≤e*(j+2) ∧ (j=0 ∨ e*j<p.1) := by
    by_contra hm
    apply h
    simp [actualEnergyWindowSymbol,hm]
  have hupper : e⁻¹*p.1≤(j:ℝ)+2 := by
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ he).2 (by simpa [mul_comm] using hmem.1)
  have hlower : (j:ℝ)≤e⁻¹*p.1 := by
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ he).2
    rcases hmem.2 with rfl|hj
    · simp; exact (norm_nonneg _).trans hp
    · exact (by simpa [mul_comm] using hj.le)
  simp [actualWindowEnergyCap,min_eq_right hupper,max_eq_right hlower]

theorem actualWindowEnergyCap_cost (e : ℝ) (j : ℕ) :
    ‖S.read (actualWindowEnergyCap e j)-(j:ℂ) • (1:H→L[ℂ] H)‖≤2 := by
  rw [← S.constant (j:ℂ),← S.sub (actualWindowEnergyCap_bounded e j)
    (show BoundedSymbol (fun _ : FourMomentum => (j:ℂ)) from
      ⟨measurable_const,‖(j:ℂ)‖,fun _=>le_rfl⟩)]
  apply S.cost ((actualWindowEnergyCap_bounded e j).diff
    ⟨measurable_const,‖(j:ℂ)‖,fun _=>le_rfl⟩) 2
  intro p
  rw [actualWindowEnergyCap,← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real]
  apply abs_le.mpr
  constructor
  · have h := le_max_left (j:ℝ) (min ((j:ℝ)+2) (e⁻¹*p.1))
    linarith
  · have h := max_le (show (j:ℝ)≤(j:ℝ)+2 by linarith) (min_le_left ((j:ℝ)+2) (e⁻¹*p.1))
    linarith

#print axioms XuGap.actualEnergyWindowSymbol_bounded
#print axioms XuGap.actualEnergyWindow_contract
#print axioms XuGap.actualEnergyWindow_eq
#print axioms XuGap.actualWindowEnergyCap_bounded
#print axioms XuGap.actualWindowEnergyCap_eq
#print axioms XuGap.actualWindowEnergyCap_cost
end XuGap
