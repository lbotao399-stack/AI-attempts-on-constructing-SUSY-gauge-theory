import SelectedSector.RayPlane

/-! A perpendicular boost sends nonzero momentum on the original
plane into pairwise disjoint measurable events. The zero atom is
excluded throughout. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


def boostEvent (n : Spatial) (t : ℝ) : Set FourMomentum :=
  {p | 0 < p.1 ∧ p.1 - ⟪p.2,n⟫_ℝ = Real.exp t ^ 2 * (p.1 + ⟪p.2,n⟫_ℝ)}

theorem boostEvent_measurable (n : Spatial) (t : ℝ) : MeasurableSet (boostEvent n t) := by
  have h : Continuous (fun p : FourMomentum => ⟪p.2,n⟫_ℝ) :=
    continuous_snd.inner continuous_const
  exact (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_eq_fun (continuous_fst.sub h).measurable
      (continuous_const.mul (continuous_fst.add h)).measurable)

theorem boostEvent_iff {n : Spatial} (hn : ‖n‖ = 1)
    (p : FourMomentum) (hp : 0 ≤ p.1) (h : ⟪p.2,n⟫_ℝ = 0) (s t : ℝ) :
    rapidityMap n (Real.exp s) p ∈ boostEvent n t ↔ 0 < p.1 ∧ s = t := by
  let y := rapidityMap n (Real.exp s) p
  have hl : y.1 - ⟪y.2,n⟫_ℝ = Real.exp s * p.1 := by
    dsimp only [y,rapidityMap]
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hn,h]
    ring
  have hr : y.1 + ⟪y.2,n⟫_ℝ = p.1 / Real.exp s := by
    dsimp only [y,rapidityMap]
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hn,h]
    ring
  change 0 < y.1 ∧ y.1 - ⟪y.2,n⟫_ℝ = Real.exp t ^ 2 * (y.1 + ⟪y.2,n⟫_ℝ) ↔ _
  rw [hl,hr]
  by_cases hz : p.1 = 0
  · rw [hz] at hl hr
    have hy : y.1 = 0 := by simp only [mul_zero,zero_div] at hl hr; linarith
    simp [hy,hz]
  have hq := lt_of_le_of_ne hp (Ne.symm hz)
  have hy : 0 < y.1 := by
    linarith [mul_pos (Real.exp_pos s) hq,div_pos hq (Real.exp_pos s)]
  rw [and_iff_right hy,and_iff_right hq,← mul_div_assoc,eq_div_iff (Real.exp_pos s).ne',
    mul_right_comm,← pow_two]
  constructor
  · intro he
    exact Real.exp_injective ((sq_eq_sq₀ (Real.exp_pos s).le (Real.exp_pos t).le).mp
      (mul_right_cancel₀ hq.ne' he))
  · rintro rfl
    rfl

theorem boostEvent_read {n : Spatial} (hn : ‖n‖ = 1)
    (p : FourMomentum) (hp : 0 ≤ p.1) (h : ⟪p.2,n⟫_ℝ = 0) (s t : ℝ) :
    spectralEvent (boostEvent n t) (rapidityMap n (Real.exp s) p) =
      if s = t then 1 - energySymbol 0 p else 0 := by
  by_cases e : s = t <;> by_cases k : 0 < p.1 <;>
    simp [spectralEvent,indicator,boostEvent_iff hn p hp h,e,energySymbol,k,←not_lt]

#print axioms XuGap.SelectedSector.boostEvent
#print axioms XuGap.SelectedSector.boostEvent_measurable
#print axioms XuGap.SelectedSector.boostEvent_iff
#print axioms XuGap.SelectedSector.boostEvent_read
end XuGap.SelectedSector
