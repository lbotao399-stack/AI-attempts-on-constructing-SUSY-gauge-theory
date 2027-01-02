import Su2Network.Sparse

/-! Each orientation uses the same ordered link, including the antiperiodic seam. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable [NeZero n] {d : Window}

theorem hop_entry (U : Config n) (μ : Fin 4) (i j : Slot n)
    (hs : chargeRate d.rate * d.radius ≤ 1/2) :
    Expands d i.1 i.1 (fun u => hopLink (move U u) μ i j - hopLink (actual U) μ i j)
      (linkCost d.rate * d.radius) := by
  simp only [hop_at]
  by_cases hij : j.1 = advance i.1 μ ∧ i.2.1 = j.2.1
  · simp only [if_pos hij,← mul_sub]
    have he := ((link_rows U (i.1,μ) hs).entry i.2.2 j.2.2).scale (spinSeam i.1 μ)
    rw [show ‖spinSeam i.1 μ‖ = 1 by unfold spinSeam; split <;> simp,one_mul] at he
    exact he
  simp only [if_neg hij,sub_zero]
  exact (vanish _ _ _).mono (mul_nonneg (linkCost_pos _).le d.radius_pos.le)

theorem hop_vanish (Z : Links n) (μ : Fin 4) (i j : Slot n)
    (h : j.1 ≠ advance i.1 μ) : hopLink Z μ i j = 0 := by
  simp [hop_at,h]

def hopCost (s : ℝ) := 12 * Real.exp s * linkCost s

theorem hopCost_pos (s : ℝ) : 0 < hopCost s :=
  mul_pos (by positivity) (linkCost_pos _)

theorem hop_rows (U : Config n) (μ : Fin 4) (hs : chargeRate d.rate * d.radius ≤ 1/2) :
    FineRows d (fun u => hopLink (move U u) μ - hopLink (actual U) μ)
      (hopCost d.rate * d.radius) ∧
    FineRows d (fun u => (hopLink (move U u) μ)ᵀ - (hopLink (actual U) μ)ᵀ)
      (hopCost d.rate * d.radius) := by
  have hx := linkCost_pos d.rate
  have hr := d.radius_pos
  rw [show hopCost d.rate * d.radius =
    12 * (Real.exp (d.rate*1) * (linkCost d.rate*d.radius)) by
      unfold hopCost; rw [mul_one]; ring]
  constructor
  · apply one_fiber (fun i => advance i.1 μ) (by positivity)
    · intro i j hj
      apply reposition (hop_entry U μ i j hs)
      simp only [point,hj,length_self,Nat.cast_zero,zero_add]
      exact_mod_cast step i.1 μ
    intro i j hj u
    simp only [Matrix.sub_apply,hop_vanish _ _ _ _ hj,sub_zero]
  apply one_fiber (fun i => (advancePerm μ).symm i.1) (by positivity)
  · intro i j hj
    have he : i.1 = advance j.1 μ := (((advancePerm μ).eq_symm_apply).mp hj).symm
    apply reposition (hop_entry U μ j i hs)
    simp only [point,he,length_self,Nat.cast_zero,add_zero,flip (advance _ _) _]
    exact_mod_cast step j.1 μ
  intro i j hj u
  have hh : i.1 ≠ advance j.1 μ := fun he => hj (((advancePerm μ).eq_symm_apply).mpr he.symm)
  simp only [Matrix.sub_apply,Matrix.transpose_apply,hop_vanish _ _ _ _ hh,sub_zero]

end XuGap.Su2Construction.Network
end
