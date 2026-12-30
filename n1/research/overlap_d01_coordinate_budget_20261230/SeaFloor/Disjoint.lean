import SeaFloor.UnitColumn

/-! A hopping matrix is supported on one directed neighbour pair. The spin lift does not enlarge the support. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFloor

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames
variable {n : ℕ} [NeZero n]

theorem outside_axis (U : Config n) (μ : Fin 4) (i j : Slot n)
    (h : ¬ Adjacent i.1 j.1 μ) : hop U μ i j = 0 := by
  rw [hop,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases e : i.1 = k.1
  · have f : j.1 ≠ advance k.1 μ := by rw [← e]; exact fun t => h (.inl t)
    have b : k.1 ≠ advance j.1 μ := by rw [← e]; exact fun t => h (.inr t)
    simp [Matrix.star_apply,shift,f,b]
  · simp [liftSpin,e]

theorem no_crossing (hn : 2 ≤ n) (U : Config n) (i j : Slot n) :
    ‖defect U i j‖ ^ 2 = ∑ μ : Fin 4, ‖hop U μ i j‖ ^ 2 := by
  rw [defect_sum,Matrix.sum_apply]
  by_cases a : ∃ μ, Adjacent i.1 j.1 μ
  · obtain ⟨μ,hμ⟩ := a
    have z (ν : Fin 4) (hne : ν ≠ μ) : hop U ν i j = 0 :=
      outside_axis _ _ _ _ (fun hν => hne (axis_unique hn hν hμ))
    rw [Finset.sum_eq_single μ (fun ν _ e => z ν e) (by simp),
      Finset.sum_eq_single μ (fun ν _ e => by rw [z ν e]; simp) (by simp)]
  · push_neg at a
    simp [fun μ => outside_axis U μ i j (a μ)]

theorem hop_mass (U : Config n) (j : Slot n) (μ : Fin 4) :
    columnMass (hop U μ) j = columnMass (shift U μ - star (shift U μ)) j := by
  apply column_unitary
  rw [liftSpin_star,gamma_star,liftSpin_mul,gamma_sq,liftSpin_one]

theorem column_split (hn : 2 ≤ n) (U : Config n) (j : Slot n) :
    columnMass (defect U) j = ∑ μ : Fin 4, columnMass (shift U μ - star (shift U μ)) j := by
  simp only [← hop_mass]
  unfold columnMass
  simp only [no_crossing hn]
  rw [Finset.sum_comm]

#print axioms XuGap.SeaFloor.outside_axis
#print axioms XuGap.SeaFloor.no_crossing
#print axioms XuGap.SeaFloor.hop_mass
#print axioms XuGap.SeaFloor.column_split

end XuGap.SeaFloor
