import Recovered.Alternative

/-! Nonzero mass anywhere off contact is read by arbitrarily small separated periodic probes. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {L : Micro S} {F : Boxes S} {I : ℕ → ℕ}
variable {f g : MagCoord → ℝ} {h w : C(PairBox,ℝ)} {k l : ℕ}
variable {R : ℕ → ℝ} {z₀ : SectorLimits F I}
variable {P : ∀ k, 0 < R k} (Z : ShellSelection P z₀)


theorem ShellSelection.local_signal (a : Z.stays) (s : away h)
    (p : 0 < ∫ x, h x ∂Z.exterior) : ∃ k, 0 < Z.piece k distinctSites := by
  obtain ⟨k,u⟩ := enough_mask s
  rw [Z.sum_formula a u] at p
  by_contra! j
  refine (not_le_of_gt p) (Finset.sum_nonpos fun i _ => ?_)
  have m : Z.piece i (distinctSitesᶜ) = 0 := Z.off a i
  have e : Z.piece i Set.univ = 0 := by
    rw [← Set.union_compl_self distinctSites]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [m,add_zero]; exact j _)) bot_le
  rw [Measure.measure_univ_eq_zero.mp e,integral_zero_measure]

theorem ShellSelection.lower_piece (a : Z.stays) (s : away h) (u : 0 ≤ h) (k : ℕ) :
    (∫ x, h x ∂Z.piece k) ≤ ∫ x, h x ∂Z.exterior :=
  le_of_tendsto_of_tendsto (Z.shell_limit a k h) (Z.test_limit a s)
    (Eventually.of_forall fun _ => shell_le _ _ u)

theorem ShellSelection.small (a : Z.stays) (s : away h) (p : 0 < ∫ x, h x ∂Z.exterior)
    {ρ : ℝ} (q : 0 < ρ) :
    ∃ (x y : MagCoord) (δ : ℝ), 0 < δ ∧ δ < ρ ∧ δ < 1/2 ∧
      tsupport (cellBump δ x) ×ˢ tsupport (cellBump δ y) ⊆ offPeriods ∧
      detects z₀ (cellBump δ x) (cellBump δ y) := by
  obtain ⟨k,b⟩ := Z.local_signal a s p
  letI := Z.finite k
  obtain ⟨x,y,δ,r,d,t,e,v⟩ := pair_detection b q
  have j := cut_product (cell_smooth δ x).continuous (cell_smooth δ y).continuous e
  exact ⟨x,y,δ,r,d,t,e,_,v.trans_le (Z.lower_piece a j (bump_positive x y δ) k),
    Z.pair_limit a _ _ e⟩

#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.local_signal
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.lower_piece
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.small

end XuGap.MagneticGrid.Recovered
end
