import Recovered.Exterior

/-! The sum is a genuine measure and each separated test is integrable against it. -/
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


theorem ShellSelection.can_read (a : Z.stays) (s : away h) : Integrable h Z.exterior := by
  obtain ⟨k,u⟩ := enough_mask s
  refine ⟨h.continuous.aestronglyMeasurable,?_⟩
  rw [HasFiniteIntegral,ShellSelection.exterior,lintegral_sum_measure,tsum_eq_sum (s:=Finset.range k)]
  · refine ENNReal.sum_lt_top.mpr fun i _ => ?_
    letI := Z.finite i
    exact (h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).2
  intro i e
  have g := Z.silent a i (price_free u i (Nat.le_of_not_gt (mt Finset.mem_range.mpr e)))
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [g] with x t
  simp [t]

theorem ShellSelection.sum_formula (a : Z.stays)
    (e : ∀ i ≥ k, mask i*h = h) :
    (∫ x, h x ∂Z.exterior) = ∑ i ∈ Finset.range k, ∫ x, h x ∂Z.piece i := by
  have u := Z.can_read a (away_iff.mpr ⟨k,e k le_rfl⟩)
  unfold ShellSelection.exterior at u ⊢
  rw [integral_sum_measure u]
  exact tsum_eq_sum fun i d => Z.hears a i
    (price_free e i (Nat.le_of_not_gt (mt Finset.mem_range.mpr d)))

theorem ShellSelection.test_limit (a : Z.stays) (s : away h) :
    Tendsto (fun u => amount (z₀.stage u) h) inOrder (𝓝 (∫ x, h x ∂Z.exterior)) := by
  obtain ⟨k,u⟩ := enough_mask s
  rw [Z.sum_formula a u]
  apply (tendsto_finset_sum (Finset.range k) (fun i _ => Z.shell_limit a i h)).congr
  intro t
  rw [←map_sum,←Finset.sum_mul,shell_sum,u _ le_rfl]

theorem ShellSelection.pair_limit (a : Z.stays) (c : Continuous f) (d : Continuous g)
    (e : tsupport f ×ˢ tsupport g ⊆ offPeriods) :
    Tendsto (fun u => normalizedMass (z₀.stage u) f g) inOrder
      (𝓝 ((∫ x, pairedTest c d x ∂Z.exterior : ℝ):ℂ)) := by
  have r := Z.test_limit a (cut_product c d e)
  exact ((Complex.continuous_ofReal.tendsto _).comp r).congr'
    (Eventually.of_forall fun _ => (amount_pair (fixed_even _ _ _) c d).symm)

#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.can_read
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.sum_formula
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.test_limit
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.pair_limit

end XuGap.MagneticGrid.Recovered
end
