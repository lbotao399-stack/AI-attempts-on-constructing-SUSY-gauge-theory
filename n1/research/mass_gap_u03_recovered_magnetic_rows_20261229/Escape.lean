import Recovered.Radon

/-! Escaping mass in one shell is witnessed by a single arbitrarily small smooth pair. -/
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


theorem ShellSelection.annulus (k : ℕ) :
    (Z.out k).val (mask (2*(k+1))) = (Z.out k).val 1 := by
  refine tendsto_nhds_unique_of_eventuallyEq (Z.tends k _) (Z.tends k 1)
    (Eventually.of_forall fun u => ?_)
  simp only [inner_value,shell_inside,mul_one]

theorem ShellSelection.seen (e : (Z.out k).val 1 = 1) :
    0 < pairMeasure (Z.good k) distinctSites := by
  letI := pair_finite (Z.good k)
  let w := mask (2*(k+1))
  have b : 0 < ∫ x, w x ∂pairMeasure (Z.good k) := by
    unfold w
    rw [pair_representation,Z.annulus,e]
    exact zero_lt_one
  have c := (integral_pos_iff_support_of_nonneg (f:=w) (fun x => (mask_bounds _ _).1)
    (w.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp b
  exact c.trans_le (measure_mono ((subset_tsupport w).trans (mask_supported _)))

theorem shell_le (L : Micro S) (k : ℕ) (p : 0 ≤ h) :
    amount L (shell k*h) ≤ amount L h := by
  apply amount_order
  intro x
  have u : shell k x ≤ 1 := (sub_le_self _ (mask_bounds _ _).1).trans (mask_bounds _ _).2
  exact mul_le_of_le_one_left (p x) u

theorem ShellSelection.blow (e : (Z.out k).val 1 = 1) (p : 0 ≤ h) (u : 0 < (Z.out k).val h) :
    Tendsto (fun t => amount (z₀.stage t) h) inOrder atTop := by
  have v := (Z.tends k h).eventually (lt_mem_nhds (half_lt_self u))
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [v,(Z.escape e).eventually (eventually_ge_atTop (b/((Z.out k).val h/2)))]
    with t y x
  have r := divisor_pos (z₀.stage t) k (P k)
  rw [inner_value,lt_inv_mul_iff₀ r] at y
  have z := (div_le_iff₀ (half_pos u)).mp x
  exact z.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (P k).le)
    (half_pos u).le).trans (y.le.trans (shell_le _ _ p)))

theorem ShellSelection.witness (e : (Z.out k).val 1 = 1) {ρ : ℝ} (q : 0 < ρ) :
    ∃ (x y : MagCoord) (δ : ℝ), 0 < δ ∧ δ < ρ ∧ δ < 1/2 ∧
      tsupport (cellBump δ x) ×ˢ tsupport (cellBump δ y) ⊆ offPeriods ∧
      Tendsto (fun t => (normalizedMass (z₀.stage t) (cellBump δ x) (cellBump δ y)).re)
        inOrder atTop := by
  letI := pair_finite (Z.good k)
  obtain ⟨x,y,δ,a,b,c,s,u⟩ := pair_detection (Z.seen e) q
  rw [pair_representation] at u
  refine ⟨x,y,δ,a,b,c,s,(Z.blow e (bump_positive _ _ _) u).congr ?_⟩
  intro t
  have t₀ : Even (z₀.stage t).side := fixed_even _ _ _
  rw [amount_pair t₀ (cell_smooth δ x).continuous (cell_smooth δ y).continuous,
    Complex.ofReal_re]
  rfl

#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.annulus
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.seen
#print axioms XuGap.MagneticGrid.Recovered.shell_le
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.blow
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.witness

end XuGap.MagneticGrid.Recovered
end
