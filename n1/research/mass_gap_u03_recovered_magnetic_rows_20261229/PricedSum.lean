import Recovered.TermBlock

/-! Sum the twelve components and each countable label without discarding either power. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Slot)
variable {n k : ℕ} [NeZero n] {a b r : ℝ} {s : Selection} {A : Config n}
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCompleteRadius948
open XuGap.ActualStationaryCompleteFamilyBudget948
open XuGap.ActualStationaryCountableMarkedEval948
open XuGap.ActualStationaryCompleteRosterHistory948
open XuGap.ActualStationaryCompleteCanonicalMass948
variable {T : RootedRoster k a}
open XuGap.ActualNativeQColor XuGap.ActualNativeColorMatrix
open XuGap.ActualFiniteSU2OverlapU01 (Site)
variable {P : BlockMap T n}

open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.ActualNativeTorusWeight (torusWeight torusWeight_ge torusNatDist torusShift
  torusNatDist_le indexNatLength)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualMagneticGraphBound
open XuGap.ActualNativePhysicalSignDefect (nativeRate)
variable {c : ℝ}
variable {u : ℝ}

theorem weighted_sum {I L : Type} [Fintype I] {g : I → L → ℂ} {f : L → ℝ} {v : ℝ}
    (hw : 0 < v) (hb : Summable f) (h : ∀ l, v * (∑ i, ‖g i l‖) ≤ f l * u) :
    (∀ i, Summable (fun l => ‖g i l‖)) ∧
    (∑ i, v * ‖∑' l, g i l‖) ≤ (∑' l, f l) * u := by
  have a (l) : (∑ i, ‖g i l‖) ≤ f l * (u/v) := by
    rw [← mul_div_assoc,le_div_iff₀ hw,mul_comm _ v]
    exact h l
  obtain ⟨p,t⟩ := sum_weighted hb a
  rw [← mul_div_assoc,le_div_iff₀ hw,mul_comm _ v] at t
  exact ⟨p,by rw [← Finset.mul_sum]; exact t⟩

theorem priced_row (d : small A u) (e : Controls P c u) (i : Slot n) (y : Site n) :
    (∀ f : PhysicalSpin, Summable (fun l => ‖P.entry A i (y,f) l‖)) ∧
    (∑ f : PhysicalSpin, weight c i.1 y * ‖P.read A i (y,f)‖) ≤
      (∑' l, cost T.F T.d T.ρ a (P.sites i.1) (P.sites y) l) * (fibrePrice * u^k) := by
  have hp : 0 < weight c i.1 y := zero_lt_one.trans_le (weight_one e.hc _ _)
  apply weighted_sum (g:=fun f l => P.entry A i (y,f) l) hp (T.hsum _ _)
  intro l
  let B := P.value (P.sites i.1) (P.sites y) l
  let w := ((T.F.marks (P.sites i.1) (P.sites y) l).map (sample A P.mark)).prod
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hp.le) (charged_block d e i.1 y l)
  change (∑ f : PhysicalSpin, ‖colorEntry B (reflectSpin i.2) (reflectSpin f) * w‖) ≤ _
  simp only [norm_mul,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((reflectSpin.sum_comp (fun j => ‖colorEntry B (reflectSpin i.2) j‖)).trans_le
      (fibre_row B _)) (norm_nonneg _)

theorem priced_col (d : small A u) (e : Controls P c u) (x : Site n) (j : Slot n) :
    (∑ f : PhysicalSpin, weight c x j.1 * ‖P.read A (x,f) j‖) ≤
      (∑' l, cost T.F T.d T.ρ a (P.sites x) (P.sites j.1) l) * (fibrePrice * u^k) := by
  have hp : 0 < weight c x j.1 := zero_lt_one.trans_le (weight_one e.hc _ _)
  refine (weighted_sum (g:=fun f l => P.entry A (x,f) j l) hp (T.hsum _ _) ?_).2
  intro l
  let B := P.value (P.sites x) (P.sites j.1) l
  let w := ((T.F.marks (P.sites x) (P.sites j.1) l).map (sample A P.mark)).prod
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hp.le) (charged_block d e x j.1 l)
  change (∑ f : PhysicalSpin, ‖colorEntry B (reflectSpin f) (reflectSpin j.2) * w‖) ≤ _
  simp only [norm_mul,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((reflectSpin.sum_comp (fun i => ‖colorEntry B i (reflectSpin j.2)‖)).trans_le
      (fibre_col B _)) (norm_nonneg _)

#print axioms XuGap.MagneticGrid.Recovered.weighted_sum
#print axioms XuGap.MagneticGrid.Recovered.priced_row
#print axioms XuGap.MagneticGrid.Recovered.priced_col

end XuGap.MagneticGrid.Recovered
end
