import Recovered.Blocks
import Recovered.Fibre

/-! Estimate an entire color-spin row or column before summing the block labels. -/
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

def unitPrice (s : Selection) (n : ℕ) := fibrePrice * (markPrice s * (n:ℝ)⁻¹^2)

theorem price_nonneg (s : Selection) (n : ℕ) : 0 ≤ unitPrice s n :=
  mul_nonneg fibre_pos.le (mul_nonneg (mark_pos _).le (sq_nonneg _))

theorem block_chord (P : BlockMap T n)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) (ha : 0 ≤ a)
    (h : window n k a) (x y : T.X) (l : T.L) :
    fibrePrice * ‖P.value x y l‖ * ‖((T.F.marks x y l).map (sample A P.mark)).prod‖ ≤
      cost T.F T.d T.ρ a x y l * unitPrice s n := by
  have v : ‖P.value x y l‖ ≤ ‖T.F.coefficient x y l‖ :=
    (transported _ _ _ (P.unitL x y l) (P.unitR x y l)).trans_eq (P.same x y l)
  have w := term_bound q T.d_nonneg T.ρ_nonneg ha P.lengths h x y l
  rw [eval,norm_mul] at w
  rw [mul_assoc, unitPrice,mul_left_comm (cost _ _ _ _ _ _ _)]
  apply mul_le_mul_of_nonneg_left _ fibre_pos.le
  exact (mul_le_mul_of_nonneg_right v (norm_nonneg _)).trans w

theorem charge_row (P : BlockMap T n)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) (ha : 0 ≤ a)
    (h : window n k a) (i : Slot n) (y : Site n) (l : T.L) :
    (∑ f : PhysicalSpin, ‖P.entry A i (y,f) l‖) ≤
      cost T.F T.d T.ρ a (P.sites i.1) (P.sites y) l * unitPrice s n := by
  let B := P.value (P.sites i.1) (P.sites y) l
  let w := ((T.F.marks (P.sites i.1) (P.sites y) l).map (sample A P.mark)).prod
  change (∑ f : PhysicalSpin, ‖colorEntry B (reflectSpin i.2) (reflectSpin f) * w‖) ≤ _
  simp only [norm_mul,← Finset.sum_mul]
  refine le_trans ?_ (block_chord P q ha h (P.sites i.1) (P.sites y) l)
  exact mul_le_mul_of_nonneg_right
    ((reflectSpin.sum_comp (fun j => ‖colorEntry B (reflectSpin i.2) j‖)).trans_le
      (fibre_row B _)) (norm_nonneg _)

theorem charge_col (P : BlockMap T n)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) (ha : 0 ≤ a)
    (h : window n k a) (x : Site n) (j : Slot n) (l : T.L) :
    (∑ f : PhysicalSpin, ‖P.entry A (x,f) j l‖) ≤
      cost T.F T.d T.ρ a (P.sites x) (P.sites j.1) l * unitPrice s n := by
  let B := P.value (P.sites x) (P.sites j.1) l
  let w := ((T.F.marks (P.sites x) (P.sites j.1) l).map (sample A P.mark)).prod
  change (∑ f : PhysicalSpin, ‖colorEntry B (reflectSpin f) (reflectSpin j.2) * w‖) ≤ _
  simp only [norm_mul,← Finset.sum_mul]
  refine le_trans ?_ (block_chord P q ha h (P.sites x) (P.sites j.1) l)
  exact mul_le_mul_of_nonneg_right
    ((reflectSpin.sum_comp (fun i => ‖colorEntry B i (reflectSpin j.2)‖)).trans_le
      (fibre_col B _)) (norm_nonneg _)

#print axioms XuGap.MagneticGrid.Recovered.unitPrice
#print axioms XuGap.MagneticGrid.Recovered.price_nonneg
#print axioms XuGap.MagneticGrid.Recovered.block_chord
#print axioms XuGap.MagneticGrid.Recovered.charge_row
#print axioms XuGap.MagneticGrid.Recovered.charge_col

end XuGap.MagneticGrid.Recovered
end
