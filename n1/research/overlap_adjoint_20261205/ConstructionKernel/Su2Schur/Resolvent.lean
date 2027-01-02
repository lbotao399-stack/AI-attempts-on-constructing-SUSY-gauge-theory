import Su2Schur.Complex
import Su2Network.Physical

/-! The geometric series for the lifted inverse converges on the entire determinant chart. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Network
open CliffordAlgebra
variable {n l : ℕ}


variable [NeZero n] {β m M : ℝ} {U : Config (n*3)} {d : Window}

theorem geometric {k : ℕ} [NeZero k] {X : Chart k → Op k}
    (h : FineRows d X (1/2)) (hx : ∀ u, Inside d.radius u → ‖X u‖ < 1) :
    FineRows d (fun u => (1 - X u)⁻¹) 2 := by
  have hs : HasSum (fun j : ℕ => (1/2:ℝ)^j) 2 := by
    simpa using small_sum 1
  rw [← hs.tsum_eq]
  refine Network.Rows.sum (F:=fun j u => X u ^ j) (fun j => h.pow j) hs.summable ?_
  intro u hu
  rw [Matrix.nonsing_inv_eq_ringInverse]
  exact hasSum_geom_series_inverse _ (hx u hu)

omit [NeZero n] in
theorem relative_cancel {L P : Op n} (h : IsUnit L) :
    (1 - L⁻¹ * (L - P))⁻¹ * L⁻¹ = P⁻¹ := by
  have hl := (Matrix.isUnit_iff_isUnit_det _).mp h
  rw [mul_sub,Matrix.nonsing_inv_mul _ hl,sub_sub_cancel,Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv L hl,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hl,mul_one]

def inverseCost (s : ℝ) := 2 * (20000 * slotCost s)

theorem resolvent (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    (hd : Room d M) :
    FineRows d (fun u => (full m (move U u))⁻¹) (inverseCost d.rate) := by
  have hx := (relative_rows h hm hM hd).mono hd.logs
  have hi := geometric hx (fun _ hu =>
    (Scalar.relative_bound h hm hM (in_ball U hd (hm.trans hM) hu)).trans_lt (by norm_num))
  apply (hi.mul (base_inverse h hm hM hd.tilt)).congr
  intro u _
  exact relative_cancel (all_admitted h hm (lifted U m) (by simp)).1

theorem charge_rows (d : Window) :
    FineRows d (fun _ => charge (n:=n)) (slotCost d.rate) :=
  base_spin d chargeSpin charge_norm.le

theorem charge_fiber (d : Window) :
    Network.Rows d (Network.root (n:=n)) Network.root (fun _ => charge (n:=n)) 12 := by
  refine ⟨fun i j => if i.1 = j.1 then 1 else 0,?_,?_⟩
  · intro i j
    dsimp only
    by_cases h : i.1 = j.1
    · rw [if_pos h,show Network.root i = Network.root j by simp [Network.root,h]]
      exact (located d (Network.root j) (charge i j)).mono ((entry_bound _ _ _).trans charge_norm.le)
    rw [if_neg h,show charge i j = 0 by simp [charge,liftSpin,h]]
    exact vanish _ _ _
  intro i
  rw [Fintype.sum_prod_type,Finset.sum_eq_single i.1]
  · norm_num [Fintype.card_prod]
  · intro x _ hx
    simp [Ne.symm hx]
  simp

def covariance (m : ℝ) (Z : Links (n*3)) := (charge * full m Z)⁻¹

def covarianceCost (s : ℝ) := inverseCost s * slotCost s

theorem covariance_rows (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    (hd : Room d M) :
    FineRows d (fun u => covariance m (move U u)) (covarianceCost d.rate) := by
  have hh := (charge_rows (n:=n*3) d).scale (-1)
  rw [norm_neg,norm_one,one_mul] at hh
  apply ((resolvent h hm hM hd).mul hh).congr
  intro u _
  rw [covariance,Matrix.mul_inv_rev,Matrix.inv_eq_left_inv charge_inverse,neg_one_smul]

end XuGap.Su2Construction.Schur
end
