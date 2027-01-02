import Su2Schur.Route

/-! Absolute summation of the actual iterated derivatives with an open path through both endpoints. -/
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


def openFee (d : Window) (x y : Site n) (w : Words n) :=
  d.radius ^ w.1 * Real.exp (d.rate * route x y (letters w))

theorem openFee_nonneg (d : Window) (x y : Site n) (w : Words n) :
    0 ≤ openFee d x y w :=
  mul_nonneg (pow_nonneg d.radius_pos.le _) (Real.exp_pos _).le

theorem openFee_le (d : Window) (x y : Site n) (w : Words n) (z : ℂ) :
    ‖z‖ * openFee d x y w ≤ Network.price d x y (letters w) z := by
  rw [openFee,Network.price,letters_length,← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (pow_nonneg d.radius_pos.le _))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (route_le _ _ _))
    d.rate_pos.le)

def openDegree (x y : Site n) (F : Chart n → ℂ) (s : ℝ) (k : ℕ) : ℝ :=
  (∑ v : Fin k → Label n, ‖vertex F v‖ * Real.exp (s * route x y (List.ofFn v))) /
    k.factorial

theorem openDegree_nonneg (x y : Site n) (F : Chart n → ℂ) (s : ℝ) (k : ℕ) :
    0 ≤ openDegree x y F s k :=
  div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (Nat.cast_nonneg _)

variable {d : Window} {F : Chart n → ℂ} {b : ℝ}

theorem open_order (x y : Site n) (E : Expansion d F b b) (k : ℕ) :
    openDegree x y F d.rate k * d.radius^k ≤
      ∑ v : Fin k → Label n, ‖Network.coefficient E ⟨k,v⟩‖ * openFee d x y ⟨k,v⟩ := by
  have hn : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [openDegree,div_mul_eq_mul_div,div_le_iff₀ hn,mul_comm _ (k.factorial:ℝ),Finset.sum_mul]
  apply le_trans _ (vertex_fee (openFee d x y) (openFee_nonneg _ _ _)
    (fun v σ => by simp only [openFee,letters,route_perm]) E)
  apply Finset.sum_le_sum
  intro v _
  simp only [openFee,letters]
  exact le_of_eq (by ring)

theorem open_budget [NeZero n] {x y : Site n} (h : Expands d x y F b) :
    AnalyticAt ℂ F 0 ∧ (∀ u, Inside d.radius u → HasSum (fun k => homogeneous F k u) (F u)) ∧
    Summable (fun k => openDegree x y F d.rate k * d.radius^k) ∧
    (∑' k, openDegree x y F d.rate k * d.radius^k) ≤ b := by
  obtain ⟨E,hs,hb⟩ := open_expansion h
  have hm (i : E.I) := openFee_le d x y (E.index i) (E.coeff i)
  have hh := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (norm_nonneg _) (openFee_nonneg _ _ _ _)) hm hs
  obtain ⟨hp,hk⟩ := collect_price E (openFee d x y) (openFee_nonneg _ _ _) hh
  have hg (k : ℕ) : openDegree x y F d.rate k * d.radius^k ≤
      ∑' v : Fin k → Label n, ‖Network.coefficient E ⟨k,v⟩‖ * openFee d x y ⟨k,v⟩ := by
    rw [tsum_fintype]
    exact open_order x y E k
  have ht := Summable.of_nonneg_of_le (fun k => mul_nonneg (openDegree_nonneg _ _ _ _ _)
    (pow_nonneg d.radius_pos.le k)) hg hp.sigma
  exact ⟨(power_series E).analyticAt, fun _ hu => homogeneous_sum E hu, ht,
    (ht.tsum_le_tsum hg hp.sigma).trans
      (hp.tsum_sigma.symm.le.trans (hk.trans ((hh.tsum_le_tsum hm hs).trans hb)))⟩

end XuGap.Su2Construction.Schur
end
