import VacuumShare.Expense

/-! The sublevel bound and the share test must use the same point and the same subtraction. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon Recon.OnePt

namespace VacuumShare

variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C : ℝ}

theorem paid_pair {a p V θ δ : ℝ} (v : 1 ≤ V) (t : 0 < θ) (k : 0 < δ)
    (ap : 0 < a) (pp : 0 < p) (s : δ < a/(a+p))
    (u : Real.exp (θ * -(Real.log p / V)) < 1/δ) :
    let B := |Real.log (1/δ) / θ| + |Real.log δ|
    Real.exp (-(B * V)) ≤ p ∧ Real.exp (-(B * V)) ≤ a := by
  let b := Real.log (1/δ) / θ
  have h : Real.exp (-(b*V)) ≤ p := log_ticket t k (zero_lt_one.trans_le v) pp u
  have a1 : b*V ≤ |b| * V := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have a2 : |Real.log δ| ≤ |Real.log δ| * V := le_mul_of_one_le_right (abs_nonneg _) v
  have a3 : Real.exp (-((|b| + |Real.log δ|)*V)) ≤ δ * Real.exp (-(b*V)) := by
    rw [show δ * Real.exp (-(b*V)) = Real.exp (Real.log δ + -(b*V)) by rw [Real.exp_add,Real.exp_log k],Real.exp_le_exp]
    linarith [neg_le_abs (Real.log δ)]
  constructor
  · exact (Real.exp_le_exp.mpr (show -((|b| + |Real.log δ|)*V) ≤ -(b*V) by
      linarith [abs_nonneg (Real.log δ)])).trans h
  · exact a3.trans ((mul_le_mul_of_nonneg_left h k.le).trans (by
      nlinarith [(lt_div_iff₀ (add_pos ap pp)).mp s]))

theorem late_prices (lat : Lattices F j l)
    (size : PartitionSize S) (floor : LateFloor S d) (showing : Visible F d C)
    (hc : 0 < C) (width : F.lo + 4*C ≤ F.hi) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop, Priced (restrictDisk hc width S) d A i N := by
  obtain ⟨θ,t,M,m,b⟩ := late_expense size floor hc width
  obtain ⟨η,e,a⟩ := showing
  letI : IsFiniteMeasure (volume.restrict (window F C)) := by unfold window; infer_instance
  obtain ⟨δ,k,r⟩ := cheap (window F C) m e
  refine ⟨|Real.log (1/δ)/θ| + |Real.log δ|, by positivity, ?_⟩
  filter_upwards [a,b] with i hi gi
  filter_upwards [hi,gi] with N hn gn
  obtain ⟨x,hx,p,w⟩ := ticket (I := window F C) measurableSet_Icc k r
    (frac_int size hc width (i*d) N) gn.1
    (fun x _ => ⟨(frac_bounds F _ _ x).2.le,(Real.exp_pos _).le⟩) hn gn.2
  have hx' := window_sub hc width hx
  rw [finite_value S _ _ hx'] at p
  have hxs : x ∈ (strip F hc width).I := ⟨(le_add_of_nonneg_right hc.le).trans hx.1,
    hx.2.trans (sub_le_self _ hc.le)⟩
  exact ⟨x,hxs,paid_pair (volume_ge_one lat S (i*d)) t k (norm_pos_A (S := S) hx' (i*d) N) (norm_pos_P (S := S) hx' (i*d) N) p w⟩

end VacuumShare

#print axioms VacuumShare.paid_pair
#print axioms VacuumShare.late_prices
