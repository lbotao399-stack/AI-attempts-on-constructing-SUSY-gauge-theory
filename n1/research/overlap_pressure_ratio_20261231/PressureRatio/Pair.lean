import PressureRatio.Fraction

/-! Lower bounds in the original, untilted units. The cost of converting a magnetic witness is eventually at most one per volume. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon Recon.OnePt

namespace PressureRatio

variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C : ℝ}

variable {u : ℕ → ℝ}

theorem joint_lower {a p V θ δ t : ℝ} (v : 1 ≤ V) (h : 0 < θ) (k : 0 < δ)
    (ap : 0 < a) (pp : 0 < p) (tp : 0 < t) (small : -Real.log t / V < 1)
    (s : δ < a/(a+t*p)) (z : Real.exp (θ * -(Real.log p / V)) < 1/δ) :
    let B := |Real.log (1/δ) / θ| + 1 + |Real.log δ|
    Real.exp (-(B * V)) ≤ p ∧ Real.exp (-(B * V)) ≤ a := by
  let b := Real.log (1/δ) / θ
  have w := log_ticket h k (zero_lt_one.trans_le v) pp z
  have f := move_lower tp (B := 1) ((div_lt_iff₀ (zero_lt_one.trans_le v)).mp small).le w
  have d : (b+1)*V ≤ (|b|+1)*V :=
    mul_le_mul_of_nonneg_right (add_le_add_right (le_abs_self b) _) (by linarith)
  have c := le_mul_of_one_le_right (abs_nonneg (Real.log δ)) v
  have l : Real.exp (-((|b|+1+|Real.log δ|)*V)) ≤ δ * Real.exp (-((b+1)*V)) := by
    rw [show δ * Real.exp (-((b+1)*V)) = Real.exp (Real.log δ + -((b+1)*V)) by
      rw [Real.exp_add,Real.exp_log k],Real.exp_le_exp]
    linarith [neg_le_abs (Real.log δ)]
  change Real.exp (-((|b|+1+|Real.log δ|)*V)) ≤ p ∧ _
  constructor
  · apply le_trans _ w
    apply Real.exp_le_exp.mpr
    change _ ≤ -(b*V)
    linarith [abs_nonneg (Real.log δ)]
  · exact l.trans ((mul_le_mul_of_nonneg_left f k.le).trans (by
      nlinarith [(lt_div_iff₀ (add_pos ap (mul_pos tp pp))).mp s]))

theorem prepare (lat : Lattices F j l)
    (size : PartitionSize S) (floor : LateFloor S d) (showing : Comparison S d C u)
    (hc : 0 < C) (width : F.lo + 4*C ≤ F.hi) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop, Priced (restrictDisk hc width S) d A i N := by
  obtain ⟨θ,t,M,m,b⟩ := late_expense size floor hc width
  obtain ⟨wd,η,e,a⟩ := showing
  letI : IsFiniteMeasure (volume.restrict (window F C)) := by unfold window; infer_instance
  obtain ⟨δ,k,r⟩ := cheap (window F C) m e
  refine ⟨|Real.log (1/δ)/θ| + 1 + |Real.log δ|, by positivity, ?_⟩
  filter_upwards [a,b,wd.fade.eventually (gt_mem_nhds zero_lt_one)] with i hi gi ti
  filter_upwards [hi,gi] with N hn gn
  obtain ⟨x,hx,p,w⟩ := ticket (I := window F C) measurableSet_Icc k r
    (part_int size hc width (wd.pos i) (i*d) N) gn.1
    (fun x _ => ⟨(part_bounds F (wd.pos i) _ _ x).2.le,(Real.exp_pos _).le⟩) hn gn.2
  have hx' := window_sub hc width hx
  rw [part_value S _ _ _ hx'] at p
  have hxs : x ∈ (strip F hc width).I := ⟨(le_add_of_nonneg_right hc.le).trans hx.1,
    hx.2.trans (sub_le_self _ hc.le)⟩
  exact ⟨x,hxs,joint_lower (volume_ge_one lat S (i*d)) t k (norm_pos_A (S := S) hx' (i*d) N) (norm_pos_P (S := S) hx' (i*d) N) (wd.pos i) ti p w⟩

end PressureRatio

#print axioms PressureRatio.joint_lower
#print axioms PressureRatio.prepare
