import YM.CF.Flare.Home
import YM.CF.Kea.Cool

/-!
# The fermion factor near a harmful background

The fermion factor of a flat background is a product over momenta. It vanishes when a shifted
momentum is zero. If every shifted momentum is at distance `l/N` from zero, then the
factor is at least a fixed power of `l` times the regularized product `iceK`. Only a bounded number
of momenta is close to zero, so the power does not depend on the volume.
-/

set_option autoImplicit false
noncomputable section
namespace YM.CF.Toron
open Function Filter Metric Finset NormedSpace Lattice Laurent Kea Lat Fir Tulip Rush Cube Jill Ember SU Dial Thera Flare
open scoped BigOperators
variable {N : Side} {d : Candle}

/-- A phase factor differs from one by at most the size of its angle. -/
lemma phase_le (x : ℝ) : ‖pw x-1‖ ≤ |x| := by
  unfold pw BZ.phase
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x)
  rwa [mul_comm Complex.I,Real.norm_eq_abs] at this

/-- The distance of a shifted momentum from zero. -/
lemma angle_low {l : ℝ} (F : Slide N d) (h : Medal N d l) (i : Stag N) : l/Real.pi*pinch N ≤ ‖angle F i‖ := by
  obtain ⟨a,ha⟩ := h i.2
  have e := catchV N d i.2 F i rfl a
  have hN : (0:ℝ)<N.val := nPos N
  have k : l ≤ N.val*|angle F i a| := by
    have e2 : BallG N d i.2 a+1= -(pw (N.val*angle F i a)-1) := by rw [phase_p,e]; ring
    rw [e2,norm_neg] at ha
    refine ha.trans ((phase_le _).trans_eq ?_); rw [abs_mul,abs_of_pos hN]
  have k2 : |angle F i a| ≤ ‖angle F i‖ := by simpa using norm_le_pi_norm (angle F i) a
  unfold pinch
  rw [div_mul_div_comm,mul_comm l,mul_div_mul_left _ _ Real.pi_pos.ne',div_le_iff₀ hN]
  nlinarith

theorem amplitude {j : ℕ} (p : 1 ≤ j) {r : ℝ} (hr : 0<r) : ∃ (A : ℕ) (c : ℝ),0<c ∧ ∀ N : Side,Even N.val → ∀ (d : Candle) (F : Slide N d)
    (M : Jill.Male) (l : ℝ),0 ≤ l → l ≤ 1 → Medal N d l → (c*l^2)^A*iceK j F M r ≤ ∏ i : Stag N,disk j M (angle F i) := by
  obtain ⟨A,hA⟩ := risky_card j p r hr
  obtain ⟨c0,T,h0,hT,H⟩ := zip p
  refine ⟨A,min (c0/(Real.pi^2*r)) 1,lt_min (by positivity) one_pos,fun N hN d F M l l0 l1 hm => ?_⟩
  set c := min (c0/(Real.pi^2*r)) 1 with hc
  have c0' : 0<c := lt_min (by positivity) one_pos
  have q0 : 0 ≤ c*l^2 := by positivity
  have q1 : c*l^2 ≤ 1 := by
    have : l^2 ≤ 1 := by nlinarith
    have : c ≤ 1 := min_le_right _ _
    nlinarith [sq_nonneg l]
  have hp := pinch_pos N
  have e : ∀ i : Stag N,(if i∈risky F j M r then c*l^2 else 1)*cup N j M r (angle F i) ≤ disk j M (angle F i) := by
    intro i
    split_ifs with hi
    · have hd : disk j M (angle F i) ≤ r*pinch N^2 := (mem_filter.mp hi).2
      have hu : cup N j M r (angle F i)=r*pinch N^2 := max_eq_left hd
      rw [hu]
      refine le_trans ?_ (H M _ (up_p F hN i)).1
      have k := angle_low F hm i
      have k2 : (l/Real.pi*pinch N)^2 ≤ ‖angle F i‖^2 := pow_le_pow_left₀ (by positivity) k 2
      refine le_trans ?_ (mul_le_mul_of_nonneg_left k2 h0.le)
      have k3 : c*r ≤ c0/Real.pi^2 := by
        have := mul_le_mul_of_nonneg_right (min_le_left (c0/(Real.pi^2*r)) 1) hr.le
        refine this.trans_eq ?_; field_simp
      calc c*l^2*(r*pinch N^2)=c*r*(l^2*pinch N^2) := by ring
        _ ≤ c0/Real.pi^2*(l^2*pinch N^2) := mul_le_mul_of_nonneg_right k3 (by positivity)
        _ = _ := by field_simp
    · have hd : r*pinch N^2 ≤ disk j M (angle F i) := by
        by_contra h; exact hi (mem_filter.mpr ⟨mem_univ _,(not_le.mp h).le⟩)
      rw [one_mul]; exact (max_eq_right hd).le
  calc (c*l^2)^A*iceK j F M r ≤ (c*l^2)^(risky F j M r).card*iceK j F M r :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one q0 q1 (hA N hN d F M)) (ice_p j F M hr).le
    _ = ∏ i : Stag N,(if i∈risky F j M r then c*l^2 else 1)*cup N j M r (angle F i) := by
        rw [Finset.prod_mul_distrib,Finset.prod_ite_mem,univ_inter,prod_const]; rfl
    _ ≤ _ := prod_le_prod (fun i _ => mul_nonneg (by split_ifs <;> [exact q0;exact zero_le_one]) (cup_p M hr _).le) fun i _ => e i
end YM.CF.Toron
end
