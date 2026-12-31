import YM.CF.Vp929.Analysis.Shooting

/-! # Holomorphic tuning in the full disk

Input: the bounds on the same correction functions as in November
§122. The estimate uses every smaller Cauchy circle in a disk of
twice the original radius. The result controls the error after a
finite number of iterations and each derivative in the open disk.
Only the prescribed shift varies. The initial arrays stay fixed. -/

noncomputable section
namespace Paper
open Complex Filter Function Metric Set Topology
open YM.CF.VolumeRate
open scoped NNReal
variable {k : ℕ} {r d B : ℕ → ℝ} {Δ : ℕ → Bet k → ℂ}
set_option maxHeartbeats 700000

/-- There is no boundary regularity hypothesis in (122.2).
Take every smaller Cauchy circle before using the full radius. -/
theorem open_disk_bound {f : ℂ → ℂ} {z : ℂ} {R M : ℝ} (p : 0 < R)
    (h : DifferentiableOn ℂ f (ball z R)) (b : ∀ w ∈ ball z R, ‖f w‖ ≤ M) :
    ‖deriv f z‖ ≤ M/R := by
  have nonneg := (norm_nonneg _).trans (b z (mem_ball_self p))
  apply le_of_not_gt
  intro bad
  have q := (div_nonneg nonneg p.le).trans_lt bad
  obtain ⟨t,a,c⟩ := exists_between
    (show M/‖deriv f z‖ < R from (div_lt_iff₀ q).mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ p).mp bad))
  have pt := (div_nonneg nonneg q.le).trans_lt a
  have u := closedBall_subset_ball (x:=z) c
  have e : ‖deriv f z‖ ≤ M/t := by
    rw [← cderiv_eq_deriv isOpen_ball h pt u]
    exact norm_cderiv_le pt fun w hw => b w (u (sphere_subset_closedBall hw))
  exact ((div_lt_iff₀ q).mp a).not_ge ((mul_comm ..).trans_le ((le_div_iff₀ pt).mp e))

/-- A coordinate used by correction j has radius at least r (j+1).
Treat the closed segment and the open transverse disk separately. -/
theorem along_trials (h : Posts r d B Δ) {x y : Bet k}
    (hx : x ∈ area r B 1 0) (hy : y ∈ area r B 1 0) (ne : x ≠ y)
    {j : ℕ} {z : ℂ} (hz : z ∈ segment ℝ (0:ℂ) 1) :
    MapsTo (fun w : ℂ => y+w • (x-y)) (ball z (2*r (j+1)/‖x-y‖))
      (area r B 3 (j+1)) := by
  have on_line (i : ℕ) (hi : i ≤ k) :
      ‖(y+z • (x-y)).read i - (B i : ℂ)‖ ≤ r i := by
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    have a := hy i (Nat.zero_le _) hi
    have b := hx i (Nat.zero_le _) hi
    rw [one_mul] at a b
    have c := (convex_closedBall (B i:ℂ) (r i)).mapsTo_lineMap
      (mem_closedBall_iff_norm.mpr a) (mem_closedBall_iff_norm.mpr b) ht
    apply mem_closedBall_iff_norm.mp
    convert c using 1
    simp [AffineMap.lineMap_apply,Bet.read,Complex.real_smul]
    ring
  intro w hw i hj hi
  have p := norm_sub_pos_iff.mpr ne
  have e : (y+w • (x-y)).read i - (B i:ℂ) =
      ((y+z • (x-y)).read i - (B i:ℂ)) + (w-z)*(x.read i-y.read i) := by
    simp [Bet.read]
    ring
  rw [e]
  refine (norm_add_le ..).trans (le_trans (add_le_add (d:=‖w-z‖*‖x-y‖) (on_line i hi) ?_) ?_)
  · exact (norm_mul ..).trans_le (mul_le_mul_of_nonneg_left
      (show ‖x.read i-y.read i‖ ≤ ‖x-y‖ from norm_le_pi_norm (x-y) _) (norm_nonneg _))
  have v := (lt_div_iff₀ p).mp (mem_ball_iff_norm.mp hw)
  linarith only [v,h.mono hj]

/-- Lipschitz estimate for each step. Only coordinates above j
must stay in the analytic domain. -/
theorem complex_correction (h : Posts r d B Δ) {x y : Bet k}
    (hx : x ∈ area r B 1 0) (hy : y ∈ area r B 1 0) {j : ℕ} (hj : j < k) :
    ‖Δ j x-Δ j y‖ ≤ d j / r (j+1) * (‖x-y‖/2) := by
  by_cases ne : x = y
  · simp [ne]
  let R := 2*r (j+1)/‖x-y‖
  have p := h.pos (j+1)
  have q := norm_sub_pos_iff.mpr ne
  have u : 0 < R := by unfold R; positivity
  let f (z : ℂ) := Δ j (y+z • (x-y))
  have hd (z : ℂ) (hz : z ∈ segment ℝ (0:ℂ) 1) :
      DifferentiableOn ℂ f (ball z R) :=
    h.holo _ isOpen_ball _ hj _ (along_trials h hx hy ne hz)
      (Differentiable.differentiableOn (by fun_prop))
  have b (z : ℂ) (hz : z ∈ segment ℝ (0:ℂ) 1) : ‖deriv f z‖ ≤ d j/R :=
    open_disk_bound u (hd z hz) fun w hw =>
      h.bound _ hj _ (along_trials h hx hy ne hz hw)
  have v := (convex_segment (0:ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hd z hz).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self u)))
    b (left_mem_segment ..) (right_mem_segment ..)
  have e : d j/R = d j / r (j+1) * (‖x-y‖/2) := by unfold R; field_simp
  simpa only [e,f,one_smul,zero_smul,add_sub_cancel,add_zero,sub_zero,norm_one,mul_one] using v

/-- Summing the Cauchy estimates loses no factor for the number of scales. -/
theorem complex_remainder (h : Posts r d B Δ) {x y : Bet k}
    (hx : x ∈ area r B 1 0) (hy : y ∈ area r B 1 0)
    (i : ℕ) (hi : i ≤ k) :
    ‖∑ j ∈ Finset.range i, (Δ j x - Δ j y)‖ ≤ ‖x-y‖/800 := by
  refine (norm_sum_le ..).trans (le_trans (Finset.sum_le_sum fun j w =>
    complex_correction h hx hy ((Finset.mem_range.mp w).trans_le hi)) ?_)
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (h.small i) (show 0 ≤ ‖x-y‖/2 by positivity)).trans_eq
    (by ring)

/-- The map contracts in the unweighted maximum norm. -/
theorem complex_contract (h : Posts r d B Δ) (z : ℂ) :
    LipschitzOnWith (1/800 : ℝ≥0) (updateBet B Δ z) (area r B 1 0) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  push_cast
  simp only [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Pi.sub_apply]
  unfold updateBet
  rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  exact (complex_remainder h hx hy i (Nat.le_of_lt_succ i.prop)).trans_eq (by ring)

/-- The slack is three quarters of the accumulated increase of radius. -/
theorem complex_box (h : Posts r d B Δ) {x : Bet k} (hx : x ∈ area r B 1 0)
    (z : ℂ) (i : ℕ) (hi : i ≤ k) :
    ‖(updateBet B Δ z x).read i - (B i : ℂ)‖ ≤ ‖z‖+(r i-r 0)/4 := by
  rw [Bet.read_of_le _ hi]
  unfold updateBet
  dsimp only
  rw [add_assoc, add_comm (B i:ℂ), add_sub_cancel_right]
  refine (norm_add_le ..).trans (add_le_add le_rfl ((norm_sum_le ..).trans ?_))
  refine (Finset.sum_le_sum fun j w =>
    h.bound j ((Finset.mem_range.mp w).trans_le hi) x (h.expand_area hx (j+1))).trans ?_
  rw [le_div_iff₀ (by norm_num),mul_comm,Finset.mul_sum,← Finset.sum_range_sub r i]
  exact Finset.sum_le_sum fun j _ => h.fast j

theorem complex_self_map (h : Posts r d B Δ) {z : ℂ} (hz : ‖z‖ ≤ r 0) :
    MapsTo (updateBet B Δ z) (area r B 1 0) (area r B 1 0) := by
  intro x hx i _ hi
  exact (complex_box h hx z i hi).trans (by linarith only [hz,h.mono (Nat.zero_le i)])

/-- The contraction estimate applies to arbitrary initial data
in the closed box, including shifts on the boundary. -/
theorem complex_error (h : Posts r d B Δ) {z : ℂ} (hz : ‖z‖ ≤ r 0)
    {x y : Bet k} (hx : x ∈ area r B 1 0) (hy : y ∈ area r B 1 0)
    (ey : IsFixedPt (updateBet B Δ z) y) (n : ℕ) :
    (updateBet B Δ z)^[n] x ∈ area r B 1 0 ∧
    ‖(updateBet B Δ z)^[n] x - y‖ ≤ (1/800:ℝ)^n * ‖x-y‖ := by
  refine ⟨(complex_self_map h hz).iterate n hx,?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have p := (complex_contract h z).dist_le_mul _ ((complex_self_map h hz).iterate n hx) _ hy
    rw [ey.eq,dist_eq_norm,dist_eq_norm] at p
    push_cast at p
    rw [iterate_succ_apply',pow_succ',mul_assoc]
    exact p.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- How a change of the prescribed value propagates. No estimate
on an inverse derivative of a bare coupling is needed. -/
theorem complex_stability (h : Posts r d B Δ) {x y : Bet k}
    (hx : x ∈ area r B 1 0) (hy : y ∈ area r B 1 0)
    {z w : ℂ} (ex : IsFixedPt (updateBet B Δ z) x)
    (ey : IsFixedPt (updateBet B Δ w) y) :
    ‖x-y‖ ≤ 800/799 * ‖z-w‖ ∧
    ∀ i : Fin (k+1), ‖x i-y i-(z-w)‖ ≤ ‖z-w‖/799 ∧
      798/799 * ‖z-w‖ ≤ ‖x i-y i‖ := by
  have a (i : Fin (k+1)) : ‖x i-y i-(z-w)‖ ≤ ‖x-y‖/800 := by
    have e : x i - y i - (z - w) = ∑ j ∈ Finset.range i.val, (Δ j x - Δ j y) := by
      conv_lhs => lhs; lhs; rw [← ex.eq]
      conv_lhs => lhs; rhs; rw [← ey.eq]
      unfold updateBet
      rw [Finset.sum_sub_distrib]
      ring
    rw [e]
    exact complex_remainder h hx hy i (Nat.le_of_lt_succ i.prop)
  have b : ‖x-y‖ ≤ ‖x-y‖/800 + ‖z-w‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Pi.sub_apply]
    exact (norm_le_norm_sub_add _ (z-w)).trans (add_le_add (a i) le_rfl)
  have c : ‖x-y‖ ≤ 800/799 * ‖z-w‖ := by linarith only [b]
  refine ⟨c,fun i => ?_⟩
  have e := norm_sub_norm_le (z-w) (x i-y i)
  rw [norm_sub_rev (z-w) (x i-y i)] at e
  constructor <;> linarith only [a i,c,e]

theorem trials_compact (k : ℕ) (r B : ℕ → ℝ) :
    IsCompact (area (k:=k) r B 1 0) := by
  have e : area (k:=k) r B 1 0 =
      Set.pi Set.univ (fun i : Fin (k+1) => closedBall (B i:ℂ) (1*r i)) := by
    ext z
    simp only [Set.mem_pi,mem_univ,forall_const]
    constructor
    · intro hz i
      apply mem_closedBall_iff_norm.mpr
      rw [← Bet.read_val z i]
      exact hz i (Nat.zero_le i.val) (Nat.le_of_lt_succ i.prop)
    intro hz i _ hi
    rw [Bet.read_of_le _ hi]
    exact mem_closedBall_iff_norm.mp (hz _)
  rw [e]
  exact isCompact_univ_pi fun i => isCompact_closedBall _ _

theorem fixed_on_closed_disk (h : Posts r d B Δ) {z : ℂ} (hz : ‖z‖ ≤ r 0) :
    ∃ x ∈ area r B 1 0, IsFixedPt (updateBet B Δ z) x ∧
      (∀ y ∈ area r B 1 0, IsFixedPt (updateBet B Δ z) y → y=x) ∧
      (z.im=0 → x.Real) := by
  let c : Bet k := fun i => (B i:ℂ)
  have hc : c ∈ area r B 1 0 := by
    intro i _ hi
    rw [Bet.read_of_le c hi]
    simp [c,(h.pos i).le]
  have m := complex_self_map h hz
  have l : ContractingWith (1/800 : ℝ≥0)
      (m.restrict (updateBet B Δ z) (area r B 1 0) (area r B 1 0)) :=
    ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y =>
      (complex_contract h z).dist_le_mul _ x.prop _ y.prop⟩
  obtain ⟨x,hx,e,t,_⟩ := l.exists_fixedPoint' (trials_compact k r B).isClosed.isComplete
    m hc (edist_ne_top _ _)
  refine ⟨x,hx,e,fun y hy f => ?_,fun a i hi => ?_⟩
  · have b := (complex_stability h hy hx f e).1
    simpa [sub_eq_zero] using b
  have v : ∀ n : ℕ, ((updateBet B Δ z)^[n] c).Real := by
    intro n
    induction n with
    | zero => exact fun _ _ => Complex.ofReal_im _
    | succ n ih =>
      intro u hu
      rw [iterate_succ_apply',Bet.read_of_le _ hu]
      unfold updateBet
      simp only [add_im,im_sum,zero_add,a,ofReal_im,add_zero]
      exact Finset.sum_eq_zero fun j hj =>
        h.real j ((Finset.mem_range.mp hj).trans_le hu) _ (h.expand_area (m.iterate n hc) _)
          fun s _ p => ih s p
  let j : Fin (k+1) := ⟨i,by omega⟩
  rw [Bet.read_of_le _ hi]
  refine tendsto_nhds_unique (((Complex.continuous_im.comp (continuous_apply j)).tendsto x).comp t)
    (tendsto_const_nhds.congr fun n => ?_)
  have this := v n i hi
  rw [Bet.read_of_le _ hi] at this
  exact this.symm

/-- The solution extends continuously to the closed disk of radius r 0.
Its real restriction stays real. -/
theorem complex_tuning (h : Posts r d B Δ) :
    ∃ g : ℂ → Bet k, DifferentiableOn ℂ g (ball 0 (r 0)) ∧
      LipschitzOnWith (800/799:ℝ≥0) g (closedBall 0 (r 0)) ∧
      ∀ z ∈ closedBall (0:ℂ) (r 0), g z ∈ area r B 1 0 ∧
        IsFixedPt (updateBet B Δ z) (g z) ∧
        (∀ y ∈ area r B 1 0, IsFixedPt (updateBet B Δ z) y → y=g z) ∧
        (z.im=0 → (g z).Real) := by
  classical
  have one (z : ℂ) : ∃ x ∈ area r B 1 0, z ∈ closedBall (0:ℂ) (r 0) →
      IsFixedPt (updateBet B Δ z) x ∧
      (∀ y ∈ area r B 1 0, IsFixedPt (updateBet B Δ z) y → y=x) ∧
      (z.im=0 → x.Real) := by
    by_cases u : z ∈ closedBall (0:ℂ) (r 0)
    · obtain ⟨x,p,e⟩ := fixed_on_closed_disk h (mem_closedBall_zero_iff.mp u)
      exact ⟨x,p,fun _ => e⟩
    obtain ⟨x,p,_⟩ := fixed_on_closed_disk h (show ‖(0:ℂ)‖ ≤ r 0 by simpa using (h.pos 0).le)
    exact ⟨x,p,fun a => (u a).elim⟩
  choose g hg u using one
  refine ⟨g,?_,?_,fun z hz => ⟨hg z,u z hz⟩⟩
  · have m (z) (hz : z ∈ ball (0:ℂ) (r 0)) :=
      complex_self_map h (mem_ball_zero_iff.mp hz).le
    have b := trials_compact k r B
    obtain ⟨f,hd,a⟩ := fix_holo (F:=updateBet B Δ)
      (by norm_num : (1/800:ℝ≥0) < 1) (hg 0) m (fun z _ => complex_contract h z)
      isOpen_ball b.isClosed b.isBounded (by
        intro p hp dp
        unfold updateBet
        refine differentiableOn_pi.mpr fun i =>
          DifferentiableOn.add ((differentiableOn_const _).add differentiableOn_id)
            (DifferentiableOn.fun_sum fun j hj => ?_)
        exact h.holo _ isOpen_ball j ((Finset.mem_range.mp hj).trans_le
          (Nat.le_of_lt_succ i.prop)) p (fun _ hz => h.expand_area (hp hz) _) dp)
    exact hd.congr fun z hz => (a z hz).2.2.1 _ (hg z) (u z (ball_subset_closedBall hz)).1
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  push_cast
  rw [dist_eq_norm,dist_eq_norm]
  exact (complex_stability h (hg z) (hg w) (u z hz).1 (u w hw).1).1

/-- Each coordinate as a function of the prescribed shift has derivative
within 1/799 of 1 throughout the open disk. -/
theorem tuning_derivative (h : Posts r d B Δ) {g : ℂ → Bet k}
    (hd : DifferentiableOn ℂ g (ball 0 (r 0)))
    (p : ∀ z ∈ ball (0:ℂ) (r 0), g z ∈ area r B 1 0 ∧
      IsFixedPt (updateBet B Δ z) (g z)) (i : Fin (k+1)) {z : ℂ}
    (hz : z ∈ ball (0:ℂ) (r 0)) :
    ‖deriv (fun w => g w i) z - 1‖ ≤ 1/799 := by
  have l : LipschitzOnWith (1/799:ℝ≥0) (fun w => g w i - w) (ball (0:ℂ) (r 0)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have a := ((complex_stability h (p x hx).1 (p y hy).1 (p x hx).2 (p y hy).2).2 i).1
    push_cast
    rw [dist_eq_norm,dist_eq_norm,show g x i-x-(g y i-y)=g x i-g y i-(x-y) by ring]
    exact a.trans_eq (by ring)
  have a := norm_deriv_le_of_lipschitzOn (isOpen_ball.mem_nhds hz) l
  have b := (differentiableOn_pi.mp hd i).differentiableAt (isOpen_ball.mem_nhds hz)
  rw [← (b.hasDerivAt.sub (hasDerivAt_id' z)).deriv]
  push_cast at a
  exact a

end Paper
end
