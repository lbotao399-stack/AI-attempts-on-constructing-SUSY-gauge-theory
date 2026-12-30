import PaperStep13DependentLocalReturn

/-! Conditional local data imply the actual physical fixed-point fit.
Unlike the earlier globally real discrepancy record, reality is
required only on the actual admissible box, as in #2119. -/
noncomputable section
open Set Metric
open scoped BigOperators
namespace Paper.Step13DependentLocalFit
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
variable {k:ℕ} {R:PreparedReturn k}
  [∀ s,NormedAddCommGroup (R.State s)] [∀ s,NormedSpace ℂ (R.State s)]
  [∀ s,Star (R.State s)]
  {c:Trial k} {r:Fin (k+1)→ℝ} {m:ℕ→ℂ} {d:ℕ→ℝ}

theorem tail_open (j:ℕ) (c:Trial k) (r:Fin (k+1)→ℝ):
    IsOpen (tailBox j c r):=by
  have he:tailBox j c r=⋂ t:{t:Fin (k+1)//j<t.val},
      {b:Trial k|‖b t.val-c t.val‖<3*r t.val}:=by ext b; simp [tailBox]
  rw [he]
  exact isOpen_iInter_of_finite fun _=>isOpen_lt (by fun_prop) continuous_const

theorem correction_line (S:LocalSource R c r m d) (j:Fin k) (b b':Trial k):
    DifferentiableOn ℂ (fun z=>discrepancy R m (ray b b' z) j.val)
      {z:ℂ|ray b b' z∈tailBox j.val c r}:=by
  have h:Differentiable ℂ (ray b b'):=by unfold ray; fun_prop
  exact (correction_tracks S j ((tail_open j.val c r).preimage h.continuous)
    (fun _ hz=>hz) (fun s _=>(differentiableOn_pi.mp h.differentiableOn) s)).2.1

theorem local_joint_fit (rho:ℕ→ℝ)
    (S:LocalSource R c (fun s=>rho s.val) m d) (δ:ℂ)
    (hr:∀ s,0<rho s) (hmono:∀ i j:ℕ,i ≤ j → rho i ≤ rho j)
    (hd:∀ j,0≤d j) (hδ:‖δ‖≤rho 0/8)
    (hstep:∀ s:Fin (k+1),∑ j∈Finset.range s.val,d j≤(rho s.val-rho 0)/4)
    (hsum:∀ s:Fin (k+1),∑ j∈Finset.range s.val,d j/rho (j+1)≤1/400) :
    ∃! b,b∈box c (fun s=>rho s.val) ∧ phi c δ (discrepancy R m) b=b := by
  have hDelta:∀ b∈box c (fun s=>rho s.val),∀ j<k,‖discrepancy R m b j‖≤d j:=by
    intro b hb j hj
    apply (correction_point S ⟨j,hj⟩ b ?_).1
    intro s _
    exact (hb s).trans_lt (by linarith [hr s.val])
  have hLip:∀ b∈box c (fun s=>rho s.val),∀ b'∈box c (fun s=>rho s.val),
      ∀ j<k,‖discrepancy R m b j-discrepancy R m b' j‖≤
        (d j/rho (j+1))*‖b-b'‖:=by
    intro b hb b' hb' j hj
    apply actual_cauchy_tail j c (fun s=>rho s.val) b' b hb' hb
      (fun v=>discrepancy R m v j) (d j) (rho (j+1)) (hd j) (hr _) (fun s hs=>hmono _ _ hs)
    · intro v hv
      exact (correction_point S ⟨j,hj⟩ v hv).1
    · intro t ht hbb
      have hsub:closedBall (t:ℂ) (rho (j+1)/‖b-b'‖)⊆
          {z:ℂ|ray b' b z∈tailBox j c (fun s=>rho s.val)}:=by
        intro z hz s hs
        have hn:0<‖b-b'‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hbb)
        have hφ:‖z-(t:ℂ)‖*‖b-b'‖≤rho (j+1):=
          (le_div_iff₀ hn).mp (by simpa [mem_closedBall,dist_eq_norm] using hz)
        have he:(t:ℂ)+(z-(t:ℂ))=z:=by ring
        rw [←he]
        exact ray_tail_inside c (fun s=>rho s.val) b' b hb' hb t ht _ _
          s hφ (hmono _ _ hs) (hr _)
      have hdiff: DifferentiableOn ℂ (fun z=>discrepancy R m (ray b' b z) j)
          (closedBall (t:ℂ) (rho (j+1)/‖b-b'‖)):=
        (correction_line S ⟨j,hj⟩ b' b).mono hsub
      exact ⟨hdiff.mono ball_subset_closedBall,hdiff.continuousOn.mono closure_ball_subset_closedBall⟩
  exact fixed_fit c (fun s=>rho s.val) δ (discrepancy R m) (fun s=>(hr _).le)
    (phi_self c (fun s=>rho s.val) δ (discrepancy R m) d hδ
      (fun s=>hmono _ _ (Nat.zero_le _)) hDelta hstep)
    (phi_lip c (fun s=>rho s.val) δ (discrepancy R m)
      (fun j=>d j/rho (j+1)) hsum hLip)

end Paper.Step13DependentLocalFit
#print axioms Paper.Step13DependentLocalFit.correction_line
#print axioms Paper.Step13DependentLocalFit.local_joint_fit
