import XuGap.ActualU03FixedTrajectory948

/-! Original fitted coupling (6): no free bare-coordinate reselection.
Same fixed correction functions and centers for displaced targets. -/
noncomputable section
namespace XuGap.ActualU03TrajectoryResponse948
open scoped BigOperators
open XuGap.ActualU03FixedTrajectory948

theorem response {N:ℕ} (c:Trial N) (r:Fin (N+1)→ℝ) (Δ:Trial N→ℕ→ℂ)
    (δ δ':ℂ) (b b':Trial N) (hb:b∈box c r) (hb':b'∈box c r)
    (h:phi c δ Δ b=b) (h':phi c δ' Δ b'=b')
    (hLip:∀ u∈box c r,∀ v∈box c r,‖phi c δ Δ u-phi c δ Δ v‖≤(1/400:ℝ)*‖u-v‖) :
    ‖b'-b-(fun _=>δ'-δ)‖≤‖δ'-δ‖/399 := by
  have e : b'-b-(fun _=>δ'-δ)=phi c δ Δ b'-phi c δ Δ b := by
    funext s
    have hs:=congrFun h s
    have hs':=congrFun h' s
    simp only [Pi.sub_apply]
    rw [←hs,←hs']
    unfold phi
    abel
  have h1 : ‖b'-b-(fun _=>δ'-δ)‖≤(1/400:ℝ)*‖b'-b‖ := by rw [e]; exact hLip b' hb' b hb
  have h2 : ‖(fun _:Fin (N+1)=>δ'-δ)‖≤‖δ'-δ‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun _=>le_rfl)
  have h3 : ‖b'-b‖≤‖b'-b-(fun _=>δ'-δ)‖+‖δ'-δ‖ := by
    have t:=norm_add_le (b'-b-(fun _=>δ'-δ)) (fun _=>δ'-δ)
    rw [sub_add_cancel] at t
    linarith
  linarith

theorem actual_fit_initial {N:ℕ} (x:ℂ) (m:ℕ→ℂ) (δ:ℂ) (Δ:Trial N→ℕ→ℂ) (b:Trial N)
    (h:phi (fun s=>centers x m s.val) δ Δ b=b) : b 0=x+δ := by
  have e:=congrFun h 0
  simpa [phi,centers] using e.symm

theorem actual_adjacent {N:ℕ} (x:ℂ) (m:ℕ→ℂ) (δ:ℂ) (Δ:Trial N→ℕ→ℂ) (b:Trial N)
    (h:phi (fun s=>centers x m s.val) δ Δ b=b) (j:Fin N) :
    b j.castSucc=b j.succ+m j.val-Δ b j.val := by
  have e:=congrFun h j.castSucc
  have f:=congrFun h j.succ
  simp only [phi,centers,Fin.val_succ,Finset.sum_range_succ] at e f
  change x-(∑ l∈Finset.range j.val,m l)+δ+∑ l∈Finset.range j.val,Δ b l=b j.castSucc at e
  rw [←e,←f]
  abel

end XuGap.ActualU03TrajectoryResponse948
end
#print axioms XuGap.ActualU03TrajectoryResponse948.response
#print axioms XuGap.ActualU03TrajectoryResponse948.actual_fit_initial
#print axioms XuGap.ActualU03TrajectoryResponse948.actual_adjacent
