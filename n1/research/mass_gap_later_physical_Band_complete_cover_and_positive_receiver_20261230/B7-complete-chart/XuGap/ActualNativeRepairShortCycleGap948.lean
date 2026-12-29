import XuGap.ActualNativeRepairCoverChart948

/-! A true short complete native chart cannot exhaust any nonzero
bounded displacement cycle of the original repair instruction law.
This supplies the unobserved gap for the exact cyclic deletion
marginal, not a new random independence hypothesis. -/
namespace XuGap.ActualNativeRepairShortCycleGap948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualNativeRepairOwnerPathWinding948
open XuGap.ActualNativeRepairShortChart948
open XuGap.ActualNativeRepairCoverChart948
variable {n:ℕ}
noncomputable section

theorem CoverChart.bounded_step {b R:ℕ}{C:Finset (Site n)}{x:OwnerSite b C}
    (T:CoverChart b R C x)(E:ℤ)(hshort:2*(R:ℤ)+E<(n:ℤ))
    (u v:OwnerSite b C)(e:Index)(he:torusShift n u.val e=v.val)
    (hb:∀ i,|e i|≤E):
    T.lift u+e=T.lift v:=by
  have h:torusShift n x.val (T.lift u+e)=torusShift n x.val (T.lift v):=by
    rw [←torusShift_add,T.endpoint,he,T.endpoint]
  apply sup_lift_unique x.val _ _ ((R:ℤ)+E) (R:ℤ) h
  · intro i
    change |T.lift u i+e i|≤(R:ℤ)+E
    exact (abs_add_le _ _).trans (add_le_add (T.bound u i).le (hb i))
  · intro i; exact (T.bound v i).le
  · omega

theorem actual_short_chart_cycle_zero {b R:ℕ}{C:Finset (Site n)}{x:OwnerSite b C}
    (T:CoverChart b R C x)(E:ℤ)(hshort:2*(R:ℤ)+E<(n:ℤ))
    (m:ℕ)(hm:0 < m)(u:ℕ→OwnerSite b C)(e:Index)(hb:∀ i,|e i|≤E)
    (hstep:∀ j < m,torusShift n (u j).val e=(u (j+1)).val)(hcycle:u m=u 0):
    e=0:=by
  have hsum:∀ j ≤ m,∀ i,T.lift (u j) i=T.lift (u 0) i+(j:ℤ)*e i:=by
    intro j
    induction j with
    | zero=>intro _ i; simp
    | succ j ih=>
      intro hj i
      have h:=congrFun (CoverChart.bounded_step T E hshort (u j) (u (j+1)) e (hstep j (by omega)) hb) i
      change T.lift (u j) i+e i=T.lift (u (j+1)) i at h
      rw [ih (by omega) i] at h
      change T.lift (u (j+1)) i=T.lift (u 0) i+((j+1:ℕ):ℤ)*e i
      rw [←h]; push_cast; ring
  funext i
  have hh:=hsum m le_rfl i
  rw [hcycle] at hh
  have h0:(m:ℤ)*e i=0:=by linarith
  have hM:(m:ℤ)≠0:=by omega
  exact (mul_eq_zero.mp h0).resolve_left hM

theorem actual_cycle_unused_site {b R:ℕ}{C:Finset (Site n)}{x:OwnerSite b C}
    (T:CoverChart b R C x)(E:ℤ)(hshort:2*(R:ℤ)+E<(n:ℤ))
    (m:ℕ)(hm:0 < m)(w:ℕ→Site n)(e:Index)(he:e≠0)(hb:∀ i,|e i|≤E)
    (hstep:∀ j < m,torusShift n (w j) e=w (j+1))(hcycle:w m=w 0):
    ∃ j < m,w j∉XuGap.ActualNativeRepairProjectedPadding948.padded b C:=by
  classical
  by_contra! h
  have hmem:∀ j ≤ m,w j∈XuGap.ActualNativeRepairProjectedPadding948.padded b C:=by
    intro j hj
    by_cases hj':j=m
    · subst j; rw [hcycle]; exact h 0 hm
    · exact h j (by omega)
  let u:ℕ→OwnerSite b C:=fun j=>if hJ : j ≤ m then ⟨w j,hmem j hJ⟩ else x
  have hu:∀ j ≤ m,(u j).val=w j:=by intro j hj; simp [u,hj]
  have hU:∀ j < m,torusShift n (u j).val e=(u (j+1)).val:=by
    intro j hj
    rw [hu j (by omega),hu (j+1) (by omega)]
    exact hstep j hj
  have hC:u m=u 0:=by
    apply Subtype.ext
    rw [hu m le_rfl,hu 0 (by omega),hcycle]
  exact he (actual_short_chart_cycle_zero T E hshort m hm u e hb hU hC)

end
end XuGap.ActualNativeRepairShortCycleGap948

#print axioms XuGap.ActualNativeRepairShortCycleGap948.CoverChart.bounded_step
#print axioms XuGap.ActualNativeRepairShortCycleGap948.actual_short_chart_cycle_zero
#print axioms XuGap.ActualNativeRepairShortCycleGap948.actual_cycle_unused_site
