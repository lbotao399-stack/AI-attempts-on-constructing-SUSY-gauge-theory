import PaperStep13DependentLocalFit

/-! One real actual consecutive prepared integration. Reality of the
local correction is used only for j<k on the admitted box; no assumed
identity of off-domain extensions. -/
noncomputable section
open Set
open scoped BigOperators
namespace Paper.Step13DependentPhysicalFit
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit
variable {k:ℕ} {R:PreparedReturn k}
  [∀ s,NormedAddCommGroup (R.State s)] [∀ s,NormedSpace ℂ (R.State s)]
  [∀ s,Star (R.State s)]

theorem phi_real_on_box {rho:ℕ→ℝ} {c:Trial k} {m:ℕ→ℂ} {d:ℕ→ℝ}
    (S:LocalSource R c (fun s=>rho s.val) m d) (δ:ℂ)
    (hr:∀ s,0<rho s) (hδ:star δ=δ) (b:Trial k)
    (hb:b∈box c (fun s=>rho s.val)):
    phi c δ (discrepancy R m) (Paper.Step13ConjugateFit.conjugate b)=
      Paper.Step13ConjugateFit.conjugate (phi c δ (discrepancy R m) b):=by
  funext s
  have hc:star (c s)=c s:=congrFun S.realCenter s
  have hsum:(∑ j∈Finset.range s.val,discrepancy R m (Paper.Step13ConjugateFit.conjugate b) j)=
      ∑ j∈Finset.range s.val,star (discrepancy R m b j):=by
    apply Finset.sum_congr rfl
    intro j hj
    have hjk:j<k:=(Finset.mem_range.mp hj).trans_le (Nat.le_of_lt_succ s.isLt)
    apply (correction_point S ⟨j,hjk⟩ b ?_).2
    intro a _
    exact (hb a).trans_lt (by linarith [hr a.val])
  simp only [phi,Paper.Step13ConjugateFit.conjugate,star_add,star_sum,hc,hδ]
  rw [hsum]

theorem actual_local_physical_fit (rho:ℕ→ℝ) (m:ℕ→ℂ) (d:ℕ→ℝ) (x δ:ℂ)
    (S:LocalSource R (fun s=>centers x m s.val) (fun s=>rho s.val) m d)
    (hr:∀ s,0<rho s) (hmono:∀ i j:ℕ,i ≤ j → rho i ≤ rho j)
    (hd:∀ j,0≤d j) (hδ:‖δ‖≤rho 0/8) (hreal:star δ=δ)
    (hstep:∀ s:Fin (k+1),∑ j∈Finset.range s.val,d j≤(rho s.val-rho 0)/4)
    (hsum:∀ s:Fin (k+1),∑ j∈Finset.range s.val,d j/rho (j+1)≤1/400)
    (hmargin:∀ s:Fin (k+1),rho s.val<(centers x m s.val).re):
    ∃ b,b∈box (fun s=>centers x m s.val) (fun s=>rho s.val) ∧
      (∀ s,(b s).im=0 ∧ 0<(b s).re) ∧ b 0=x+δ ∧
      (∀ j:Fin k,(R.step j (b j.succ) (arrays R b j.succ)).1=b j.castSucc) := by
  obtain ⟨b,hb,hu⟩:=local_joint_fit rho S δ hr hmono hd hδ hstep hsum
  have hconjb:Paper.Step13ConjugateFit.conjugate b∈box (fun s=>centers x m s.val) (fun s=>rho s.val):=
    Paper.Step13ConjugateFit.conjugate_box _ _ _ S.realCenter hb.1
  have hconjfit:phi (fun s=>centers x m s.val) δ (discrepancy R m)
      (Paper.Step13ConjugateFit.conjugate b)=Paper.Step13ConjugateFit.conjugate b:=by
    rw [phi_real_on_box S δ hr hreal b hb.1,hb.2]
  have he:=hu (Paper.Step13ConjugateFit.conjugate b) ⟨hconjb,hconjfit⟩
  have hrealb:∀ s,(b s).im=0:=by
    intro s
    have hs:=congrArg Complex.im (congrFun he s)
    change -(b s).im=(b s).im at hs
    linarith
  have h0:b 0=x+δ:=by
    have h:=congrFun hb.2 0
    simpa [phi,centers] using h.symm
  exact ⟨b,hb.1,fun s=>⟨hrealb s,Paper.Step13ConjugateFit.positive_fit_level _ _ _ hb.1 s (hmargin s)⟩,
    h0,fun j=>actual_output_matches R x m δ b hb.2 j⟩

end Paper.Step13DependentPhysicalFit
#print axioms Paper.Step13DependentPhysicalFit.phi_real_on_box
#print axioms Paper.Step13DependentPhysicalFit.actual_local_physical_fit
