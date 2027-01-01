import B7ActualOldOriginalAPRetainedPairInterior432

/-! The common actual interior tree section removes all local gauge
freedom (ordinary A and deck P), leaving only one global site value.
In particular raw local sign-flip orbit obstruction does not act within
this common section. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap
open scoped BigOperators
variable {n:ℕ}[NeZero n]

def interiorRoot (n:ℕ)[NeZero n]:Site n:=let x:Fin n:=⟨n-1,by have:=NeZero.ne n;omega⟩; (x,x,x,x)

theorem interiorRoot_rank_zero (x:Site n)(h:interiorTreeRank x=0):x=interiorRoot n:=by
  have hv (μ:Fin 4):(coord x μ).val=n-1:=by
    have hh:n-1-(coord x μ).val ≤ interiorTreeRank x:=by
      unfold interiorTreeRank
      exact Finset.single_le_sum (f:=fun ν:Fin 4=>n-1-(coord x ν).val) (fun _ _=>Nat.zero_le _) (Finset.mem_univ μ)
    have hl:(coord x μ).val<n:=(coord x μ).isLt
    omega
  rcases x with ⟨x0,x1,x2,x3⟩
  apply Prod.ext
  · exact Fin.ext (hv 0)
  apply Prod.ext
  · exact Fin.ext (hv 1)
  apply Prod.ext
  · exact Fin.ext (hv 2)
  · exact Fin.ext (hv 3)

theorem interiorTree_edge_at_nonroot (x:Site n)(h:x≠interiorRoot n):∃μ:Fin 4,interiorTree (x,μ):=by
  have hp:(interiorTreeDirs x).Nonempty:=by
    by_contra hn
    exact h (interiorRoot_rank_zero x (interiorTree_empty_rank x hn))
  exact ⟨interiorTreeDir x hp,⟨hp,rfl⟩⟩

theorem interiorTree_endpoint_const (s:Site n→SU2)
    (h:∀e:Link n,interiorTree e→s e.1=s (advance e.1 e.2)):
    ∀x,s x=s (interiorRoot n):=by
  have aux:∀k:ℕ,∀x:Site n,interiorTreeRank x=k→s x=s (interiorRoot n):=by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih=>
      intro x hx
      by_cases he:x=interiorRoot n
      · rw [he]
      · obtain ⟨μ,hμ⟩:=interiorTree_edge_at_nonroot x he
        have hk:=interiorTree_rank_step (x,μ) hμ
        change interiorTreeRank (advance x μ)+1=interiorTreeRank x at hk
        have hh : interiorTreeRank (advance x μ)+1=k:=hk.trans hx
        have hlt:interiorTreeRank (advance x μ)<k:=by rw [←hh];exact Nat.lt_succ_self _
        exact (h _ hμ).trans (ih _ hlt _ rfl)
  intro x;exact aux _ x rfl

theorem actual_A_interior_residual_global (s:Site n→SU2)(U:Config n)
    (hU:∀e:Link n,interiorTree e→U e=1)(hV:∀e:Link n,interiorTree e→ rawGaugeMove s U e=1):
    ∀x,s x=s (interiorRoot n):=by
  apply interiorTree_endpoint_const s
  intro e he
  have hh:=hV e he
  unfold rawGaugeMove at hh
  rw [hU e he,mul_one] at hh
  exact mul_inv_eq_one.mp hh

theorem actual_P_interior_residual_global (s:Site n→SU2)(U:Config n)
    (hU:∀e:Link n,interiorTree e→U e=1)(hV:∀e:Link n,interiorTree e→ rawMagneticGaugeMove s U e=1):
    ∀x,s x=s (interiorRoot n):=by
  apply actual_A_interior_residual_global s U hU
  intro e he
  have hh:=hV e he
  rw [actual_P_gaugeMove_eq_A_nonwrap _ _ _ (by have:=interiorTree_nonwrap e he;omega)] at hh
  exact hh
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_interior_residual_global
#print axioms B7ActualOldOriginalObsGauge.actual_P_interior_residual_global
