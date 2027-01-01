import B7ActualOldOriginalPFixedGaugeLaw432

/-! One common interior spanning tree of the actual n^4 raw torus,
rooted at the top corner and never using a wrap link. Both original
A and magnetic P use the same tree gauge read, with their genuine
separate endpoint rules on non-tree edges. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap
open scoped BigOperators
variable {n:ℕ}[NeZero n]

local instance (x:Site n)(μ:Fin 4):Decidable ((coord x μ).val+1<n):=inferInstance

def interiorTreeDirs (x:Site n):Finset (Fin 4):=Finset.univ.filter fun μ=>(coord x μ).val+1<n

def interiorTreeRank (x:Site n):ℕ:=∑ μ : Fin 4, (n - 1 - (coord x μ).val)

def interiorTreeDir (x:Site n)(h:(interiorTreeDirs x).Nonempty):Fin 4:=(interiorTreeDirs x).min' h

def interiorTree (e:Link n):Prop:=∃h:(interiorTreeDirs e.1).Nonempty,interiorTreeDir e.1 h=e.2

theorem interiorTreeDir_nonwrap (x:Site n)(h:(interiorTreeDirs x).Nonempty):
    (coord x (interiorTreeDir x h)).val+1<n:=by
  have hm:=Finset.min'_mem (interiorTreeDirs x) h
  simpa [interiorTreeDir,interiorTreeDirs] using hm

theorem interiorTree_nonwrap (e:Link n)(h:interiorTree e):(coord e.1 e.2).val+1<n:=by
  obtain ⟨hp,he⟩:=h
  rw [←he];exact interiorTreeDir_nonwrap _ hp

theorem interiorTree_coord_other (x:Site n)(μ ν:Fin 4)(h:μ≠ν):coord (advance x μ) ν=coord x ν:=by
  fin_cases μ <;> fin_cases ν <;> simp_all [advance,coord]

theorem interiorTree_rank_step (e:Link n)(he:interiorTree e):interiorTreeRank (advance e.1 e.2)+1=interiorTreeRank e.1:=by
  have hn:=interiorTree_nonwrap e he
  have hn1:1<n:=by omega
  have hc:=advance_coord_val_nonwrap e.1 e.2 hn1 hn
  classical
  unfold interiorTreeRank
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ e.2),←Finset.add_sum_erase _ _ (Finset.mem_univ e.2),hc]
  have hrest:(∑ μ ∈ Finset.univ.erase e.2, (n - 1 - (coord (advance e.1 e.2) μ).val))=
      ∑ μ ∈ Finset.univ.erase e.2, (n - 1 - (coord e.1 μ).val):=by
    apply Finset.sum_congr rfl;intro μ hm
    rw [interiorTree_coord_other _ _ _ (Finset.ne_of_mem_erase hm).symm]
  rw [hrest]
  omega

theorem interiorTree_empty_rank (x:Site n)(h : ¬ (interiorTreeDirs x).Nonempty):interiorTreeRank x=0:=by
  unfold interiorTreeRank
  apply Finset.sum_eq_zero;intro μ _
  have hh:¬(coord x μ).val+1<n:=by
    intro hg;exact h ⟨μ,by simp [interiorTreeDirs,hg]⟩
  have hl: (coord x μ).val<n:=(coord x μ).isLt
  omega

theorem interiorTree_rank_positive (x:Site n)(h:(interiorTreeDirs x).Nonempty):0 < interiorTreeRank x:=by
  have hh:=interiorTreeDir_nonwrap x h
  have hs:n-1-(coord x (interiorTreeDir x h)).val ≤ interiorTreeRank x:=
    by unfold interiorTreeRank; exact Finset.single_le_sum (f:=fun μ:Fin 4=>n-1-(coord x μ).val) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _)
  omega

def interiorGaugeFuel (U:Config n):ℕ→Site n→SU2
  | 0, _ =>1
  | k+1, x =>if h:(interiorTreeDirs x).Nonempty then
      interiorGaugeFuel U k (advance x (interiorTreeDir x h))*(U (x,interiorTreeDir x h))⁻¹
    else 1

def interiorGauge (U:Config n)(x:Site n):SU2:=interiorGaugeFuel U (interiorTreeRank x) x

theorem interiorGauge_tree_step (U:Config n)(e:Link n)(he:interiorTree e):
    interiorGauge U e.1=interiorGauge U (advance e.1 e.2)*(U e)⁻¹:=by
  obtain ⟨hp,hdir⟩:=he
  have hlen:=interiorTree_rank_step e ⟨hp,hdir⟩
  unfold interiorGauge
  rw [←hlen,interiorGaugeFuel,dif_pos hp,hdir]

theorem interiorGauge_at_root (U:Config n)(x:Site n)(h : ¬ (interiorTreeDirs x).Nonempty):interiorGauge U x=1:=by
  simp [interiorGauge,interiorTree_empty_rank x h,interiorGaugeFuel]

theorem actual_A_interior_tree_fixed (U:Config n)(e:Link n)(he:interiorTree e):
    rawGaugeMove (interiorGauge U) U e=1:=by
  rw [rawGaugeMove,interiorGauge_tree_step U e he];simp [mul_assoc]

theorem actual_P_interior_tree_fixed (U:Config n)(e:Link n)(he:interiorTree e):
    rawMagneticGaugeMove (interiorGauge U) U e=1:=by
  rw [actual_P_gaugeMove_eq_A_nonwrap _ _ _ (by have:=interiorTree_nonwrap e he;omega)]
  exact actual_A_interior_tree_fixed U e he
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.interiorTree_rank_step
#print axioms B7ActualOldOriginalObsGauge.actual_A_interior_tree_fixed
#print axioms B7ActualOldOriginalObsGauge.actual_P_interior_tree_fixed
