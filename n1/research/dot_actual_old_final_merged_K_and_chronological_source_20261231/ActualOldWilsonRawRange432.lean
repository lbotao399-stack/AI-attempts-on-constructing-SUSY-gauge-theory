import ActualOldRawBlockRange432

/-! Direct actual native old Wilson H/T locality. The elementary
shift uses the true raw stored positive link and spin seam;
its adjoint reads the true stored negative predecessor. Compose
existing literal wilsonLap/wilsonDiff/liftSpin and actual
finite power source, no locality of a collapsed overlap matrix. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldForwardStoredRead432(x:Site n)(μ:Fin 4):
    (x,μ)∈actualOldAllRouteReads x 1:=
  actualOldRouteReadMemAll432 x [(μ,true)] 1 (by simp) _ (by simp [actualOldRouteRead,actualOldStepRead])

theorem actualOldBackwardStoredRead432(x:Site n)(μ:Fin 4):
    (retreat x μ,μ)∈actualOldAllRouteReads x 1:=
  actualOldRouteReadMemAll432 x [(μ,false)] 1 (by simp) _
    (by simp [actualOldRouteRead,actualOldStepRead])

theorem actualOldShiftRange432(μ:Fin 4):
    ActualOldBlockRange432 (fun U:Config n=>shift U μ) 1 where
  local U V x y h:=by
    ext i j
    unfold actualOldSiteBlock shift
    rw [h _ (actualOldForwardStoredRead432 x μ)]
  zero U x y hn:=by
    have hy:y≠advance x μ:=fun e=>hn ⟨[(μ,true)],by simp,
      by simpa [actualOldRouteEnd432,move] using e.symm⟩
    ext i j
    simp [actualOldSiteBlock,shift,hy]

theorem actualOldShiftAdjRange432(μ:Fin 4):
    ActualOldBlockRange432 (fun U:Config n=>star (shift U μ)) 1 where
  local U V x y h:=by
    ext i j
    change star (shift U μ (y,j) (x,i))=star (shift V μ (y,j) (x,i))
    by_cases he:x=advance y μ
    · have hpre:y=retreat x μ:=by rw [he,retreat_advance]
      unfold shift
      rw [show U (y,μ)=V (y,μ) by rw [hpre]; exact h _ (actualOldBackwardStoredRead432 x μ)]
    · simp [shift,he]
  zero U x y hn:=by
    have he:x≠advance y μ:=by
      intro hx
      have hpre:retreat x μ=y:=by rw [hx,retreat_advance]
      exact hn ⟨[(μ,false)],by simp,by simpa [actualOldRouteEnd432,move] using hpre⟩
    ext i j
    change star (shift U μ (y,j) (x,i))=0
    simp [shift,he]

namespace ActualOldBlockRange432

theorem sum {T:Type}(s:Finset T)(A:T→Config n→Op n)(R:ℕ)
    (h:∀i∈s,ActualOldBlockRange432 (A i) R):
    ActualOldBlockRange432 (fun U=>∑i∈s,A i U) R:=by
  induction s using Finset.induction_on with
  | empty=>
    refine ⟨?_,?_⟩
    · intros; simp
    · intros; simp [actualOldSiteBlock]
  | @insert i s hi ih=>
    simpa only [Finset.sum_insert hi] using add
      (h i (Finset.mem_insert_self _ _)) (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))

end ActualOldBlockRange432
open ActualOldBlockRange432

theorem actualOldWilsonLapRange432(μ:Fin 4):
    ActualOldBlockRange432 (fun U:Config n=>wilsonLap U μ) 1:=by
  unfold wilsonLap
  simpa only [sub_eq_add_neg,←neg_smul] using
    add ((one (n:=n)).mono (by omega : 0≤1))
      ((add (actualOldShiftRange432 μ) (actualOldShiftAdjRange432 μ)).scale (-(1/2:ℂ)))

theorem actualOldWilsonDiffRange432(μ:Fin 4):
    ActualOldBlockRange432 (fun U:Config n=>wilsonDiff U μ) 1:=by
  unfold wilsonDiff
  simpa only [sub_eq_add_neg,neg_one_smul] using
    (add (actualOldShiftRange432 μ) ((actualOldShiftAdjRange432 μ).scale (-1))).scale (1/2)

theorem actualOldWilsonXRange432:
    ActualOldBlockRange432 (fun U:Config n=>wilsonX U) 1:=by
  have h:∀μ:Fin 4,ActualOldBlockRange432 (fun U:Config n=>
      wilsonLap U μ+liftSpin (gammaSpin μ)*wilsonDiff U μ) 1:=
    fun μ=>add (actualOldWilsonLapRange432 μ)
      (by simpa using mul (spin (n:=n) (gammaSpin μ)) (actualOldWilsonDiffRange432 μ))
  unfold wilsonX
  simpa only [neg_one_smul] using add
    (((one (n:=n)).scale (-1)).mono (by omega : 0≤1))
    (sum Finset.univ _ 1 (fun i _=>h i))

theorem actualOldWilsonHRange432:
    ActualOldBlockRange432 (fun U:Config n=>wilsonH U) 1:=by
  unfold wilsonH chir
  simpa using mul (spin (n:=n) gradingSpin) (actualOldWilsonXRange432 (n:=n))

theorem actualOldSlackRange432:
    ActualOldBlockRange432 (fun U:Config n=>slack (wilsonH U)) 2:=by
  unfold slack
  simpa only [sub_eq_add_neg,←neg_smul] using
    add ((one (n:=n)).mono (by omega : 0≤2))
      (((actualOldWilsonHRange432 (n:=n)).pow 2).scale (-(1/256:ℂ)))

end
end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldWilsonHRange432
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldSlackRange432
