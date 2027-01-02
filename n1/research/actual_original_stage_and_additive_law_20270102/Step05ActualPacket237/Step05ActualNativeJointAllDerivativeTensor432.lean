import Step05ActualNativeJointAllBasis432

/-! Actual normalized multivariable derivative on the literal original
joint field is reconstructed from every numbered physical basis slot.
No symmetrization or distinct-label assumption is needed (the
ordered multilinear tensor already reconstructs its diagonal). -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators ContDiff Topology
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "X"=>RawTopActualJointAllInput432 N M
local notation "S"=>RawTopNativeJointAllSlot432 N M

def rawTopNativeJointAllDerivativeTensor432 (f:X→ℝ)(k:ℕ)(q:Fin k→S):ℝ:=
  (iteratedFDeriv ℝ k f 0 (fun t=>rawTopNativeJointAllBasis432 N M (q t)))/(k.factorial:ℝ)

theorem rawTopNativeJointAllDerivativeTensorPoint432(f:X→ℝ)(k:ℕ)(B:ℝ)(hB:0≤B)
    (h:‖iteratedFDeriv ℝ k f 0‖≤B)(q:Fin k→S):
    |rawTopNativeJointAllDerivativeTensor432 N M f k q|≤B/(k.factorial:ℝ):=by
  unfold rawTopNativeJointAllDerivativeTensor432
  rw [abs_div,abs_of_nonneg (by positivity:(0:ℝ)≤k.factorial)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [←Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ k f 0).le_opNorm _).trans ?_
  have hp:(∏t:Fin k,‖rawTopNativeJointAllBasis432 N M (q t)‖)≤1:=by
    calc
      _≤∏t:Fin k,(1:ℝ):=Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun t _=>rawTopNativeJointAllBasisNorm432 N M (q t))
      _=1:=by simp
  exact (mul_le_of_le_one_right (norm_nonneg _) hp).trans h

theorem rawTopNativeJointAllDerivativeTensorDiagonal432(f:X→ℝ)(k:ℕ)(p:X):
    (iteratedFDeriv ℝ k f 0 (fun _=>p))/(k.factorial:ℝ)=
    ∑q:Fin k→S,rawTopNativeJointAllDerivativeTensor432 N M f k q*
      ∏t:Fin k,rawTopNativeJointAllRead432 N M p (q t):=by
  classical
  let T:MultilinearMap ℝ (fun _:Fin k=>X) ℝ:=(iteratedFDeriv ℝ k f 0).toMultilinearMap
  have h:=T.map_sum (fun (_:Fin k)(i:S)=>rawTopNativeJointAllRead432 N M p i • rawTopNativeJointAllBasis432 N M i)
  have hL:T (fun _=>∑i:S,rawTopNativeJointAllRead432 N M p i • rawTopNativeJointAllBasis432 N M i)=T (fun _=>p):=by
    rw [rawTopNativeJointAllBasisExpand432]
  rw [hL] at h
  change T (fun _=>p)/(k.factorial:ℝ)=_
  rw [h,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q _
  rw [T.map_smul_univ]
  rw [smul_eq_mul]
  change (∏i:Fin k,rawTopNativeJointAllRead432 N M p (q i))*T (fun i=>rawTopNativeJointAllBasis432 N M (q i))/(k.factorial:ℝ)=
    (T (fun i=>rawTopNativeJointAllBasis432 N M (q i))/(k.factorial:ℝ))*∏i:Fin k,rawTopNativeJointAllRead432 N M p (q i)
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointAllDerivativeTensorPoint432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointAllDerivativeTensorDiagonal432
