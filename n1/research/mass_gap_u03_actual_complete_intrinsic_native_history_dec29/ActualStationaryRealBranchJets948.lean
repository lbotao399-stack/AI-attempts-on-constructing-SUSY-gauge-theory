import XuGap.ActualStationaryRealBranchSmooth948

/-! Exact first and second real derivatives of the same stationary
holomorphic root, with Taylor v2=1/2 v''; no extra derivative
existence premise after true real-coordinate restriction. -/
noncomputable section
namespace XuGap.ActualStationaryRealBranchJets948
open Set Topology
open XuGap.ActualStationaryRealBranchSmooth948
variable {V E:Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def realBranch (root:ℂ→V) (realSlice:V→L[ℝ]E) (t:ℝ):E:=realSlice (root (t:ℂ))

theorem actual_real_branch_jets (root:ℂ→V) (S:Set ℂ) (hs:IsOpen S)
    (hr:DifferentiableOn ℂ root S) (realSlice:V→L[ℝ]E)
    (r:ℝ) (hR:0<r) (hS:∀ t∈Ioo (-r) r,(t:ℂ)∈S):
    let f:=realBranch root realSlice
    (∀ t∈Ioo (-r) r,HasDerivAt f (deriv f t) t) ∧
    HasDerivAt (deriv f) ((2:ℝ) • ((1/2:ℝ) • deriv (deriv f) 0)) 0 := by
  let f:=realBranch root realSlice
  have hSmooth : ContDiffOn ℝ 2 f (Ioo (-r) r) := by
    intro t ht
    exact (actual_real_branch_C2 root S hs hr realSlice t (hS t ht)).contDiffWithinAt
  have hOpen : IsOpen (Ioo (-r) r):=isOpen_Ioo
  have hS' : ContDiffOn ℝ ((1:WithTop ℕ∞)+1) f (Ioo (-r) r) := by
    norm_num
    exact hSmooth
  obtain ⟨hDiff,_,hDeriv⟩:=(contDiffOn_succ_iff_deriv_of_isOpen hOpen).mp hS'
  have h0 : (0:ℝ)∈Ioo (-r) r:=⟨by linarith,hR⟩
  have hd0: DifferentiableAt ℝ (deriv f) 0:=
    (hDeriv.differentiableOn (by norm_num) 0 h0).differentiableAt (hOpen.mem_nhds h0)
  refine ⟨fun t ht=>(hDiff t ht).differentiableAt (hOpen.mem_nhds ht) |>.hasDerivAt,?_⟩
  rw [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul]
  exact hd0.hasDerivAt

end XuGap.ActualStationaryRealBranchJets948
end

#print axioms XuGap.ActualStationaryRealBranchJets948.actual_real_branch_jets
