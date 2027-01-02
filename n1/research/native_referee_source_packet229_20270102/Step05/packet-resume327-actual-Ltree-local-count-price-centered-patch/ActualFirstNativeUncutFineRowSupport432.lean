import ActualFirstNativeUncutLtreeSupport432

/-! Literal positive Wilson row of the same original uncut active
matrix. Nonzero unit column must be one of actual four stored edges,
correct color, true physical distance at most one. Four terms bound. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFirstNativeUncutLtreeFineSupport432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (F:ActualAuxiliaryForestPaths (N*2).val)(κ:ℝ)
    (p:RegisteredFace (N*2).val×Fin 3)(j:↥(actualFirstNativeTreeActive432 N F))
    (hne:actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F (.inl p) j≠0):
    j.val.2=p.2 ∧ ∃a:List Step,a.length≤1 ∧ endSigned p.1.1 a=j.val.1.1:=by
  classical
  let x:=p.1.1
  let i:=orderedFaceAxis p.1.2 0
  let k:=orderedFaceAxis p.1.2 1
  let A:=actualFirstNativeTreeExtend432 N F (Pi.single j 1)
  change A ((x,i),p.2)+A ((advance x i,k),p.2)-A ((advance x k,i),p.2)-A ((x,k),p.2)≠0 at hne
  have hz(q:Link (N*2).val×Fin 3)(hq:q≠j.val):A q=0:=
    (actualFirstNativeTreeExtendUnit432 N F j q).trans (if_neg hq)
  by_cases h0:((x,i),p.2)=j.val
  · exact ⟨(congrArg Prod.snd h0).symm,[],by simp,congrArg (fun q:Link (N*2).val×Fin 3=>q.1.1) h0⟩
  by_cases h1:((advance x i,k),p.2)=j.val
  · exact ⟨(congrArg Prod.snd h1).symm,[.inl i],by simp,congrArg (fun q:Link (N*2).val×Fin 3=>q.1.1) h1⟩
  by_cases h2:((advance x k,i),p.2)=j.val
  · exact ⟨(congrArg Prod.snd h2).symm,[.inl k],by simp,congrArg (fun q:Link (N*2).val×Fin 3=>q.1.1) h2⟩
  by_cases h3:((x,k),p.2)=j.val
  · exact ⟨(congrArg Prod.snd h3).symm,[],by simp,congrArg (fun q:Link (N*2).val×Fin 3=>q.1.1) h3⟩
  rw [hz _ h0,hz _ h1,hz _ h2,hz _ h3] at hne
  exact (hne (by ring)).elim

theorem actualFirstNativeUncutLtreeFinePrice432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (F:ActualAuxiliaryForestPaths (N*2).val)(κ:ℝ)
    (p:RegisteredFace (N*2).val×Fin 3)(j:↥(actualFirstNativeTreeActive432 N F)):
    |actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F (.inl p) j|≤4:=by
  classical
  let x:=p.1.1
  let i:=orderedFaceAxis p.1.2 0
  let k:=orderedFaceAxis p.1.2 1
  let A:=actualFirstNativeTreeExtend432 N F (Pi.single j 1)
  have hb(q:Link (N*2).val×Fin 3):|A q|≤1:=by
    change |actualFirstNativeTreeExtend432 N F (Pi.single j 1) q|≤1
    rw [actualFirstNativeTreeExtendUnit432]
    split_ifs <;> norm_num
  change |A ((x,i),p.2)+A ((advance x i,k),p.2)-A ((advance x k,i),p.2)-A ((x,k),p.2)|≤4
  refine (abs_sub _ _).trans ?_
  have h1:=abs_sub (A ((x,i),p.2)+A ((advance x i,k),p.2)) (A ((advance x k,i),p.2))
  have h2:=abs_add_le (A ((x,i),p.2)) (A ((advance x i,k),p.2))
  linarith [hb ((x,i),p.2),hb ((advance x i,k),p.2),hb ((advance x k,i),p.2),hb ((x,k),p.2)]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeUncutLtreeFineSupport432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeUncutLtreeFinePrice432
