import ActualFirstNativeSignedRawReach432
import ActualFirstNativeHtreePositiveUltra432

/-! Actual first uncut physical Ltree entries: true raw signed Q1 support,
not independent sparsity. For each nonzero noise row entry, the literal
active stored link of this exact column is reached from the same signed
hard root by a true path of fixed length. Fine rows are handled once
per positive physical face, not replicated across signed channels. -/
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
local instance (F:ActualAuxiliaryForestPaths (N*2).val):DecidableEq ↥(actualFirstNativeTreeActive432 N F):=Classical.decEq _

theorem actualFirstNativeTreeExtendUnit432(F:ActualAuxiliaryForestPaths (N*2).val)
    (j:↥(actualFirstNativeTreeActive432 N F))(q:Link (N*2).val×Fin 3):
    actualFirstNativeTreeExtend432 N F (Pi.single j 1) q=if q=j.val then 1 else 0:=by
  classical
  unfold actualFirstNativeTreeExtend432
  split_ifs with hq he he
  · subst q
    simp
  · have hne:(⟨q,hq⟩:↥(actualFirstNativeTreeActive432 N F))≠j:=fun hh=>he (congrArg Subtype.val hh)
    simp [Pi.single_apply] <;> exact hne
  · subst q
    exact (hq j.property).elim
  · rfl

theorem actualFirstNativeUncutLtreeNoiseSupport432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (F:ActualAuxiliaryForestPaths (N*2).val)(Ppatch:ℕ)(hPatch:∀h x i,|(S h).lift x i|≤(Ppatch:ℤ))
    (κ:ℝ)(h:ActualFirstSignedChannel432)(e:Link M.val)(c:Fin 3)
    (j:↥(actualFirstNativeTreeActive432 N F))
    (hne:actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F (.inr (h,e,c)) j≠0):
    j.val.2=c ∧ ∃a:List Step,a.length≤2*(4*Ppatch+8*Ppatch+2*L)+1 ∧
      endSigned (actualFirstNativeHardRoot432 N cutF cutN
        (actualOldNativeSignedPhysicalSite432 h (fineCenter L hL hNM e.1))) a=j.val.1.1:=by
  classical
  let D:=actualFirstSharedSiteBondRecord432 N M L J (S h) hL hNM e
  let A:=actualFirstNativeTreeExtend432 N F (Pi.single j 1)
  have hQ:actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S h A e c≠0:=by
    intro hz
    apply hne
    change _*(actualFirstNativeSignedCoarsePotential432 M h 0 (e,c)-actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S h A e c)=_
    rw [hz]
    unfold actualFirstNativeSignedCoarsePotential432
    split_ifs <;> simp
  obtain ⟨hRL,hPL⟩:=actualFirstNativeProtectedLiftLength432 N D Ppatch (hPatch h)
  obtain ⟨q,hq,hqn⟩:=actualFirstNativeSignedQ1NonzeroRead432 N M L J hL hNM cutF cutN S h e c A (8*Ppatch) hPL hQ
  have hEq:(q,c)=j.val:=by
    by_contra hh
    apply hqn
    exact (actualFirstNativeTreeExtendUnit432 N F j (q,c)).trans (if_neg hh)
  have hc:c=j.val.2:=congrArg Prod.snd hEq
  refine ⟨hc.symm,?_⟩
  unfold actualFirstNativeSignedNoiseRawReads432 at hq
  obtain ⟨l,hl,he⟩:=Finset.mem_image.mp hq
  obtain ⟨p,hp,hpRead⟩:=actualFirstNativeHardQ1ReadReach432 N cutF cutN D (4*Ppatch) (8*Ppatch) hRL hPL l hl
  obtain ⟨a,ha,haE⟩:=actualFirstNativeSignedRawStoredReach432 N cutF cutN h D.rootL p l hpRead
  refine ⟨a,by omega,?_⟩
  change endSigned (actualFirstNativeHardRoot432 N cutF cutN (actualOldNativeSignedPhysicalSite432 h D.rootL)) a=_
  rw [haE,he]
  exact congrArg (fun q:Link (N*2).val×Fin 3=>q.1.1) hEq

theorem actualFirstNativeUncutLtreeNoisePrice432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (F:ActualAuxiliaryForestPaths (N*2).val)(Ppatch:ℕ)(hPatch:∀h x i,|(S h).lift x i|≤(Ppatch:ℤ))
    (κ:ℝ)(h:ActualFirstSignedChannel432)(e:Link M.val)(c:Fin 3)
    (j:↥(actualFirstNativeTreeActive432 N F)):
    |actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F (.inr (h,e,c)) j|≤
       ((1/Real.sqrt 384)*Real.sqrt κ)*((4*((8*Ppatch:ℕ):ℝ)+L)*2):=by
  classical
  let D:=actualFirstSharedSiteBondRecord432 N M L J (S h) hL hNM e
  let A:=actualFirstNativeTreeExtend432 N F (Pi.single j 1)
  obtain ⟨hRL,hPL⟩:=actualFirstNativeProtectedLiftLength432 N D Ppatch (hPatch h)
  have hRead(q:Link (N*2).val):|A (q,c)|≤1:=by
    change |actualFirstNativeTreeExtend432 N F (Pi.single j 1) (q,c)|≤1
    rw [actualFirstNativeTreeExtendUnit432]
    split_ifs <;> norm_num
  have hQ:=actualFirstNativeSignedQ1LocalReadBound432 N M L J hL hNM cutF cutN S h e c A (8*Ppatch) 1 zero_le_one hPL (fun q _=>hRead q)
  change |(1/Real.sqrt 384)*Real.sqrt κ*(actualFirstNativeSignedCoarsePotential432 M h 0 (e,c)-actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S h A e c)|≤_
  have hz:actualFirstNativeSignedCoarsePotential432 M h 0 (e,c)=0:=by unfold actualFirstNativeSignedCoarsePotential432;split_ifs <;> simp
  rw [hz,zero_sub,abs_mul,abs_neg,abs_of_nonneg (by positivity:(0:ℝ)≤(1/Real.sqrt 384)*Real.sqrt κ)]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_one] using hQ) (by positivity)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeUncutLtreeNoiseSupport432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeUncutLtreeNoisePrice432
