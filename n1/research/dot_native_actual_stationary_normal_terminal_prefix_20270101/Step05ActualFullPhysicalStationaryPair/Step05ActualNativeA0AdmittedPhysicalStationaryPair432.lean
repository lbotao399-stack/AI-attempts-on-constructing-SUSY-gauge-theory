import Step05ActualNativeFinePairAliasExpansion432
import Step05ActualNativeA0AdmittedNoiseResidualModes432
import Step05ActualNativeCoarseNoisePair432
import Step05ActualNativeA0AliasPairExpanded432

/-! Same original physical fine and centered noise pair cancels
for the actual A0 native field and arbitrary physical coarse
frame variation. Real physical read follows by exact casts. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance physicalStatN : NeZero N.val:=⟨N.ne_zero⟩
local instance physicalStatM : NeZero M.val:=⟨M.ne_zero⟩

theorem rawTopNativeA0AdmittedPhysicalStationaryPair432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκmin:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)(hOdd':step.L%2=1)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)(hκs:κmin≤step.κ)
    (cut center:RawTopOrdinaryCoordinate432 N)(B:Link M.val→Fin 3→ℂ)
    (A:Link N.val→Fin 3→ℂ)(χ:Site M.val→Fin 3→ℂ):
    let V:=rawTopNativeComplexStationaryA0432 (N:=N) (M:=M) steps step B
    rawTopNativeFinePairComplex432 steps row cut center A V+
      (step.κ:ℂ)*(∑x:Site M.val,∑k:Fin 4×Fin 3,
        star (rawTopNativeJointComplexBond432 (hNM:=hNM) step A χ (x,k.1) k.2)*
        (rawTopNativeJointComplexBond432 (hNM:=hNM) step V (fun _ _=>0) (x,k.1) k.2-B (x,k.1) k.2))=0:=by
  intro V
  let U:=actualOldNativeFinePotentialAmp432 step.L step.hL hNM (fun x j=>A (x,j.1) j.2)
  let ζ:=fun a c=>actualOldNativeFieldAmp432 M (fun y=>χ y c) a
  let b:=fun a c j=>rawTopNativeCoarseFieldAmp432 B a j c
  let S:=actualOrdinaryBareDiagonalHistory432 steps
  let p:=actualOldMeshP432 (M:=M)
  let K:=fun a l i c=> (actualHistCurvatureK432 S (histAliasMomentum step.L (p a) l)*ᵥ
    actualA0AliasVector432 S step (p a) (b a c) l) i
  let R:=fun (a:HistAlias M.val) (k:Fin 4×Fin 3)=>actualA0CoarseResidual432 S step (p a) (b a k.2) k.1
  let D:=rawTopNativeJointBondModeAmp432 step U ζ
  unfold V
  rw [rawTopNativeFinePairAliasExpansion432 J steps hA hJ κmin hmin hκmin row hRow step hNM hOdd']
  simp_rw [rawTopNativeComplexA0AdmittedModeAmplitude432 J steps step hA hJ hOdd' hL' hK hJK hKJ κmin hmin hκmin hκs hL hOdd hNM]
  simp_rw [rawTopNativeA0AdmittedNoiseResidualModes432 J steps step hA hJ hOdd' hL' hK hJK hKJ κmin hmin hκmin hκs hL hOdd hNM,rawTopNativeJointBondModeRead432 step hNM hOdd']
  rw [rawTopNativeCoarseFourierPair432 D R]
  change (M.val:ℂ)^4*((step.L:ℂ)^4*(∑a:HistAlias M.val,∑l:HistAlias step.L,∑c:Fin 3,∑i:Fin 4,star (U a l (i,c))*K a l i c))+
    (step.κ:ℂ)*((M.val:ℂ)^4*(∑a:HistAlias M.val,∑k:Fin 4×Fin 3,star (D a k)*R a k))=0
  rw [show ∑a:HistAlias M.val,∑k:Fin 4×Fin 3,star (D a k)*R a k=
    ∑a:HistAlias M.val,∑c:Fin 3,∑i:Fin 4,star (D a (i,c))*R a (i,c) by
      simp_rw [Fintype.sum_prod_type,Finset.sum_comm (s:=(Finset.univ:Finset (Fin 4))) (t:=(Finset.univ:Finset (Fin 3)))]]
  have hFine:(∑a:HistAlias M.val,∑l:HistAlias step.L,∑c:Fin 3,∑i:Fin 4,star (U a l (i,c))*K a l i c)=
    ∑a:HistAlias M.val,∑c:Fin 3,∑l:HistAlias step.L,∑i:Fin 4,star (U a l (i,c))*K a l i c:=by
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_comm
  rw [hFine]
  rw [show (step.κ:ℂ)*((M.val:ℂ)^4*(∑a:HistAlias M.val,∑c:Fin 3,∑i:Fin 4,star (D a (i,c))*R a (i,c)))=
    (M.val:ℂ)^4*((step.κ:ℂ)*(∑a:HistAlias M.val,∑c:Fin 3,∑i:Fin 4,star (D a (i,c))*R a (i,c))) by ring,
    ←mul_add]
  apply mul_eq_zero_of_right
  have hsum:(step.L:ℂ)^4*(∑a:HistAlias M.val,∑c:Fin 3,∑l:HistAlias step.L,∑i:Fin 4,star (U a l (i,c))*K a l i c)+
      (step.κ:ℂ)*(∑a:HistAlias M.val,∑c:Fin 3,∑i:Fin 4,star (D a (i,c))*R a (i,c))=
      ∑a:HistAlias M.val,∑c:Fin 3,((step.L:ℂ)^4*(∑l:HistAlias step.L,∑i:Fin 4,star (U a l (i,c))*K a l i c)+
        (step.κ:ℂ)*(∑i:Fin 4,star (D a (i,c))*R a (i,c))):=by
    simp_rw [Finset.sum_add_distrib,←Finset.mul_sum]
  rw [hsum]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro c _
  have hp:ActualHistoryRealCube432 (p a):=by
    intro i
    have hi:=actualPhysicalCenteredMeshInBox432 M a i
    refine ⟨rfl,?_⟩
    change |actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a) i|<2*Real.pi
    exact (abs_le.mpr hi).trans_lt (by linarith [Real.pi_pos])
  have hstat:=actualA0FlagshipBarePhysicalStationarity432 steps step hκ (hmin.trans_le hκs) (by omega) (p a) hp
  exact rawTopNativeA0AliasPairExpanded432 S step (p a) (fun j=>rfl)
    (fun l j=>by simp [histAliasMomentum,p,actualOldMeshP432]) (hmin.trans_le hκs).ne' hstat (b a c)
    (fun l i=>U a l (i,c)) (ζ a c)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeA0AdmittedPhysicalStationaryPair432
