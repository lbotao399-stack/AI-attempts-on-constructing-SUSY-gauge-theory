import ActualOldUncutPhysicalLinearSymbolTransferRetry432
import ActualOldUncutPhysicalFineLinearPairCore432

/-! Same actual physical uncut M_n noise row and actual J_o
curvature row. Each coarse physical character contributes M^4
once, no fine alias weight. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps
local notation "O" => actualOrdinaryPoleStep S step

def actualOldCoarseLinearNoiseMode432(b:HistAlias M.val)(w:Fin 4×Fin 3→ℂ)(e:BC B):ℂ:=
  (Real.sqrt step.κ:ℂ)*actualOldNativeDFT432 M b e.1.1*w (e.1.2,e.2)

def actualOldCoarseJAmplitude432(a:HistAlias M.val)(w:Fin 4×Fin 3→ℂ)
    (u:HistDoubledTwo)(c:Fin 3):ℂ:=
  ∑i:Fin 4,(actualJSymbol O row.σout row.cdout row.outRoot (actualOldMeshP432 a)*
    histD1 (actualOldMeshP432 a)) u i*w (i,c)

def actualOldCoarseLinearJMode432(b:HistAlias M.val)(w:Fin 4×Fin 3→ℂ)(f:CC C):ℂ:=
  actualOldNativeDFT432 M b f.1.1*actualOldCoarseJAmplitude432 steps step row b w
    (registeredDoubledFace f.1.2 f.2.1) f.2.2

variable (hMf:∀r:MidResidue step.L,ActualOldFourierSymbolReceipt432
  (restrictActualRealMomentum (actualOrdinaryMfCell (actualOldDiagonalHistory432 steps) step row (actualCenteredMidResidue step.L r))))
variable (hMn:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryMn (actualOldDiagonalHistory432 steps) step row)))


include hMf hMn in
theorem actualOldPhysicalNoiseE1Pair432(a b:HistAlias M.val)(v:HistDoubledTwo)(c:Fin 3)
    (w:Fin 4×Fin 3→ℂ):
    (∑e:BC B,star (actualOldPhysicalComplexAction432
      (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row)
      (actualOldFullCoarseBasis432 a v c) (.inr e))*
      actualOldCoarseLinearNoiseMode432 step b w e)=
      if a=b then (M.val:ℂ)^4*
        (∑i:Fin 4,((actualOrdinaryMn S step row (actualOldMeshP432 a))ᴴ*
          ((Real.sqrt step.κ:ℂ) • (1:Matrix (Fin 4) (Fin 4) ℂ))) v i*w (i,c)) else 0:=by
  classical
  simp_rw [actualOldPhysicalMNNoiseModeRead432 steps step row hMf hMn,actualOldCoarseLinearNoiseMode432]
  let f:=fun (x:Site M.val)(i:Fin 4)=>actualOldNativeDFT432 M a x*
      actualOrdinaryMn S step row (actualOldMeshP432 a) i v
  let g:=fun (x:Site M.val)(i:Fin 4)(d:Fin 3)=>(Real.sqrt step.κ:ℂ)*actualOldNativeDFT432 M b x*w (i,d)
  change (∑q:BC B,star (f q.1.1 q.1.2*(if q.2=c then 1 else 0))*g q.1.1 q.1.2 q.2)=_
  have heq:(∑q:BC B,star (f q.1.1 q.1.2*(if q.2=c then 1 else 0))*g q.1.1 q.1.2 q.2)=
      ∑q:Site M.val×Fin 4×Fin 3,star (f q.1 q.2.1*(if q.2.2=c then 1 else 0))*g q.1 q.2.1 q.2.2:=
    Fintype.sum_equiv (actualOldNoiseColorEquiv432 M) _ _ (fun _=>rfl)
  rw [heq,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁:=Fin 4) (α₂:=Fin 3)]
  simp only [star_mul,apply_ite star,star_one,star_zero,ite_mul,mul_ite,mul_one,mul_zero,zero_mul]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  dsimp only [f,g]
  rw [Finset.sum_comm]
  simp_rw [show ∀i:Fin 4,∀y:Site M.val,
    star (actualOldNativeDFT432 M a y*actualOrdinaryMn S step row (actualOldMeshP432 a) i v)*
      ((Real.sqrt step.κ:ℂ)*actualOldNativeDFT432 M b y*w (i,c))=
    (star (actualOldNativeDFT432 M a y)*actualOldNativeDFT432 M b y)*
      (star (actualOrdinaryMn S step row (actualOldMeshP432 a) i v)*(Real.sqrt step.κ:ℂ)*w (i,c)) by intros; rw [star_mul']; ring,
    ←Finset.sum_mul,actualOldNativeDFTInner432,←Finset.mul_sum]
  by_cases hab:a=b
  · subst b; simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  · simp [hab]

theorem actualOldPhysicalCoarseE1Pair432(a b:HistAlias M.val)(v:HistDoubledTwo)(c:Fin 3)
    (w:Fin 4×Fin 3→ℂ):
    actualOldPhysicalInner432 (actualOldFullCoarseBasis432 a v c)
      (actualOldCoarseLinearJMode432 steps step row b w)=
      if a=b then (M.val:ℂ)^4*actualOldCoarseJAmplitude432 steps step row a w v c else 0:=by
  classical
  unfold actualOldPhysicalInner432
  let f:=fun (x:Site M.val)(u:HistDoubledTwo)=>actualOldNativeDFT432 M a x
  let g:=fun (x:Site M.val)(u:HistDoubledTwo)(d:Fin 3)=>actualOldNativeDFT432 M b x*
    actualOldCoarseJAmplitude432 steps step row b w u d
  have hEq:(∑q:CC C,star (actualOldFullCoarseBasis432 a v c q)*actualOldCoarseLinearJMode432 steps step row b w q)=
      ∑q:Site M.val×HistDoubledTwo×Fin 3,
      star (f q.1 q.2.1*(if q.2.1=v then 1 else 0)*(if q.2.2=c then 1 else 0))*g q.1 q.2.1 q.2.2:=by
    apply Fintype.sum_equiv (actualOldCoarseColoredModeEquiv432 M)
    intro q
    rfl
  rw [hEq,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁:=HistDoubledTwo) (α₂:=Fin 3)]
  simp only [star_mul,apply_ite star,star_one,star_zero,ite_mul,mul_ite,mul_one,mul_zero,zero_mul]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  dsimp only [f,g]
  simp_rw [←mul_assoc,←Finset.sum_mul,actualOldNativeDFTInner432]
  by_cases hab:a=b
  · subst b; simp
  · simp [hab]

include hMf hMn in
theorem actualOldPhysicalNoiseToCoarseE1Mode432
    (hκ:0<step.κ)
    (hD:∀a:HistAlias M.val,(histD1star (actualOldMeshP432 a))ᴴ=histD1 (actualOldMeshP432 a))
    (hJo:∀a:HistAlias M.val,actualComplexSymbolDual
      (actualJSymbol O row.σout row.cdout row.outRoot) (actualOldMeshP432 a)=
      (actualJSymbol O row.σout row.cdout row.outRoot (actualOldMeshP432 a))ᴴ)
    (a b:HistAlias M.val)(v:HistDoubledTwo)(c:Fin 3)(w:Fin 4×Fin 3→ℂ):
    (∑e:BC B,star (actualOldPhysicalComplexAction432
      (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row)
      (actualOldFullCoarseBasis432 a v c) (.inr e))*
      actualOldCoarseLinearNoiseMode432 step b w e)=
    actualOldPhysicalInner432 (actualOldFullCoarseBasis432 a v c)
      (actualOldCoarseLinearJMode432 steps step row b w):=by
  rw [actualOldPhysicalNoiseE1Pair432 steps step row hMf hMn,
    actualOldPhysicalCoarseE1Pair432]
  simp_rw [actualOldNoiseLinearSymbolTransfer432 steps step row _ hκ (hD a) (hJo a)]
  unfold actualOldCoarseJAmplitude432
  rfl

end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldPhysicalNoiseToCoarseE1Mode432
