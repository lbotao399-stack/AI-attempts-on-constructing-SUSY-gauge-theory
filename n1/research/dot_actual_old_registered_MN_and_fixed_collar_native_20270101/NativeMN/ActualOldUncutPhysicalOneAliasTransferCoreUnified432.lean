import ActualOldUncutPhysicalNoiseLinearPairCoreUnified432
import ActualHistoryCurvatureRankOne432

/-! Actual arbitrary fine alias potential versus the SAME centered
straight coarse Q1 mode. The corrected T transfer cancels the mixed
cell normalization once. No stationary A0 restriction. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851
set_option maxHeartbeats 1500000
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

def actualOldCenteredStraightAliasAmp432(a:HistAlias M.val)(l:HistAlias step.L)
    (w:Fin 4×Fin 3→ℂ)(i:Fin 4)(c:Fin 3):ℂ:=
   histFilter step.L step.J (histAliasMomentum step.L (actualOldMeshP432 a) l) i*w (i,c)

structure ActualOldMeshLinearTransferInputs432(a:HistAlias M.val) where
  hTf:ActualOrdinaryCorrectedTTransferAt432 S step (-(actualOldMeshP432 a))
  hJf:∀l:HistAlias step.L,let k:=histAliasMomentum step.L (actualOldMeshP432 a) l
    let Jf:=actualJSymbol S row.σfine row.cdfine row.fineRoot k
    Jfᴴ*Jf=actualModifiedH S row.σfine k
  hKf:∀l:HistAlias step.L,let k:=histAliasMomentum step.L (actualOldMeshP432 a) l
    (actualModifiedHinv S row.σfine k).IsHermitian∧IsUnit (actualModifiedHinv S row.σfine k)
  hTd:∀l:HistAlias step.L,actualRegularTAliasDual S step (actualOldMeshP432 a) l=
    (actualRegularTAlias S step (actualOldMeshP432 a) l)ᴴ
  hJo:actualComplexSymbolDual (actualJSymbol O row.σout row.cdout row.outRoot) (actualOldMeshP432 a)=
    (actualJSymbol O row.σout row.cdout row.outRoot (actualOldMeshP432 a))ᴴ
  hD:(histD1star (actualOldMeshP432 a))ᴴ=histD1 (actualOldMeshP432 a)

variable (hMf:∀r:MidResidue step.L,ActualOldFourierSymbolReceipt432
  (restrictActualRealMomentum (actualOrdinaryMfCell (actualOldDiagonalHistory432 steps) step row (actualCenteredMidResidue step.L r))))
variable (hMn:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryMn (actualOldDiagonalHistory432 steps) step row)))
variable (hNM:N.val=step.L*M.val)
variable (hodd:step.L%2=1)(hκ:0<step.κ)
variable (bank:∀a:HistAlias M.val,ActualOldMeshLinearTransferInputs432 steps step row a)

include hMf hMn hNM hodd hκ bank in
theorem actualOldPhysicalOneAliasTransfer432
    (a b:HistAlias M.val)(v:HistDoubledTwo)(c:Fin 3)(l:HistAlias step.L)(w:Fin 4×Fin 3→ℂ):
    (∑f:FC F,star (actualOldPhysicalComplexAction432
        (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row)
        (actualOldFullCoarseBasis432 a v c) (.inl f))*
      actualOldFineLinearAliasRow432 (N:=N) steps step row b l w f)=
    (∑e:BC B,star (actualOldPhysicalComplexAction432
        (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row)
        (actualOldFullCoarseBasis432 a v c) (.inr e))*
      actualOldCoarseLinearNoiseMode432 step b
        (fun e=>actualOldCenteredStraightAliasAmp432 step b l w e.1 e.2) e):=by
  rw [actualOldPhysicalFineE1AliasPair432 steps step row hMf hMn hNM,
    actualOldPhysicalNoiseE1Pair432 steps step row hMf hMn]
  by_cases hab:a=b
  · subst b
    simp only [if_pos rfl]
    let G:=bank a
    rw [actualOldFineLinearSymbolTransfer432 steps step row hodd (actualOldMeshP432 a) G.hTf l
        (G.hJf l) (G.hKf l) (G.hTd l) G.hJo,
      actualOldNoiseLinearSymbolTransfer432 steps step row (actualOldMeshP432 a) hκ G.hD G.hJo]
    let KK:=actualJSymbol (actualOrdinaryPoleStep S step) row.σout row.cdout row.outRoot (actualOldMeshP432 a)*histD1 (actualOldMeshP432 a)
    let FF:=histFilter step.L step.J (histAliasMomentum step.L (actualOldMeshP432 a) l)
    have he:actualJSymbol (actualOrdinaryPoleStep S step) row.σout row.cdout row.outRoot (actualOldMeshP432 a)*
        (histD1 (actualOldMeshP432 a)*histF1Diag step (histAliasMomentum step.L (actualOldMeshP432 a) l))=KK*Matrix.diagonal FF:=by
      unfold KK FF histF1Diag
      rw [Matrix.mul_assoc]
    rw [he]
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal]
    change (M.val:ℂ)^4*(step.L:ℂ)^4*(∑ i:Fin 4,
      (1/(step.L:ℂ)^4)*(KK v i*FF i)*w (i,c))=
      (M.val:ℂ)^4*(∑i:Fin 4,KK v i*(FF i*w (i,c)))
    have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
    rw [mul_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hL]
  · simp [hab]

private theorem actualOldD1CoeffPairLocal432 (I:HistFace 2)(a b j k:Fin 4)
    (hI:I.val={a,b})(hab:a<b):
    actualHistD1Coeff432 I j k =
      (if j=b ∧ k=a then 1 else if j=a ∧ k=b then -1 else 0):=by
  revert I a b j k
  decide

private theorem actualOldD1PairLocal432 (p:HistMomentum)(I:HistFace 2)(a b j:Fin 4)
    (hI:I.val={a,b})(hab:a<b):
    histD1 p I j=if j=b then histQ p a else if j=a then -histQ p b else 0:=by
  classical
  rw [actualHistD1CoeffRead432]
  simp_rw [actualOldD1CoeffPairLocal432 I a b j _ hI hab]
  by_cases hjb:j=b
  · simp [hjb,hab.ne.symm]
  · by_cases hja:j=a
    · simp [hjb,hja,hab.ne]
    · simp [hjb,hja,hab.ne]

/-- A true coarse gradient gives zero in the measured output
curvature amplitude; the rooted Q's extra endpoint term is
therefore killed by the very same actual noise receiver. -/
theorem actualOldCoarseGradientModeKilled432
    (a:HistAlias M.val)(v:HistDoubledTwo)(c:Fin 3)(w:Fin 3→ℂ):
    actualOldCoarseJAmplitude432 steps step row a
      (fun z=>histQ (actualOldMeshP432 a) z.1*w z.2) v c=0:=by
  unfold actualOldCoarseJAmplitude432
  have hg (i:HistTwo): ∑j:Fin 4,histD1 (actualOldMeshP432 a) i j*
        (histQ (actualOldMeshP432 a) j*w c)=0:=by
    obtain ⟨x,y,hxy,hi⟩:(∃x y:Fin 4,x<y∧i.val={x,y}):=by
      have h:∀i:HistTwo,∃x y:Fin 4,x<y∧i.val={x,y}:=by decide
      exact h i
    simp_rw [actualOldD1PairLocal432 _ i x y _ hi hxy]
    simp only [ite_mul,zero_mul]
    have hsplit:(∑j:Fin 4,
      (if j=y then histQ (actualOldMeshP432 a) x*(histQ (actualOldMeshP432 a) j*w c)
      else if j=x then -histQ (actualOldMeshP432 a) y*(histQ (actualOldMeshP432 a) j*w c) else 0))=
      (∑j:Fin 4,if j=y then histQ (actualOldMeshP432 a) x*(histQ (actualOldMeshP432 a) j*w c) else 0)+
      (∑j:Fin 4,if j=x then -histQ (actualOldMeshP432 a) y*(histQ (actualOldMeshP432 a) j*w c) else 0):=by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj:j=x <;> by_cases hj':j=y <;> simp_all [hxy.ne]
    rw [hsplit]; simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    ring

  simp_rw [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have he:(∑j:Fin 4,
       actualJSymbol O row.σout row.cdout row.outRoot (actualOldMeshP432 a) v i *
           histD1 (actualOldMeshP432 a) i j *
             (histQ (actualOldMeshP432 a) j*w c))=
       actualJSymbol O row.σout row.cdout row.outRoot (actualOldMeshP432 a) v i *
         ∑j:Fin 4,histD1 (actualOldMeshP432 a) i j*(histQ (actualOldMeshP432 a) j*w c):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,hg,mul_zero]

include hMf hMn hκ bank in
theorem actualOldNoiseGradientModeKilled432
    (a b:HistAlias M.val)(v:HistDoubledTwo)(c:Fin 3)(w:Fin 3→ℂ):
    (∑e:BC B,star (actualOldPhysicalComplexAction432
        (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row)
        (actualOldFullCoarseBasis432 a v c) (.inr e))*
      actualOldCoarseLinearNoiseMode432 step b
        (fun i=>histQ (actualOldMeshP432 b) i.1*w i.2) e)=0:=by
  rw [actualOldPhysicalNoiseE1Pair432 steps step row hMf hMn]
  by_cases hab:a=b
  · subst b
    simp only [if_pos rfl]
    rw [actualOldNoiseLinearSymbolTransfer432 steps step row _ hκ (bank a).hD (bank a).hJo]
    simp only [if_true]
    change (M.val:ℂ)^4*actualOldCoarseJAmplitude432 steps step row a (fun i=>histQ (actualOldMeshP432 a) i.1*w i.2) v c=0
    rw [actualOldCoarseGradientModeKilled432,mul_zero]
  · simp [hab]

end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldPhysicalOneAliasTransfer432
#print axioms Step17Source.Occupied.Marked.actualOldNoiseGradientModeKilled432
