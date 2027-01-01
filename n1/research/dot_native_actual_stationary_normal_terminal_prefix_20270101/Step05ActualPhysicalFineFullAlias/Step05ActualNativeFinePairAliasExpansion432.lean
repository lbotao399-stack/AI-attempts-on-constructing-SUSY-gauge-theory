import Step05ActualNativeDirectFinePairFiniteModes432
import ActualOldNativePotentialModes432

/-! Exact signed physical fine-row pair expressed in the full
actual coarse-mode/alias coordinates. The site count is N⁴,
then N=L M produces exactly the physical L⁴ M⁴ factor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance fineAliasN : NeZero N.val:=⟨N.ne_zero⟩
local instance fineAliasM : NeZero M.val:=⟨M.ne_zero⟩

theorem rawTopNativeFinePairAliasExpansion432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)(hOdd:step.L%2=1)
    (cut center:RawTopOrdinaryCoordinate432 N)(A B:Link N.val→Fin 3→ℂ):
    let U:=actualOldNativeFinePotentialAmp432 step.L step.hL hNM (fun x j=>A (x,j.1) j.2)
    let V:=actualOldNativeFinePotentialAmp432 step.L step.hL hNM (fun x j=>B (x,j.1) j.2)
    rawTopNativeFinePairComplex432 steps row cut center A B=
      (M.val:ℂ)^4*((step.L:ℂ)^4*∑a:HistAlias M.val,∑l:HistAlias step.L,∑c:Fin 3,∑i:Fin 4,
        star (U a l (i,c))*(actualHistCurvatureK432 (actualOldDiagonalHistory432 steps)
          (histAliasMomentum step.L (actualOldMeshP432 a) l)*ᵥ(fun j=>V a l (j,c))) i):=by
  intro U V
  let E:=actualOldNativeFineModeIndexEquiv432 step.L step.hL hNM
  let W:=fun (al:HistAlias M.val×HistAlias step.L)(e:Link N.val)(c:Fin 3)=>
    actualOldNativeDFT432 N (E al) e.1*U al.1 al.2 (e.2,c)
  let Z:=fun (al:HistAlias M.val×HistAlias step.L)(e:Link N.val)(c:Fin 3)=>
    actualOldNativeDFT432 N (E al) e.1*V al.1 al.2 (e.2,c)
  have hW:A=fun e c=>∑al:HistAlias M.val×HistAlias step.L,W al e c:=by
    funext e c
    rw [Fintype.sum_prod_type]
    simp only [W,E,actualOldNativeDFT432]
    simp_rw [actualOldNativeFineModeIndex432 step.L step.hL hNM hOdd]
    exact actualOldNativeFinePotentialModeExpansion432 step.L step.hL hNM hOdd (fun x j=>A (x,j.1) j.2) e.1 (e.2,c)
  have hZ:B=fun e c=>∑al:HistAlias M.val×HistAlias step.L,Z al e c:=by
    funext e c
    rw [Fintype.sum_prod_type]
    simp only [Z,E,actualOldNativeDFT432]
    simp_rw [actualOldNativeFineModeIndex432 step.L step.hL hNM hOdd]
    exact actualOldNativeFinePotentialModeExpansion432 step.L step.hL hNM hOdd (fun x j=>B (x,j.1) j.2) e.1 (e.2,c)
  nth_rw 1 [hW,hZ]
  rw [rawTopNativeFinePairComplexFiniteSum432]
  have hMode(al bl:HistAlias M.val×HistAlias step.L):
      rawTopNativeFinePairComplex432 steps row cut center (W al) (Z bl)=
      if al=bl then (N.val:ℂ)^4*∑c:Fin 3,∑i:Fin 4,
        star (U al.1 al.2 (i,c))*(actualHistCurvatureK432 (actualOldDiagonalHistory432 steps)
          (fun j=>(actualPhysicalMeshMomentum432 N (actualPhysicalCenteredMeshIndex432 N (E al)) j:ℂ))*ᵥ
          (fun j=>V bl.1 bl.2 (j,c))) i else 0:=by
    unfold W Z
    have h:=rawTopNativeFinePairComplexOnModes432 J steps hA hJ κmin hmin hκ row hRow cut center
      (E al) (E bl) (fun j c=>U al.1 al.2 (j,c)) (fun j c=>V bl.1 bl.2 (j,c))
    simpa only [E.injective.eq_iff] using h
  simp_rw [hMode]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have hp(al:HistAlias M.val×HistAlias step.L):
    (fun j=>(actualPhysicalMeshMomentum432 N (actualPhysicalCenteredMeshIndex432 N (E al)) j:ℂ))=
      histAliasMomentum step.L (actualOldMeshP432 al.1) al.2:=by
    simp only [E,actualOldNativeFineModeIndex432 step.L step.hL hNM hOdd]
    funext i
    exact actualOldFineAliasMomentum432 step.L step.hL hNM _ _ i
  simp_rw [hp]
  rw [←Finset.mul_sum,Fintype.sum_prod_type]
  have hcast:(N.val:ℂ)=(step.L:ℂ)*(M.val:ℂ):=by exact_mod_cast hNM
  rw [hcast]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFinePairAliasExpansion432
