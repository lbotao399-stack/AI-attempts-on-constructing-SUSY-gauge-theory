import ActualOldNativeFineModeIndexEquiv432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
def actualOldNativeFieldAmp432(P:ℕ+)(A:Site P.val→ℂ)(a:HistAlias P.val):ℂ:=
  (1/(P.val:ℂ)^4)*∑x:Site P.val,(actualOldNativeDFT432 P a x)⁻¹*A x
theorem actualOldNativeFieldModeExpansion432(P:ℕ+)(A:Site P.val→ℂ)(x:Site P.val):
    A x=∑a:HistAlias P.val,actualOldNativeDFT432 P a x*actualOldNativeFieldAmp432 P A a:=by
  unfold actualOldNativeFieldAmp432
  simp_rw [←mul_assoc,mul_comm _ (1/(P.val:ℂ)^4),mul_assoc,←Finset.mul_sum]
  exact (actualOldNativeDFTExactInversion432 P A x).symm
def actualOldNativeFinePotentialAmp432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (A:Site N.val→Fin 4×Fin 3→ℂ)
    (a:HistAlias M.val)(l:HistAlias L)(i:Fin 4×Fin 3):ℂ:=
  actualOldNativeFieldAmp432 N (fun x=>A x i) (actualOldNativeFineModeIndexEquiv432 L hL hNM (a,l))
def actualOldNativeCoarsePotentialAmp432(A:Site M.val→Fin 4×Fin 3→ℂ)(a:HistAlias M.val)(i:Fin 4×Fin 3):ℂ:=
  actualOldNativeFieldAmp432 M (fun x=>A x i) a
theorem actualOldNativeFinePotentialModeExpansion432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(hOdd:L%2=1)
    (A:Site N.val→Fin 4×Fin 3→ℂ)(x:Site N.val)(i:Fin 4×Fin 3):
    A x i=∑a:HistAlias M.val,∑l:HistAlias L,
      actualOldNativePeriodicWave432 (actualOldFineAliasIndex432 (M:=M) L (actualPhysicalCenteredMeshIndex432 M a) l) x*
        actualOldNativeFinePotentialAmp432 L hL hNM A a l i:=by
  rw [actualOldNativeFieldModeExpansion432 N (fun x=>A x i) x]
  rw [←Equiv.sum_comp (actualOldNativeFineModeIndexEquiv432 L hL hNM)
    (fun a=>actualOldNativeDFT432 N a x*actualOldNativeFieldAmp432 N (fun x=>A x i) a)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro l _
  unfold actualOldNativeFinePotentialAmp432 actualOldNativeDFT432
  rw [actualOldNativeFineModeIndex432 L hL hNM hOdd a l]
theorem actualOldNativeCoarsePotentialModeExpansion432(A:Site M.val→Fin 4×Fin 3→ℂ)(x:Site M.val)(i:Fin 4×Fin 3):
    A x i=∑a:HistAlias M.val,actualOldNativeDFT432 M a x*actualOldNativeCoarsePotentialAmp432 A a i:=
  actualOldNativeFieldModeExpansion432 M (fun x=>A x i) x
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFinePotentialModeExpansion432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCoarsePotentialModeExpansion432
