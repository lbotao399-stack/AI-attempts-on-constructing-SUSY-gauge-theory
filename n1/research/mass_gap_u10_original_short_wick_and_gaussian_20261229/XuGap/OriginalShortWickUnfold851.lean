import XuGap.OriginalShortActualLetters851
import XuGap.OriginalShortOccupiedKill851
import XuGap.OriginalShortDisplacedGraph851
namespace XuGap.NativeSchwartz
noncomputable section
variable {ι V W:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
/-- Explicit finite ordered Wick graph unfolding. Fuel is at least the
original word length; a surviving endpoint leaves one fewer letter, a
pair leaves two. Base is the actual transferred ket, including its
same original compressed determinant scalar. -/
def originalShortWickUnfold851 (out:ι→(W→ₗ[ℂ]W))(γ:ι→ι→ℂ)(base:W):ℕ→List ι→W
  | 0,_=>base
  | _+1,[]=>base
  | n+1,l::L=>out l (originalShortWickUnfold851 out γ base n L)+
    ((originalShortPairChoices851 L).map (fun c=>(c.sign*γ l c.partner) • originalShortWickUnfold851 out γ base n c.rest)).sum
variable (A K E:ι→(V→ₗ[ℂ]V))(γ:ι→ι→ℂ)(v:V)
 (hkill:∀ l,K l v=0)
 (hCAR:∀ l m w,K l (A m w)+A m (K l w)=γ l m • w)
 (hSplit:∀ l w,A l w=E l w+K l w)
 (T:V→ₗ[ℂ]W)(out:ι→(W→ₗ[ℂ]W))(base:W)(hbase:T v=base)
 (hOpen:∀ l w,T (E l w)=out l (T w))
include hkill hCAR hSplit hbase hOpen in
/-- Every finite original ordered projected-letter word has exactly the
finite Wick expansion from its actual CAR, killing parts and open
intertwining. Arbitrary list length and repeated slots are covered;
no independently supplied Wick scalar or graph matching table. -/
theorem originalShortWickUnfold_exact851 (n:ℕ)(L:List ι)(hn:L.length≤n):
    T (originalShortWordAct851 A L v)=originalShortWickUnfold851 out γ base n L:=by
  induction n generalizing L with
  | zero=>
    have he:L=[]:=List.length_eq_zero_iff.mp (by omega)
    subst L;exact hbase
  | succ n ih=>
    cases L with
    | nil=>exact hbase
    | cons l L=>
      rw [originalShortWickTransferStep851 A K E γ v hkill hCAR hSplit T out hOpen]
      change out l (T (originalShortWordAct851 A L v))+
        ((originalShortPairChoices851 L).map (fun c=>(c.sign*γ l c.partner) • T (originalShortWordAct851 A c.rest v))).sum=
        out l (originalShortWickUnfold851 out γ base n L)+
        ((originalShortPairChoices851 L).map (fun c=>(c.sign*γ l c.partner) • originalShortWickUnfold851 out γ base n c.rest)).sum
      have hnL:L.length≤n:=by simpa using hn
      rw [ih L hnL]
      congr 1
      congr 1
      apply List.map_congr_left
      intro c hc
      rw [ih c.rest (by have hh:=originalShortPairChoices_rest851 L c hc;omega)]
#print axioms originalShortWickUnfold_exact851
end
end XuGap.NativeSchwartz
