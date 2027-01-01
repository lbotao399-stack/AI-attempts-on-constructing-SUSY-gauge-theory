import ActualOldFullBankOrderedProdFiniteFiber432
import ActualOldOuterCompletedEvenRestoreOrder432

/-! Genuine finite homogeneous total-even completed correction bank
multinomial. The finite count vectors come from actual ordered
numbered positions, not from deleting repetitions. The exact
finite counting card receipt is the usual labeled-ball multinomial;
the original actual restored-owner geometry is supplied separately.
Source-only draft. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
variable {E O J:Type}[Fintype E][LinearOrder E][Fintype O][LinearOrder O]
  [Fintype J][DecidableEq J]
local notation "Bank"=>ExternalBank (ExtLabel:=E)(Out:=O)
variable (odd:E→Bool)(C:J→Bank)
variable {k:ℕ}

def actualOldCompletedCorrectionCounts432(f:Fin k→J)(j:J):Fin (k+1):=
  ⟨(Finset.univ.filter (fun i=>f i=j)).card,by
    have h: (Finset.univ.filter (fun i:Fin k=>f i=j)).card≤k:=by
      simpa using (Finset.card_filter_le (s:=Finset.univ) (p:=fun i:Fin k=>f i=j))
    omega⟩

def ActualOldCompletedCorrectionDistribution432(a:J→Fin (k+1)):Type:=
  {f:Fin k→J//actualOldCompletedCorrectionCounts432 f=a}

local instance (a:J→Fin (k+1)):Fintype (ActualOldCompletedCorrectionDistribution432 a):=
  Fintype.ofFinite _

def actualOldCompletedCorrectionDistributionEquiv432:
    (Fin k→J)≃Σa:J→Fin (k+1),ActualOldCompletedCorrectionDistribution432 a where
  toFun f:=⟨actualOldCompletedCorrectionCounts432 f,⟨f,rfl⟩⟩
  invFun f:=f.2.val
  left_inv _:=rfl
  right_inv f:=by rcases f with ⟨a,f,hf⟩; cases hf; rfl

/-- Each nonempty multiplicity fiber uses one canonical completed
bank ordered list, not an independently fitted coefficient. The
canonical list receipt follows from equal actual label counts,
hence a true permutation including multiplicity. -/
theorem actualOldCompletedCorrectionDistributionSum432
    (L:(J→Fin (k+1))→List J)
    (hPerm:∀a: J→Fin (k+1),∀f:ActualOldCompletedCorrectionDistribution432 a,
      (List.ofFn f.val).Perm (L a))
    (hEven:∀j,actualOldEvenTotalBank432 odd (C j))(I:Finset E):
    actualFullBankOrderedProd odd
      (List.ofFn fun _i:Fin k=>fun x=>∑j:J,C j x) I=
      ∑a:J→Fin (k+1),
        (Fintype.card (ActualOldCompletedCorrectionDistribution432 a):ℂ)•
          actualFullBankOrderedProd odd ((L a).map C) I:=by
  classical
  rw [actualOldFullBankOrderedProdFiniteFiber432 odd (fun _i:Fin k=>J) (fun _i j=>C j)]
  calc
    _=∑x:(Σa:J→Fin (k+1),ActualOldCompletedCorrectionDistribution432 a),
      actualFullBankOrderedProd odd (List.ofFn fun i=>C(x.2.val i)) I:=
      Fintype.sum_equiv actualOldCompletedCorrectionDistributionEquiv432 _ _ (fun _=>rfl)
    _=_:=by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro a _
      have hEach (f:ActualOldCompletedCorrectionDistribution432 a):
          actualFullBankOrderedProd odd (List.ofFn fun i=>C(f.val i)) I=
            actualFullBankOrderedProd odd ((L a).map C) I:=by
        have hp: (List.ofFn fun i=>C(f.val i)).Perm ((L a).map C):=by
          simpa [List.map_ofFn] using (hPerm a f).map C
        exact congrFun (actualOldFullBankOrderedProdPerm432 odd _ _ hp
          (fun A hA=>by
            obtain ⟨i,hi⟩:=List.mem_ofFn.mp hA
            simpa [←hi] using hEven (f.val i))) I
      simp_rw [hEach]
      simp [nsmul_eq_mul]

/-- Exact homogeneous factorial transfer, after all actual fibers
have been included, using one already completed bank per original
omitted label. hCard is a finite counting receipt, not a statement
about measures or a new physical scalar. -/
theorem actualOldCompletedCorrectionHomogeneousMultinomial432
    (L:(J→Fin (k+1))→List J)
    (hPerm:∀a: J→Fin (k+1),∀f:ActualOldCompletedCorrectionDistribution432 a,
      (List.ofFn f.val).Perm (L a))
    (hEven:∀j,actualOldEvenTotalBank432 odd (C j))
    (hCard:∀a:J→Fin (k+1),
      (Nat.factorial k:ℂ)⁻¹*(Fintype.card (ActualOldCompletedCorrectionDistribution432 a):ℂ)=
        if (∑j:J,(a j).val)=k then ∏j:J,((Nat.factorial (a j).val:ℂ)⁻¹) else 0)
    (I:Finset E):
    (Nat.factorial k:ℂ)⁻¹ • actualFullBankOrderedProd odd
      (List.ofFn fun _i:Fin k=>fun x=>∑j:J,C j x) I=
      ∑a:J→Fin (k+1),
        (if (∑j:J,(a j).val)=k then ∏j:J,((Nat.factorial (a j).val:ℂ)⁻¹) else 0)•
          actualFullBankOrderedProd odd ((L a).map C) I:=by
  rw [actualOldCompletedCorrectionDistributionSum432 odd C L hPerm hEven,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_smul,hCard a]

end
end Step17Source.Occupied.Marked
