import ActualChronologicalConnectedFullBank432
import ActualOldOuterCompletedEvenRestoreOrder432
import ActualOldEmittedPriorRoleBank432

/-! Literal finite output source locality: one fixed numbered
connected tuple and one finite restored K packing. Unused
outside omitted labels with multiplicity zero contribute unit
factorial and empty list, not a numerical input. Original
complete total-even bank permutation theorem only after Wick
and local outer integration. Source candidate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {Site Label Label' E O:Type*}
  [DecidableEq Site][Fintype Label][DecidableEq Label][Fintype Label'][DecidableEq Label']
  [Fintype E][LinearOrder E][Fintype O][LinearOrder O]
local notation "Bank"=>ExternalBank (ExtLabel:=E)(Out:=O)
variable (Γ:Label→ActualIntegratedFullActivity (Site:=Site)(ExtLabel:=E)(Out:=O))
variable (Γ':Label'→ActualIntegratedFullActivity (Site:=Site)(ExtLabel:=E)(Out:=O))

/-- The original exponent divisor is identical when differing
global omitted-label supersets extend the same local nonzero
correction multiplicity map. This elementary finite identity
is applied below to the literal omitted connected tuples. -/
theorem actualCorrectionActiveFactorialJan02 {R:Type*}[Fintype R]
    (m:R→ℕ):
    (∏r:R,((m r).factorial:ℂ)⁻¹)=
      ∏r∈Finset.univ.filter(fun r=>m r≠0),((m r).factorial:ℂ)⁻¹:=by
  classical
  symm
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro r _ hr
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,not_not] at hr
  simp [hr]

theorem actualCorrectionZeroCopiesJan02(B:Bank)(m:ℕ)(h:m=0):
    List.replicate m B=[]:=by simp [h]

/-- True one original connected regular tuple compared to
same ordered local occurrence list with identical support,
flags, mark occurrence count and already completed vector.
No need to equate unused global integrated activity labels. -/
theorem actualCrossRegularTupleBankJan02 (odd:E→Bool){H H':ℕ}
    (a:ActualFullRegularTuple Γ H)(a':ActualFullRegularTuple Γ' H')
    (hk:a.1.val=a'.1.val)
    (hX:∀i:Fin a.1.val,(Γ (a.2 i).1).X=(Γ' (a'.2 (Fin.cast hk i)).1).X)
    (hB:∀i:Fin a.1.val,(Γ (a.2 i).1).bank=(Γ' (a'.2 (Fin.cast hk i)).1).bank):
    actualFullRegularTupleBank Γ odd a=actualFullRegularTupleBank Γ' odd a':=by
  classical
  -- Compare over the one literal numbered vertex type Fin k.
  -- Transport the bounded length proofs, not the actual order.
  rcases a with ⟨k,a⟩
  rcases a' with ⟨k',a'⟩
  rcases k with ⟨k,hk0⟩
  rcases k' with ⟨k',hk1⟩
  dsimp only at hk
  subst k'
  have he:actualRegularTupleEdges (actualFullActivityShape Γ) ⟨⟨k,hk0⟩,a⟩=
      actualRegularTupleEdges (actualFullActivityShape Γ') ⟨⟨k,hk1⟩,a'⟩:=by
    ext t
    simp [actualRegularTupleEdges,actualFullActivityShape,hX]
  have hu:actualRegularTupleUrsell (actualFullActivityShape Γ) ⟨⟨k,hk0⟩,a⟩=
      actualRegularTupleUrsell (actualFullActivityShape Γ') ⟨⟨k,hk1⟩,a'⟩:=by
    unfold actualRegularTupleUrsell
    rw [←he]
  have hb:List.ofFn (fun i:Fin k=>(Γ (a i).1).bank)=
      List.ofFn (fun i:Fin k=>(Γ' (a' i).1).bank):=by
    congr 1
    funext i
    exact hB i
  unfold actualFullRegularTupleBank
  simp only [hu,hb]

/-- Already completed whole local bank product. The same
intrinsic physical factor multiset can have different native
finite enumerations. Use only original total-even result
(not a raw exterior sign discard). -/
theorem actualCrossRestoredOrderedBankJan02(odd:E→Bool)(L L':List Bank)
    (c c':ℂ)(hc:c=c')
    (hPerm:L.Perm L')
    (hEven:∀B∈L,actualOldEvenTotalBank432 odd B)(I:Finset E):
    c•actualFullBankOrderedProd odd L I=c'•actualFullBankOrderedProd odd L' I:=by
  rw [hc,actualOldFullBankOrderedProdPerm432 odd L L' hPerm hEven]

end
end Step17Source.Occupied.Marked
