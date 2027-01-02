import ActualOldNativeLocalAssignmentScalarFactors432
namespace XuGap.ActualGeneratedComponentIntegrated851
open NativeSchwartz ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851
 ActualGeneratedMandatorySplit851 ActualWickPhysicalKey851 ActualWickGeneratedBase851
 ActualRecordPathAssignments851 ActualSeedOwnerCardinality851 ActualInnerUnionReserve851
 ActualSignedWickAssignmentRead851
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
variable {Y Seed F B C K A H Fr De Tag Pr γ ι κ χ Out SK:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
 [Fintype γ][Fintype ι][DecidableEq ι][Fintype κ][Fintype χ][LinearOrder Out][Fintype Out][Fintype SK]
variable {n:ℕ}{O:Fin n→Type}[∀i,Fintype (O i)]{PT:(i:Fin n)→SK→Type}[∀i j,Fintype (PT i j)]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (W:ActualWickValues (Z:=ι→ℝ) (Out:=Out) (O:=O) (PT:=PT))
local instance b7PrimitiveOwnerDecEq:DecidableEq (originalFullSeedComponent851 G.sites G.r):=Classical.decEq _
variable (Owners:Finset (originalFullSeedComponent851 G.sites G.r))

abbrev ActualOldNativeAssignmentPrimitive432
    (γ κ:Type)(n:ℕ)(Owners:Finset (originalFullSeedComponent851 G.sites G.r)):Type:=
  (↥Owners)⊕(γ⊕(κ⊕(Unit⊕(Fin n⊕Unit))))

def actualOldNativeAssignmentPrimitiveValue432
    (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(d:ActualSelectedSlotAssignment432 W)
    (z:ι→ℝ):ActualOldNativeAssignmentPrimitive432 G γ κ n Owners→ℂ
  | .inl owner=>
    (∏l∈originalFullMandatoryQueries851 G.sites G.r G.kind G.anchors owner.val,actualMandatoryValue G V β l z)*
    (∏l∈originalFullFrozenFor851 G.sites G.r G.frozen G.fsite owner.val,actualFrozenValue V l z)
  | .inr (.inl g)=>ratio g z
  | .inr (.inr (.inl j))=>actualOldNativeRareRowFactor432 e R j z
  | .inr (.inr (.inr (.inl _)))=>W.scalar z
  | .inr (.inr (.inr (.inr (.inl i))))=>
    actualAssignedCoeff (W.openCoeff z) (fun i j=>W.pairCoeff z i (W.key j)) W.h i (d i)
  | .inr (.inr (.inr (.inr (.inr _))))=>score z

theorem actualOldNativeAssignmentPrimitiveProduct432
    (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(out:Finset Out)(d:ActualSelectedSlotAssignment432 W)(z:ι→ℝ):
    actualLocalSelectedAssignmentPayload432 G V W Owners β ratio score e R out d z=
      actualOldNativeWickStaticAssignmentSign432 W.target out d*
      ∏q:ActualOldNativeAssignmentPrimitive432 G γ κ n Owners,
        actualOldNativeAssignmentPrimitiveValue432 G V W Owners β ratio score e R d z q:=by
  classical
  rw [actualOldNativeLocalAssignmentScalarFactors432]
  unfold ActualOldNativeAssignmentPrimitive432
  simp only [Fintype.prod_sum_type,actualOldNativeAssignmentPrimitiveValue432,Fintype.prod_unique]
  unfold actualLocalAssignmentOwnerProduct432
  rw [Finset.prod_coe_sort (s:=Owners) (f:=fun owner=>
    (∏l∈originalFullMandatoryQueries851 G.sites G.r G.kind G.anchors owner,actualMandatoryValue G V β l z)*
    (∏l∈originalFullFrozenFor851 G.sites G.r G.frozen G.fsite owner,actualFrozenValue V l z))]
  ring
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeAssignmentPrimitiveProduct432
