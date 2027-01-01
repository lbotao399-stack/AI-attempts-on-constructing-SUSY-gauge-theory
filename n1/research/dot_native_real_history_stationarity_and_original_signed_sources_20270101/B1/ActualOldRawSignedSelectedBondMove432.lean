import ActualOldRawConnectorSignedObjectiveMove432

/-! Exact actual native old Q bond and its true original
success/fallback tag mode under a complete physical tag
bijection. Same actual RawPredictorGeometry and transformed
endpoint fields/frames; no independent optimizer. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualPredictorTrueMean851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G G':RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)
variable (U U':Config n)(α α':Site m→TagA)(β β':Link m→TagB)
variable (e e':Link m)(E:TagB≃TagB)(A B:SU2)(rev:Bool)
local notation "F"=>actualOldRawConnectorMove432 A B rev
variable (hX:∀k,rawConnector432 G' U' α' e' (E k)=F(rawConnector432 G U α e k))
variable (hw:∀k,rawBondWeight432 G' e' (E k)=rawBondWeight432 G e k)
variable (hδ:G.δQ≤1)(hδ':G'.δQ≤1)(hδeq:G'.δQ=G.δQ)

theorem actualOldRawBondObjectiveMove432(q:SU2):
    actualObjective (rawConnector432 G' U' α' e') (rawBondWeight432 G' e') (F q)=
      actualObjective (rawConnector432 G U α e) (rawBondWeight432 G e) q:=
  actualOldRawConnectorObjectiveMove432 E _ _ _ _ A B rev hX hw q

theorem actualOldRawBondOKMove432:
    rawBondOK432 G' U' α' e'↔rawBondOK432 G U α e:=by
  rw [rawBondOKActualCost432 G' U' α' e' hδ',rawBondOKActualCost432 G U α e hδ,hδeq]
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨F.symm q,?_⟩
    rw [←actualOldRawBondObjectiveMove432 G G' U U' α α' e e' E A B rev hX hw]
    simpa using hq
  · rintro ⟨q,hq⟩
    exact ⟨F q,by rw [actualOldRawBondObjectiveMove432 G G' U U' α α' e e' E A B rev hX hw];exact hq⟩

/-- The true normalized mean on success, and the literal
transformed original connector label on fallback, satisfy
the SAME stored link symmetry. No positivity assumption on
failure, and the same original hδ≤1 gives successful mean
nonzero. -/
theorem actualOldRawSelectedBondMove432(hTag:β' e'=E(β e)):
    rawSelectedBond432 G' U' α' β' hδ' e'=
      F(rawSelectedBond432 G U α β hδ e):=by
  classical
  have he:=actualOldRawBondOKMove432 G G' U U' α α' e e' E A B rev hX hw hδ hδ' hδeq
  by_cases h:rawBondOK432 G U α e
  · have h':rawBondOK432 G' U' α' e':=he.mpr h
    rw [rawSelectedBond432,dif_pos h',rawSelectedBond432,dif_pos h]
    exact actualOldRawNormalizedConnectorMove432 E _ _ _ _ A B rev hX hw
      (rawBondWeightUnit432 G e) (rawBondWeightUnit432 G' e')
      (rawBondOKNonzero432 G U α e hδ h)
      (rawBondOKNonzero432 G' U' α' e' hδ' h')
  · have h':¬rawBondOK432 G' U' α' e':=fun hp=>h(he.mp hp)
    rw [rawSelectedBond432,dif_neg h',rawSelectedBond432,dif_neg h,hTag]
    exact hX _

end
end XuGap.ActualOldReverseRawTaggedPredictor432
