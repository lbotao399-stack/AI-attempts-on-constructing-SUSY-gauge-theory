import ActualOldRegisteredSixEnergyStructuralReads432

/-! Exact original structural omission: numerical zero can never
prune a possible label, but absence of every true retained
endpoint/lift makes physical coefficient identically zero.
No field-dependent selection. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
noncomputable section
open scoped BigOperators Matrix
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualOldSameLevelStructuralZero432{A B:Type}(F:FlatSymbol A B)
    (U:Config n)(R:ℕ)(x y:Site n)(a:A)(b:B)(ca cb:Fin 3)
    (h:¬actualOldSameLevelPossible432 R x y):
    actualCanonicalGaugeCoefficient F U R x y a b ca cb=0:=by
  classical
  unfold actualCanonicalGaugeCoefficient
  apply Finset.sum_eq_zero
  intro u _
  dsimp
  rw [if_neg (fun hc=>h ⟨u,hc⟩)]

theorem actualOldMixedStructuralZero432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(U:Config n)(R:ℕ)(x:Site n)(y:Site m)
    (a b:HistDoubledTwo)(ca cb:Fin 3)(h:¬actualOldMixedPossible432 step R x y):
    registeredOrdinaryMf S step c U R x y a b ca cb=0:=by
  classical
  unfold registeredOrdinaryMf
  apply Finset.sum_eq_zero
  intro u _
  dsimp
  split
  · rename_i hhit
    unfold actualOrdinaryMfPhysicalPath actualPrescribedGaugePathCoefficient
    rw [if_neg (fun hp=>h ⟨u,hhit,hp⟩)]
  · rfl

theorem actualOldRegisteredMStructuralZero432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(U Ubar:Config n)(W:Config m)
    (Q:RegisteredBond m→SU2)(R:ℕ)(a:InputRow (RegisteredFace n) (RegisteredBond m))
    (q:CC (RegisteredFace m))(h:¬actualOldMStructural432 step R a q):
    (registeredOrdinaryInput S step row v U Ubar W Q R).M a q=0:=by
  cases a with
  | inl p=>exact actualOldMixedStructuralZero432 S step row Ubar R p.1.1 q.1.1
      _ _ p.2.2 q.2.2 h
  | inr b=>exact actualOldSameLevelStructuralZero432 _ W (R/step.L) b.1.1 q.1.1
      _ _ b.2 q.2.2 h

theorem actualOldRegisteredNStructuralZero432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(U Ubar:Config n)(W:Config m)
    (Q:RegisteredBond m→SU2)(R:ℕ)(k:RegisteredComplement m)(q:CC (RegisteredFace m))
    (h:¬actualOldNStructural432 step R k q):
    (registeredOrdinaryInput S step row v U Ubar W Q R).N k q=0:=by
  exact actualOldSameLevelStructuralZero432 _ W (R/step.L) k.1 q.1.1
    _ _ k.2.2 q.2.2 h

end
end Step17Source.Occupied.Marked
