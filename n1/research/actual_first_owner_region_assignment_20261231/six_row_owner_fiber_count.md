# Actual full six-row owner cardinalities for first compound hNum

Use literal `registeredFirstInput` in `ActualPhysicalRowMatrixRegistration432.lean` lines 175–220, not arbitrary F,B,C,K. It instantiates F=RegisteredFace (2N), B=RegisteredBond M, C=RegisteredFace M, K=RegisteredFirstComplement N M. Exact type aliases lines 17–21:
- RegisteredFace k = native Site k × HistTwo ; HistTwo=HistFace 2, 6 unoriented canonical positive two-axis labels (not 16 oriented seed indicators).
- RegisteredBond M = native Link M = Site M × Fin4.
- RegisteredComplement M = Site M × HistComplement × Fin3; HistComplement=HistDoubledTwo⊕HistThree, cardinal 12+4=16, thus 48 rows per output site.
- RegisteredFirstComplement N M = (Site N × HistComplement × Fin3) ⊕ RegisteredComplement M. First left complement is MID **not 2N**, right complement output. No multiplication by 16 hard parity in MID.

For exact native count type, `HistFace k` = subtype Finset (Fin4) card k. A direct equivalence with Fin k combinations, or `Fintype.card_finset_len`, gives 6,4 at k=2,3. Use actual aliases (no 16 faces substituted). For full original owner O, B_halo=actualOwnerBallUnion sites r O b; `H=4(2b+1)^4 m_owner` is a coarse-site cardinal bound since every actual projected seed incident list ≤4 and original native owner cover count. All native coordinates use actual siteEquiv with cut: F fine→Paper physical via cutFine, then hardMidParent (2x+1), then actual ordinary centered parent with cutN. MID complement uses actual native centered parent on its actual source coordinates (exact siteEquiv cut alignment). Output B,C,K right simply native output anchor (same cutM). Complete row location/negative-query halo may enlarge b (fixed C_Lr), but each counted raw row is assigned one true anchor; its actual set belongs to the halo. Bounds on row COUNT through existing compoundLabelOwnerCount and OwnerChildFiber card L⁴, not per fine-volume:

```
F scalar primitive anchors   ≤ 96 L⁴ H       (=16L⁴·6)
B scalar primitive anchors   ≤ 4 H
C scalar primitive anchors   ≤ 6 H
K physical complement rows   ≤ (48L⁴ + 48) H
FC selected affine coords    ≤ 576 L⁴ H      (=6 × first F)
BC selected affine coords    ≤ 12 H
CC coarse coords             ≤ 36 H
```

Original `ActualSixPhysicalRows851` six scalar functions fineEnergy p, noiseEnergy b, coarseEnergy q, mismatchEnergy q, complementEnergy k, defectEnergy q anchor at physical F/B/C/K, with color and two-component sums inside except K. Do not give separate owner-count price to every matrix coefficient: original row absolute envelope integrates internal column sums first. Exact hNum count for all six scalar row families if desired ≤[(96+48)L⁴ + 4 + 3·6 + 48] H=(144L⁴+70)H. This is conservative and keeps three separate true C families; defect written by coarse q only. No factor for the total lattice period or channel cardinal. Each actual orientation channel has the same rotated shape, own actual physical anchors and identical per-channel row-count upper envelope; aggregate via Σchannel w_h=1, not a cardinal count. Fine K startup actual connected masks separately counted from true changed support; determinant paired Γ counts distinct (fine×12), frozen link fine×4, likelihood output×5 per original ancillary, not confused with raw six rows.

Concrete source route:
1. `ActualFirstCompoundParentIncidence432-native-source-dec31.md`: hardMidParent_step plus actual source-site cut equivalence, compiled ordinary parentAdvanceNear. This charges all true projected incident endpoints (≤2 coarse radius around anchor).
2. `ActualCompoundOwnerAncestorCounts432.compoundLabelOwnerCount` on A reindexed actual owned RegisteredFace fine row set by (siteEquiv (2N) cutFine). Use subtype cross label equivalence (card preserved), and hA verified by actual rawOwned mask's own anchor not by numerical support. K MID owner count from actual native centered fiber (card L⁴), no hard extra. Output direct product with H. `ActualFirstCompoundOwnerAncillary432` exact source shows the fine count proof pattern. 
3. `OriginalActualTypedSeedGeometry851.olean`, `OriginalActualGeneratedAncillaryQueryCounts851.olean`, `OriginalActualSixPhysicalRows851.olean` exact generic geometry, old factor counts, and row evaluator already compiled. New first native compound fine/MID site mapping and row-count hA must be replayed separately. hNum actual scalar lower price still from #2236 Lemma10.3 and Cor10.4 each true row in same inner/annulus; this note supplies literal cardinal accounting, not those analytical estimates.

## Exact HistFace cardinal proof candidate

Literal `ActualHardTwoDiagonalHistorySymbol432.lean` line15 `abbrev HistFace (r:ℕ):={I:Finset (Fin 4)//I.card=r}`. Use Finset.powersetCard rather than enumerating orientation labels. Mathlib `Finset.card_powersetCard` exact source line212. Candidate:
```lean
noncomputable def histFaceEquivPowersetCard (r:ℕ) :
    HistFace r ≃ ((Finset.univ : Finset (Fin 4)).powersetCard r) where
  toFun x := ⟨x.1,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,x.2⟩⟩
  invFun x := ⟨x.1,(Finset.mem_powersetCard.mp x.2).2⟩
  left_inv x := rfl
  right_inv x := rfl

theorem histFaceCard (r:ℕ) : Fintype.card (HistFace r) = Nat.choose 4 r := by
  rw [Fintype.card_congr (histFaceEquivPowersetCard r),Fintype.card_coe,
    Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

theorem histComplementCard : Fintype.card HistComplement = 16 := by
  change Fintype.card ((HistFace 2 ⊕ HistFace 2) ⊕ HistFace 3) = 16
  rw [Fintype.card_sum,Fintype.card_sum,histFaceCard,histFaceCard,histFaceCard]
  decide
```
This is exact combinatoric source only. If final `rw` already normalizes repeated occurrences, replace by `simp [histFaceCard, Fintype.card_sum]` then `decide`, or `simp only [Fintype.card_sum,histFaceCard]; decide`. No native replay yet.
