import ActualOccupiedBareTranslatedCut432

/-! Actual old first bare sign group in translated AP cut.
Reuse literal native Wilson Strict locality, not a generic
locality axiom for a collapsed matrix. Complete 12-slot
T^k block uses all required row-near physical positive links;
radial cap does not enlarge it. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix YM.CF
open scoped Matrix Matrix.Norms.L2Operator BigOperators
noncomputable section
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+}{Read:Type}

theorem actualOldBareCutHStrict432(cut:Paper.Lattice N):
    YM.CF.Lat.Strict (fun V:Paper.GaugeField N=>actualBareCutH cut V) 1:=by
  simpa [actualBareCutH,Paper.hermitian_is] using YM.CF.Lat.Hlocal Paper.adjointHom cut

theorem actualOldBareCutSlackStrict432(cut:Paper.Lattice N):
    YM.CF.Lat.Strict (fun V:Paper.GaugeField N=>actualBareCutSlack cut V) 2:=by
  have hH:=actualOldBareCutHStrict432 cut
  have hT:YM.CF.Lat.Strict (fun V:Paper.GaugeField N=>
      (1:Paper.FieldOp N)-(1/256:ℝ) • (actualBareCutH cut V)^2) 2:=
    (YM.CF.Lat.Strict.unit 2).sb ((hH.powers 2).scale (1/256))
  exact hT

theorem actualOldBareCutCappedStrict432(cut:Paper.Lattice N)(k:ℕ):
    YM.CF.Lat.Strict (fun V:Paper.GaugeField N=>actualBareCutCappedPower cut V k) (k*2):=by
  have h:YM.CF.Lat.Strict (fun V:Paper.GaugeField N=>(actualBareCutSlack cut V)^k) (k*2):=
    (actualOldBareCutSlackStrict432 cut).powers k
  constructor
  · intro V p q hd
    unfold actualBareCutCappedPower actualCappedMatrixBlocks
    rw [h.stops V p q hd,mul_zero]
  · intro p q V V' hloc
    have he:actualSiteBlockHSsq ((actualBareCutSlack cut V)^k) p.1 q.1=
        actualSiteBlockHSsq ((actualBareCutSlack cut V')^k) p.1 q.1:=by
      unfold actualSiteBlockHSsq
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [h.localU (p.1,a.1,a.2) (q.1,b.1,b.2) V V' hloc]
    unfold actualBareCutCappedPower actualCappedMatrixBlocks
    rw [he,h.localU p q V V' hloc]

/-- Strict.localU requires both endpoints in the actual row ball.
The stored start of every such link belongs to actualMIDPhysicalHullRead.
The latter deliberately retains an enlarged two-endpoint physical
read ball. Paper.distance is literally native max separation. -/
theorem actualOldBareBlockReadAgreement432
    (A:Paper.GaugeField N→Paper.FieldOp N)(rad:ℕ)
    (hA:YM.CF.Lat.Strict A rad)(U V:Paper.GaugeField N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
    (x y:SpinSite N)
    (h:∀e∈actualMIDPhysicalHullRead rad x.1 y.1,U e=V e):
    (actualBarePhysicalBlockBank (A U) rad readMap stride a).coeff x y ()=
    (actualBarePhysicalBlockBank (A V) rad readMap stride a).coeff x y ():=by
  classical
  ext c d
  change A U (x.1,x.2,c) (y.1,y.2,d)=A V (x.1,x.2,c) (y.1,y.2,d)
  apply hA.localU (x.1,x.2,c) (y.1,y.2,d) U V
  intro e he _
  apply h
  unfold actualMIDPhysicalHullRead
  apply Finset.mem_toList.mpr
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,Or.inl ?_⟩
  have hdist:Paper.distance x.1 e.1≤rad:=he
  exact hdist.trans (Nat.le_add_right _ _)

/-- Identically zero far block labels can be excluded before
the complete support cover price. No zero test at a numerical chart. -/
theorem actualOldBareBlockFarZero432
    (A:Paper.GaugeField N→Paper.FieldOp N)(rad:ℕ)
    (hA:YM.CF.Lat.Strict A rad)(U:Paper.GaugeField N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
    (x y:SpinSite N)(h:rad<Paper.distance x.1 y.1):
    (actualBarePhysicalBlockBank (A U) rad readMap stride a).coeff x y ()=0:=by
  ext c d
  change A U (x.1,x.2,c) (y.1,y.2,d)=0
  exact hA.stops U _ _ h

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldBareCutCappedStrict432
#print axioms Step17Source.Occupied.Marked.actualOldBareBlockReadAgreement432
#print axioms Step17Source.Occupied.Marked.actualOldBareBlockFarZero432
