import Step05ActualBareProfileGlobalLipschitz432
import ActualOccupiedBandGroupedError432
import Mathlib.Tactic

/-! Actual finite Hilbert-Schmidt vector realization of the two literal
radial matrix caps. The threshold may shrink; C is independent of it. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator
variable {N:ℕ+}

abbrev ActualSiteBlockVector432:=EuclideanSpace ℂ (ActualSpinColor×ActualSpinColor)
def actualSiteBlockVector432 (A:Paper.FieldOp N)(x y:Paper.Lattice N):
    ActualSiteBlockVector432:=
  WithLp.toLp 2 (fun p=>A (x,p.1.1,p.1.2) (y,p.2.1,p.2.2))

theorem actualSiteBlockVectorSq432 (A:Paper.FieldOp N)(x y:Paper.Lattice N):
    ‖actualSiteBlockVector432 A x y‖^2=actualSiteBlockHSsq A x y:=by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  rfl

theorem actualSiteBlockVectorSub432 (A B:Paper.FieldOp N)(x y:Paper.Lattice N):
    actualSiteBlockVector432 A x y-actualSiteBlockVector432 B x y=
      actualSiteBlockVector432 (A-B) x y:=by
  ext p
  rfl

theorem actualSiteBlockVectorCap432 (k:ℕ)(A:Paper.FieldOp N)(x y:Paper.Lattice N)
    (hscale:0<actualBareBlockScale k):
    actualSiteBlockVector432 (actualCappedMatrixBlocks k A) x y=
      actualBareRadialCapVector432 (Real.sqrt (actualBareBlockScale k))
        (actualSiteBlockVector432 A x y):=by
  unfold actualBareRadialCapVector432
  rw [actualSiteBlockVectorSq432,Real.sq_sqrt hscale.le]
  ext p
  rfl

theorem actualCappedMatrixBlocksEntryDelta432 :
    ∃ C:ℝ,0≤C ∧ ∀ (N:ℕ+) (k:ℕ) (A B:Paper.FieldOp N) (p q:Paper.Component N),
      ‖actualCappedMatrixBlocks k A p q-actualCappedMatrixBlocks k B p q‖≤
        C*‖A-B‖:=by
  obtain ⟨C,hC,hLip⟩:=actualBareRadialCapUniformDelta432 (E:=ActualSiteBlockVector432)
  refine ⟨12*C,by positivity,?_⟩
  intro N k A B p q
  have hs:0<actualBareBlockScale k:=by unfold actualBareBlockScale actualBareSignRho; positivity
  let x:=p.1
  let y:=q.1
  let u:=actualSiteBlockVector432 A x y
  let v:=actualSiteBlockVector432 B x y
  let g:=actualSiteBlockVector432 (actualCappedMatrixBlocks k A) x y-
    actualSiteBlockVector432 (actualCappedMatrixBlocks k B) x y
  have h1:‖g‖≤C*‖u-v‖:=by
    dsimp [g,u,v]
    rw [actualSiteBlockVectorCap432 k A x y hs,actualSiteBlockVectorCap432 k B x y hs]
    exact hLip _ (Real.sqrt_pos.2 hs) _ _
  have h2:‖u-v‖≤12*‖A-B‖:=by
    dsimp [u,v]
    rw [actualSiteBlockVectorSub432]
    have h:=actualSiteBlockHSsq_le (A-B) x y
    rw [←actualSiteBlockVectorSq432] at h
    nlinarith [norm_nonneg (actualSiteBlockVector432 (A-B) x y),norm_nonneg (A-B)]
  have h3:=PiLp.norm_apply_le g ((p.2.1,p.2.2),(q.2.1,q.2.2))
  change ‖actualCappedMatrixBlocks k A p q-actualCappedMatrixBlocks k B p q‖≤‖g‖ at h3
  exact h3.trans (h1.trans ((mul_le_mul_of_nonneg_left h2 hC).trans_eq (by ring)))

abbrev ActualBandColorVector432:=EuclideanSpace ℂ (Fin 3×Fin 3)
def actualBandColorVector432 (A:Matrix (Fin 3) (Fin 3) ℂ):ActualBandColorVector432:=
  WithLp.toLp 2 (fun p=>A p.1 p.2)

theorem actualBandColorVectorSq432 (A:Matrix (Fin 3) (Fin 3) ℂ):
    ‖actualBandColorVector432 A‖^2=actualBandColorHSsq A:=by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  rfl

theorem actualBandColorVectorSub432 (A B:Matrix (Fin 3) (Fin 3) ℂ):
    actualBandColorVector432 A-actualBandColorVector432 B=
      actualBandColorVector432 (A-B):=by
  ext p
  rfl

theorem actualBandCappedDifferenceVector432 (U:Paper.GaugeField N)(x:Paper.Lattice N)
    (η K:ℝ)(p:ActualOccupiedTwoBandPaths)(hη:0<η)(hK:0<K):
    actualBandColorVector432 (actualBandCappedDifference U x η K p)=
      actualBareRadialCapVector432 (K*η*(1+(actualBandJoinedRoute p).length)^2)
        (actualBandColorVector432 (actualBandColorDifference U x p)):=by
  unfold actualBareRadialCapVector432
  rw [actualBandColorVectorSq432]
  ext a
  rfl

theorem actualBandCappedDifferenceEntryDelta432 :
    ∃ C:ℝ,0≤C ∧ ∀ (N:ℕ+) (U V:Paper.GaugeField N)(x:Paper.Lattice N)
      (η K:ℝ)(p:ActualOccupiedTwoBandPaths)(a b:Fin 3),0<η→0<K→
      ‖actualBandCappedDifference U x η K p a b-
        actualBandCappedDifference V x η K p a b‖≤
        C*‖actualBandColorVector432
          (actualBandColorDifference U x p-actualBandColorDifference V x p)‖:=by
  obtain ⟨C,hC,hLip⟩:=actualBareRadialCapUniformDelta432 (E:=ActualBandColorVector432)
  refine ⟨C,hC,?_⟩
  intro N U V x η K p a b hη hK
  let g:=actualBandColorVector432 (actualBandCappedDifference U x η K p)-
    actualBandColorVector432 (actualBandCappedDifference V x η K p)
  have h1:‖g‖≤C*‖actualBandColorVector432
      (actualBandColorDifference U x p-actualBandColorDifference V x p)‖:=by
    dsimp [g]
    rw [actualBandCappedDifferenceVector432 U x η K p hη hK,
      actualBandCappedDifferenceVector432 V x η K p hη hK,←actualBandColorVectorSub432]
    exact hLip _ (by positivity) _ _
  have h2:=PiLp.norm_apply_le g (a,b)
  exact h2.trans h1

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualCappedMatrixBlocksEntryDelta432
#print axioms Step17Source.Occupied.Marked.actualBandCappedDifferenceEntryDelta432
