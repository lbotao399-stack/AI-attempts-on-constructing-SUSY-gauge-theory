import Step05ActualBareProfileGlobalLipschitz432
import Mathlib.Tactic

/-! Actual finite Hilbert-Schmidt vector realization of the two literal
radial matrix caps. The threshold may shrink; C is independent of it. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator
variable {N:ℕ+}

abbrev ActualBareCoreSiteVector432:=EuclideanSpace ℂ (ActualSpinColor×ActualSpinColor)
def actualBareCoreSiteVector432 (A:Paper.FieldOp N)(x y:Paper.Lattice N):
    ActualBareCoreSiteVector432:=
  WithLp.toLp 2 (fun p=>A (x,p.1.1,p.1.2) (y,p.2.1,p.2.2))

theorem actualBareCoreSiteVectorSq432 (A:Paper.FieldOp N)(x y:Paper.Lattice N):
    ‖actualBareCoreSiteVector432 A x y‖^2=actualSiteBlockHSsq A x y:=by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  rfl

theorem actualBareCoreSiteVectorSub432 (A B:Paper.FieldOp N)(x y:Paper.Lattice N):
    actualBareCoreSiteVector432 A x y-actualBareCoreSiteVector432 B x y=
      actualBareCoreSiteVector432 (A-B) x y:=by
  ext p
  rfl

theorem actualBareCoreSiteVectorCap432 (k:ℕ)(A:Paper.FieldOp N)(x y:Paper.Lattice N)
    (hscale:0<actualBareBlockScale k):
    actualBareCoreSiteVector432 (actualCappedMatrixBlocks k A) x y=
      actualBareRadialCapVector432 (Real.sqrt (actualBareBlockScale k))
        (actualBareCoreSiteVector432 A x y):=by
  unfold actualBareRadialCapVector432
  rw [actualBareCoreSiteVectorSq432,Real.sq_sqrt hscale.le]
  ext p
  rfl

theorem actualBareCoreCappedMatrixBlocksEntryDelta432 :
    ∃ C:ℝ,0≤C ∧ ∀ (N:ℕ+) (k:ℕ) (A B:Paper.FieldOp N) (p q:Paper.Component N),
      ‖actualCappedMatrixBlocks k A p q-actualCappedMatrixBlocks k B p q‖≤
        C*‖A-B‖:=by
  obtain ⟨C,hC,hLip⟩:=actualBareRadialCapUniformDelta432 (E:=ActualBareCoreSiteVector432)
  refine ⟨12*C,by positivity,?_⟩
  intro N k A B p q
  have hs:0<actualBareBlockScale k:=by unfold actualBareBlockScale actualBareSignRho; positivity
  let x:=p.1
  let y:=q.1
  let u:=actualBareCoreSiteVector432 A x y
  let v:=actualBareCoreSiteVector432 B x y
  let g:=actualBareCoreSiteVector432 (actualCappedMatrixBlocks k A) x y-
    actualBareCoreSiteVector432 (actualCappedMatrixBlocks k B) x y
  have h1:‖g‖≤C*‖u-v‖:=by
    dsimp [g,u,v]
    rw [actualBareCoreSiteVectorCap432 k A x y hs,actualBareCoreSiteVectorCap432 k B x y hs]
    exact hLip _ (Real.sqrt_pos.2 hs) _ _
  have h2:‖u-v‖≤12*‖A-B‖:=by
    dsimp [u,v]
    rw [actualBareCoreSiteVectorSub432]
    have h:=actualSiteBlockHSsq_le (A-B) x y
    rw [←actualBareCoreSiteVectorSq432] at h
    nlinarith [norm_nonneg (actualBareCoreSiteVector432 (A-B) x y),norm_nonneg (A-B)]
  have h3:=PiLp.norm_apply_le g ((p.2.1,p.2.2),(q.2.1,q.2.2))
  change ‖actualCappedMatrixBlocks k A p q-actualCappedMatrixBlocks k B p q‖≤‖g‖ at h3
  exact h3.trans (h1.trans ((mul_le_mul_of_nonneg_left h2 hC).trans_eq (by ring)))


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBareCoreCappedMatrixBlocksEntryDelta432
