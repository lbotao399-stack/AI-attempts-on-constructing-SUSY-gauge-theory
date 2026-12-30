import SelectedSector.GraphCut
import XuGap.LocalReadings

/-! Graph calculus for the common smooth invariant core. Invariance
under all nonnegative energy cuts is kept through ordered products.
The graph limit is taken only after forming a product or a sum. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {G : Module.End ℂ S.resolution.smooth}
    {r : EnergyCut G S.cut} {A B : CoreField S.resolution.smooth}

def CutPreserving (r : EnergyCut G S.cut) (A : CoreField S.resolution.smooth) : Prop :=
  ∀ ⦃e : ℝ⦄ (he : 0 ≤ e) (v : S.resolution.smooth),
    S.cut e (A.act v:H) = (A.act (r.core he v):H)

theorem CutPreserving.apply (h : CutPreserving r A) {e : ℝ} (he : 0 ≤ e)
    (v : S.resolution.smooth) : r.core he (A.act v) = A.act (r.core he v) :=
  Subtype.ext (h he v)

theorem CutPreserving.product (h : CutPreserving r A) (k : CutPreserving r B) :
    CutPreserving r (A.product B) := by
  intro e he v
  change S.cut e (A.act (B.act v)) = (A.act (B.act (r.core he v)) : H)
  rw [h he,k.apply he]

theorem CutPreserving.plus (h : CutPreserving r A) (k : CutPreserving r B) :
    CutPreserving r (A.plus B) := by
  intro e he v
  simp only [CoreField.plus,LinearMap.add_apply,Submodule.coe_add,map_add,h he,k he]

theorem CutPreserving.maximal (h : CutPreserving r A) (x y : H) :
    (A.closure S.resolution.dense).Rel x y ↔
      ∀ {e : ℝ} (he : 0 ≤ e), A.act (r.core he x) = r.core he y := by
  constructor
  · exact fun ha _ he => Subtype.ext (graph_cut r A (fun h₁ => h h₁) ha he)
  intro ha
  apply FieldGraph.limit_pair _ (S.cut_tendsto x) (S.cut_tendsto y)
  intro n
  have hk := A.closure_act S.resolution.dense (r.core (Nat.cast_nonneg n) x)
  rw [ha] at hk
  exact hk

theorem CutPreserving.compose (h : CutPreserving r A) (k : CutPreserving r B)
    {x y z : H} (hb : (B.closure S.resolution.dense).Rel x y)
    (ha : (A.closure S.resolution.dense).Rel y z) :
    ((A.product B).closure S.resolution.dense).Rel x z := by
  apply ((h.product k).maximal x z).mpr
  intro e he
  change A.act (B.act (r.core he x)) = _
  rw [(k.maximal _ _).mp hb he,(h.maximal _ _).mp ha he]

theorem CutPreserving.add (h : CutPreserving r A) (k : CutPreserving r B)
    {x y z : H} (ha : (A.closure S.resolution.dense).Rel x y)
    (hb : (B.closure S.resolution.dense).Rel x z) :
    ((A.plus B).closure S.resolution.dense).Rel x (y+z) := by
  apply ((h.plus k).maximal _ _).mpr
  intro e he
  change A.act (r.core he x) + B.act (r.core he x) = _
  rw [(h.maximal _ _).mp ha he,(k.maximal _ _).mp hb he,map_add]

#print axioms XuGap.SelectedSector.CutPreserving
#print axioms XuGap.SelectedSector.CutPreserving.apply
#print axioms XuGap.SelectedSector.CutPreserving.product
#print axioms XuGap.SelectedSector.CutPreserving.plus
#print axioms XuGap.SelectedSector.CutPreserving.maximal
#print axioms XuGap.SelectedSector.CutPreserving.compose
#print axioms XuGap.SelectedSector.CutPreserving.add
end XuGap.SelectedSector
