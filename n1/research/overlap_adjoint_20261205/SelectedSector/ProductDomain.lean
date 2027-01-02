import SelectedSector.OrderNorm

/-! Domains of ordered products. The natural composition has
one additional condition, namely that the first charge is defined.
For two real charges the maximal product domains coincide in both
orders, and the two outputs have equal norm. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {G : Module.End ℂ S.resolution.smooth}
    {r : EnergyCut G S.cut} {A B : CoreField S.resolution.smooth}

theorem CutPreserving.domain (h : CutPreserving r A) (k : CutPreserving r B)
    (x z : H) :
    orderedGraph A B x z ↔ ((A.product B).closure S.resolution.dense).Rel x z ∧
      ∃ y, (B.closure S.resolution.dense).Rel x y := by
  constructor
  · rintro ⟨y,hb,ha⟩
    exact ⟨h.compose k hb ha,y,hb⟩
  rintro ⟨hz,y,hy⟩
  refine ⟨y,hy,(h.maximal y z).mpr ?_⟩
  intro e he
  rw [←(k.maximal x y).mp hy he]
  exact (h.product k).maximal x z |>.mp hz he

theorem swap_domain (h : CutPreserving r A) [CompleteSpace H]
    (heq : ∀ w : S.resolution.smooth, ‖A.act w‖ = ‖B.act w‖)
    {x z : H} (hz : (A.closure S.resolution.dense).Rel x z) :
    ∃ y, (B.closure S.resolution.dense).Rel x y ∧ ‖z‖ = ‖y‖ := by
  let v := fun n : ℕ => r.core (Nat.cast_nonneg (α:=ℝ) n) x
  have ht : Tendsto (fun n => (A.act (v n):H)) atTop (𝓝 z) := by
    apply (S.cut_tendsto z).congr'
    exact Eventually.of_forall fun n => (congrArg Subtype.val
      ((h.maximal x z).mp hz (Nat.cast_nonneg n))).symm
  have hb : CauchySeq (fun n => (B.act (v n):H)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε hε
    refine ⟨N,fun n hn m hm => ?_⟩
    have he := heq (v n - v m)
    rw [map_sub,map_sub] at he
    change ‖(A.act (v n):H) - (A.act (v m):H)‖ = ‖(B.act (v n):H) - (B.act (v m):H)‖ at he
    simpa only [dist_eq_norm,he] using hN n hn m hm
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hb
  have hv : Tendsto (fun n => (v n:H)) atTop (𝓝 x) := S.cut_tendsto x
  refine ⟨y,FieldGraph.limit_pair _ hv hy (fun n => B.closure_act _ (v n)),?_⟩
  exact tendsto_nhds_unique ht.norm (hy.norm.congr'
    (Eventually.of_forall fun n => (heq (v n)).symm))

#print axioms XuGap.SelectedSector.CutPreserving.domain
#print axioms XuGap.SelectedSector.swap_domain
end XuGap.SelectedSector
