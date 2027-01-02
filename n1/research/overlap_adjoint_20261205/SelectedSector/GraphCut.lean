import XuGap.ResolventStep
import XuGap.ActualPresectorChargeCut

/-! Identify the actual closed graph and its adjoint by testing
on all finite energy cuts. No boundedness of the uncut field. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {d e : ℝ}
variable {G : Module.End ℂ S.resolution.smooth} (r : EnergyCut G S.cut)
    (A : CoreField S.resolution.smooth) {x y : H}

theorem graph_unique (B : FieldGraph H) {z : H} (h : B.Rel x y) (k : B.Rel x z) :
    y = z := by
  apply sub_eq_zero.mp
  have h₁ : B.Rel (x-x) (y-z) := B.space.sub_mem h k
  rw [sub_self] at h₁
  exact B.single _ h₁

theorem graph_cut
    (hc : ∀ {e : ℝ} (he : 0 ≤ e) (v : S.resolution.smooth),
      S.cut e (A.act v:H) = (A.act (r.core he v):H))
    (h : (A.closure S.resolution.dense).Rel x y) (he : 0 ≤ e) :
    (A.act (r.core he x):H) = S.cut e y := by
  have h₁ := A.reduces S.resolution.dense (U:=S.cut e) (V:=S.cut e)
    (fun v => ⟨r.core he v,rfl,(hc he v).symm⟩) x y h
  exact graph_unique _ (A.closure_act S.resolution.dense (r.core he x)) h₁

theorem adjoint_cut
    (hc : ∀ {e : ℝ} (he : 0 ≤ e) (v : S.resolution.smooth),
      S.cut e (A.act v:H) = (A.act (r.core he v):H))
    (h : (A.closure S.resolution.dense).Dual x y) (he : 0 ≤ e) :
    (A.back (r.core he x):H) = S.cut e y := by
  apply sub_eq_zero.mp
  apply S.resolution.dense.eq_zero_of_inner_left (𝕜:=ℂ)
  intro v
  apply inner_eq_zero_symm.mp
  rw [inner_sub_right,sub_eq_zero,←A.formal]
  change ⟪(A.act v:H),S.cut e x⟫_ℂ = ⟪(v:H),S.cut e y⟫_ℂ
  rw [←(S.cut_band e).hermitian,←(S.cut_band e).hermitian,hc he]
  exact h _ _ (A.closure_act _ (r.core he v))

theorem adjoint_graph
    (hc : ∀ {e : ℝ} (he : 0 ≤ e) (v : S.resolution.smooth),
      S.cut e (A.act v:H) = (A.act (r.core he v):H))
    (hb : ∀ {e : ℝ} (he : 0 ≤ e) (v : S.resolution.smooth),
      S.cut e (A.back v:H) = (A.back (r.core he v):H)) :
    (A.closure S.resolution.dense).Dual x y ↔
    (A.reverse.closure S.resolution.dense).Rel x y := by
  constructor
  · intro h
    apply FieldGraph.limit_pair _ (S.cut_tendsto x) (S.cut_tendsto y)
    intro n
    rw [←adjoint_cut r A hc h (Nat.cast_nonneg n)]
    exact A.reverse.closure_act _ (r.core (Nat.cast_nonneg n) x)
  intro h v w hv
  have hi (n : ℕ) : ⟪w,S.cut n x⟫_ℂ = ⟪v,S.cut n y⟫_ℂ := by
    rw [←graph_cut r A.reverse hb h (Nat.cast_nonneg n)]
    exact A.closure_back _ (r.core (Nat.cast_nonneg n) x) v w hv
  apply tendsto_nhds_unique ((tendsto_const_nhds (x:=w)).inner (𝕜:=ℂ) (S.cut_tendsto x))
  exact ((tendsto_const_nhds (x:=v)).inner (𝕜:=ℂ) (S.cut_tendsto y)).congr'
    (Eventually.of_forall fun n => (hi n).symm)

#print axioms XuGap.SelectedSector.graph_unique
#print axioms XuGap.SelectedSector.graph_cut
#print axioms XuGap.SelectedSector.adjoint_cut
#print axioms XuGap.SelectedSector.adjoint_graph
end XuGap.SelectedSector
