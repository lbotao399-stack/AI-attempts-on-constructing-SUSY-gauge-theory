import SelectedSector.Common
import D4Bridge.ChiralGround

/-! Insert the actual zero-energy projection between opposite closed
vectors on the common carrier, with no isolated zero or pure vacuum.
The bounded-band argument follows D4Bridge.ChiralGround. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

open NativeSchwartz
variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι} [MeasurableSpace Λ]


theorem crossed_band (g : IsTranslationGenerator S 0 (F.susy.P 0))
    {y : S.resolution.smooth} (hy : ∀ i, F.susy.bar i y = 0)
    {z : H} (hz : z ∈ leftKernel F.susy) (hw : (y:H) - z ∈ (leftKernel F.susy)ᗮ)
    {e : ℝ} (he : 0 ≤ e) : S.cut e z = S.cut 0 z := by
  let u := g.cutoff.core he z
  have hu : ∀ i, F.susy.Q i u = 0 := left_cut F.susy g.cutoff he hz
  have hp : ∀ i, F.susy.Q i (F.susy.P 0 u) = 0 := by
    intro i
    rw [← Module.End.mul_apply,← (F.susy.commQ 0 i).eq,Module.End.mul_apply,hu,map_zero]
  have h := (Submodule.mem_orthogonal _ _).mp hw _ (left_mem F.susy hp)
  rw [inner_sub_right,sub_eq_zero] at h
  have hf : S.cut e (F.susy.P 0 u) = (F.susy.P 0 u : H) := by
    rw [g.cutoff.reduce e he]
    exact congrArg (fun w => (F.susy.P 0 w : H)) (Subtype.ext (g.cutoff.core_fixed he z))
  have h0 : F.susy.P 0 u = 0 := by
    apply zero_chiral_energy F.susy
    change ⟪(F.susy.P 0 u : H),S.cut e z⟫_ℂ = 0
    rw [← (S.cut_band e).hermitian,hf,← h]
    exact crossed_energy F.susy hu hy
  apply S.cut_kernel he
  have hcut : S.HP e * S.cut e = S.HP e := by
    have hc : Commute (S.HP e) (S.cut e) := S.cut_comm (firstMoment_bounded e) e
    rw [hc.eq,S.cut_HP,min_self]
  have ht : S.HP e u = S.HP e z := congrArg (fun A : H →L[ℂ] H => A z) hcut
  rw [← ht,← g.energy e he u,h0,Submodule.coe_zero,map_zero]

theorem crossed (g : IsTranslationGenerator S 0 (F.susy.P 0))
    {x y : S.resolution.smooth} (hx : ∀ i, F.susy.Q i x = 0)
    (hy : ∀ i, F.susy.bar i y = 0) :
    ⟪(x:H),(y:H)⟫_ℂ = ⟪(x:H),S.cut 0 y⟫_ℂ := by
  let K := leftKernel F.susy
  have hk' : IsClosed (K : Set H) := Submodule.isClosed_orthogonal _
  letI : CompleteSpace K := hk'.completeSpace_coe
  let z : H := K.orthogonalProjection (y:H)
  have hz : z ∈ K := (K.orthogonalProjection (y:H)).property
  have hw : (y:H) - z ∈ Kᗮ := K.sub_orthogonalProjection_mem_orthogonal _
  have hf : z = S.cut 0 z := by
    apply tendsto_nhds_unique (S.cut_tendsto z)
    exact tendsto_const_nhds.congr' (Eventually.of_forall (fun n =>
      (crossed_band g hy hz hw (show 0 ≤ (n:ℝ) by positivity)).symm))
  have hk (v : S.resolution.smooth) (h : ∀ i, F.susy.Q i v = 0) :
      ⟪(v:H),(y:H)⟫_ℂ = ⟪(v:H),z⟫_ℂ := by
    have hh := (Submodule.mem_orthogonal _ _).mp hw _ (left_mem _ h)
    rwa [inner_sub_right,sub_eq_zero] at hh
  let w := (S.input 0).includeBand (x:H)
  have hQ := fun i => (actualCommonGround_charge (F:=F) g.cutoff w
    ((S.cut_band 0).idem (x:H)) i).1
  rw [hk x hx,← (S.cut_band 0).hermitian]
  change _ = ⟪(w:H),(y:H)⟫_ℂ
  rw [hk w hQ]
  exact (congrArg (fun v => ⟪(x:H),v⟫_ℂ) hf).trans
    ((S.cut_band 0).hermitian _ _).symm

def Closed (F : ContinuumFields S.resolution ι) (X : CoreField S.resolution.smooth) : Prop :=
  ∀ i x, F.susy.bar i (X.act x) = X.act (F.susy.bar i x)

theorem Closed.insert {X Y : CoreField S.resolution.smooth}
    (g : IsTranslationGenerator S 0 (F.susy.P 0)) (a : Closed F X) (b : Closed F Y)
    {u v : S.resolution.smooth} (hu : S.cut 0 u = u) (hv : S.cut 0 v = v) :
    ⟪(u:H),(X.act (Y.act v):H)⟫_ℂ = ⟪(X.back u:H),S.cut 0 (Y.act v)⟫_ℂ := by
  have hq (i : Fin 2) : F.susy.Q i (X.back u) = 0 := by
    apply ext_inner_right ℂ
    intro w
    have hf (x y : S.resolution.smooth) : ⟪X.back x,y⟫_ℂ = ⟪x,X.act y⟫_ℂ :=
      X.reverse.formal x y
    rw [F.susy.adj,hf,← a,← F.susy.adj,
      (actualCommonGround_charge (F:=F) g.cutoff u hu i).1,inner_zero_left,inner_zero_left]
  have hb (i : Fin 2) : F.susy.bar i (Y.act v) = 0 := by
    rw [b,(actualCommonGround_charge (F:=F) g.cutoff v hv i).2,map_zero]
  exact (X.reverse.formal u (Y.act v)).symm.trans (crossed g hq hb)

#print axioms XuGap.SelectedSector.crossed_band
#print axioms XuGap.SelectedSector.crossed
#print axioms XuGap.SelectedSector.Closed
#print axioms XuGap.SelectedSector.Closed.insert
end XuGap.SelectedSector
