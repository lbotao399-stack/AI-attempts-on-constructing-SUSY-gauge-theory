import SelectedSector.Collision
import SelectedSector.Periodic

/-! Use the actual coefficient of one spatial member of the periodic
roster. Its outgoing charge is already controlled by the common
rotated measurements. Only the stabilizer defect needs testing. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} {P : Periodic A ξ ξP}
variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ} {Q bar : Fin 2 → Module.End ℂ W} {s : W}
    {I : Labels b q bar} {X : Sites} {a : OriginalRealCompactTest} {g : G}

def SpatialRow (P : Periodic A ξ ξP) (g : G) : Prop :=
  ∀ j, Tendsto (fun n => P.test.row n (A.defect (P.u g n)) j) atTop (𝓝 0)

omit [FiniteDimensional ℂ V] in
theorem SpatialRow.of_action (h : ∀ᶠ n in atTop, A.defect (A.act g (P.d n)) = 0) :
    SpatialRow P g := by
  have ht : Tendsto (fun n => A.defect (P.u g n)) atTop (𝓝 0) := by
    have hc := (A.defect.continuous_of_finiteDimensional.tendsto _).comp (P.rotate g)
    rw [map_zero] at hc
    apply hc.congr'
    filter_upwards [h] with n hn
    rw [Function.comp_apply,map_sub,hn,sub_zero]
  intro j
  have he := rows_converge P.test.row P.test.limit (fun x => tendsto_pi_nhds.mpr (P.test.fixed x))
  have hu : Tendsto (fun n => P.test.row n (A.defect (P.u g n))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (P.test.row n).le_opNorm _) ?_
    simpa only [norm_zero,mul_zero] using he.norm.mul ht.norm
  exact tendsto_pi_nhds.mp hu j

theorem SpatialRow.vanish (r : SpatialRow P g) (C : Common S F Λ) (B : Tags F Q bar)
    (I : Labels b q bar) (a : OriginalRealCompactTest) :
    Tendsto (fun n => B.compress a (I.now (P.u g n))) atTop (𝓝 0) := by
  have hc := (q.continuous_of_finiteDimensional.tendsto _).comp (P.rotate g)
  rw [map_zero] at hc
  have hu : Tendsto (fun n => q (P.u g n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,map_sub,sub_add_cancel,zero_add] using hc.add (P.closed g)
  apply A.vanish ((B.compress a).comp I.now) _ (P.u g) hu (P.test.zero _ r)
  intro y
  rw [LinearMap.comp_apply,I.first,B.kill C]

def Sites.middle (X : Sites) (n k : ℕ) : OriginalRealCompactTest :=
  probe 0 (narrow (X.positive n) k)

def Sites.anchor (X : Sites) (F : ContinuumFields S.resolution (Bool × W)) (s : W) : H :=
  ordered F (false,s) (X.first 0 0) (X.second 0 0)

def Sites.residual (X : Sites) (F : ContinuumFields S.resolution (Bool × W))
    (s : W) (I : Labels b q bar) (P : Periodic A ξ ξP) (g : G) (n k : ℕ) : H :=
  ordered F (false,s) (X.first n k) (X.second n k) - P.number g n • (F.vacuum:H) -
    single F (false,I.now (P.u g n)) (X.middle n k)

#print axioms XuGap.SelectedSector.SpatialRow
#print axioms XuGap.SelectedSector.SpatialRow.of_action
#print axioms XuGap.SelectedSector.SpatialRow.vanish
#print axioms XuGap.SelectedSector.Sites.middle
#print axioms XuGap.SelectedSector.Sites.anchor
#print axioms XuGap.SelectedSector.Sites.residual
end XuGap.SelectedSector
