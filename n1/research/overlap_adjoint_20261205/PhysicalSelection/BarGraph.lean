import PhysicalSelection.FluxGraph
import XuGap.ActualCommonRNContinuumFields

/-! Second primary chirality, keeping the adjoint on the bra. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2600000
variable {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup U] [Module ℂ U] {J : JointSpectrum H}
    (K : OriginalU11RawFlux851 (V := U) J)
local notation "D" => J.resolution.smooth


theorem flux_bar_matrix (M N : H →L[ℂ] H) (i : Fin 2) (p : Bool)
    (h : ∀ (u v : U),
      (if p then ⟪(K.read (K.q i u):H),M (K.read v)⟫_ℂ + ⟪(K.read u:H),M (K.read (K.bar i v))⟫_ℂ
      else ⟪(K.read (K.q i u):H),M (K.read v)⟫_ℂ - ⟪(K.read u:H),M (K.read (K.bar i v))⟫_ℂ) =
        ⟪(K.read u:H),N (K.read v)⟫_ℂ) (x y : D) :
    (if p then ⟪(originalRawQ851 J K i x:H),M y⟫_ℂ + ⟪(x:H),M (originalRawBar851 J K i y)⟫_ℂ
      else ⟪(originalRawQ851 J K i x:H),M y⟫_ℂ - ⟪(x:H),M (originalRawBar851 J K i y)⟫_ℂ) =
        ⟪(x:H),N y⟫_ℂ := by
  obtain ⟨u,hu⟩ := originalU11JointApprox851 J K.graphDense x
  obtain ⟨v,hv⟩ := originalU11JointApprox851 J K.graphDense y
  have fa := flux_identity hu
  have fb := flux_identity hv
  have ga : Tendsto (fun n => (originalRawQ851 J K i (u n).val:H)) atTop
      (𝓝 (originalRawQ851 J K i x:H)) := flux_approx hu ((K.wordFlux J).qReg i)
  have gb : Tendsto (fun n => (originalRawBar851 J K i (v n).val:H)) atTop
      (𝓝 (originalRawBar851 J K i y:H)) := flux_approx hv ((K.wordFlux J).bReg i)
  have l := ga.inner (𝕜 := ℂ) ((M.continuous.tendsto _).comp fb)
  have r := fa.inner (𝕜 := ℂ) ((M.continuous.tendsto _).comp gb)
  have s := fa.inner (𝕜 := ℂ) ((N.continuous.tendsto _).comp fb)
  cases p
  · refine tendsto_nhds_unique_of_eventuallyEq (l.sub r) s (Eventually.of_forall fun n => ?_)
    obtain ⟨a,ha⟩ := (u n).property
    obtain ⟨b,hb⟩ := (v n).property
    simp only [Function.comp_apply,← ha,← hb,originalRawBar_read851,originalRawQ_read851]
    exact h a b
  · refine tendsto_nhds_unique_of_eventuallyEq (l.add r) s (Eventually.of_forall fun n => ?_)
    obtain ⟨a,ha⟩ := (u n).property
    obtain ⟨b,hb⟩ := (v n).property
    simp only [Function.comp_apply,← ha,← hb,originalRawBar_read851,originalRawQ_read851]
    exact h a b


def SmoothHeatWard (X Y : OriginalU06HeatFamily851 J)
    (q b : Module.End ℂ D) (p : Bool) : Prop :=
  ∀ (n : ℕ) (u v : D),
    ⟪(u:H),Y.matrix (originalWordHeatTime851 n) v⟫_ℂ =
    ⟪(b u:H),X.matrix (originalWordHeatTime851 n) v⟫_ℂ -
    actualRNFieldParityScalar p * ⟪(u:H),X.matrix (originalWordHeatTime851 n) (q v)⟫_ℂ

theorem primary_smooth_ward (X Y : OriginalU06HeatFamily851 J) (p : Bool) (i : Fin 2)
    (h : originalU11PointHeatMatrix851 K X Y p (K.q i) (K.bar i)) :
    SmoothHeatWard X Y (originalRawQ851 J K i) (originalRawBar851 J K i) p := by
  intro n u v
  have e := flux_matrix K (X.matrix (originalWordHeatTime851 n)) (Y.matrix (originalWordHeatTime851 n))
    i p (fun a b => by simpa only [neg_zero,J.move_zero,ContinuousLinearMap.one_apply] using h n 0 b a) u v
  cases p <;> simpa [actualRNFieldParityScalar] using e.symm

theorem secondary_smooth_ward (X Y : OriginalU06HeatFamily851 J) (p : Bool) (i : Fin 2)
    (h : originalU11PointHeatMatrix851 K X Y p (K.bar i) (K.q i)) :
    SmoothHeatWard X Y (originalRawBar851 J K i) (originalRawQ851 J K i) p := by
  intro n u v
  have e := flux_bar_matrix K (X.matrix (originalWordHeatTime851 n)) (Y.matrix (originalWordHeatTime851 n))
    i p (fun a b => by simpa only [neg_zero,J.move_zero,ContinuousLinearMap.one_apply] using h n 0 b a) u v
  cases p <;> simpa [actualRNFieldParityScalar] using e.symm

omit [CompleteSpace H] in
theorem SmoothHeatWard.neg {X Y Z : OriginalU06HeatFamily851 J} {q b : Module.End ℂ D} {p : Bool}
    (h : SmoothHeatWard X Y q b p)
    (e : ∀ n, Z.matrix (originalWordHeatTime851 n) = -Y.matrix (originalWordHeatTime851 n)) :
    SmoothHeatWard X Z (-q) (-b) p := by
  intro n u v
  simp only [e,ContinuousLinearMap.neg_apply,LinearMap.neg_apply,Submodule.coe_neg,map_neg,
    inner_neg_left,inner_neg_right,h n u v,mul_neg]
  abel

#print axioms XuGap.NativeSchwartz.flux_bar_matrix
#print axioms XuGap.NativeSchwartz.SmoothHeatWard
#print axioms XuGap.NativeSchwartz.primary_smooth_ward
#print axioms XuGap.NativeSchwartz.secondary_smooth_ward
#print axioms XuGap.NativeSchwartz.SmoothHeatWard.neg
end XuGap.NativeSchwartz
