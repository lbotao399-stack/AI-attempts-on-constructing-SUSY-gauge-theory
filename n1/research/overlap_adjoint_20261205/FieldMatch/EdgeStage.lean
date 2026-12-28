import EdgeAxis

/-! # Removing the intermediate spectral cutoff on actual smeared words -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z w : ℂ} {X Y : Ops J.resolution.smooth}
    {G : Module.End ℂ J.resolution.smooth}
local notation "Oph" => H →L[ℂ] H

variable (hc : ∀ e, 0 ≤ e → J.cut e = s.P e) (hd : 0 < d)

def edgeStage (J : JointSpectrum H) (d : ℝ) (A B : Oph) (z : ℂ) :=
  J.cut d * A * edgeWave J z * B * J.cut d

theorem edge_column_cut (X : Ops J.resolution.smooth) (h : d ≤ e) :
    J.cut e * edgeColumn hc hd X = cutAt s e X * J.cut d := by
  have he := hd.trans_le h
  ext v
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,edgeColumn_apply,
    cutAt, dif_pos he, hc _ he.le]
  have k : s.cut.core he.le (J.cut d v) = s.cut.core hd.le v := by
    apply Subtype.ext
    change s.P e (J.cut d v) = s.P d v
    rw [← hc _ he.le, ← hc _ hd.le, ← ContinuousLinearMap.mul_apply,cut_right J h]
  change _ = s.P e (X.act (s.cut.core he.le (J.cut d v)) : H)
  rw [k]

theorem edge_row_cut (X : Ops J.resolution.smooth) (h : d ≤ e) :
    ContinuousLinearMap.adjoint (edgeColumn hc hd X.dagger) * J.cut e = J.cut d * cutAt s e X := by
  have he := hd.trans_le h
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right,
    ← (J.cut_band e).hermitian, ← ContinuousLinearMap.mul_apply,
    edge_column_cut hc hd X.dagger h,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply, ← (J.cut_band d).hermitian,word_matrix s he]
  rw [← inner_conj_symm,word_matrix s he, ← inner_conj_symm (s.cut.core he.le (J.cut d u))]
  rw [X.pair]

include hc in
theorem edge_cut_nested (X : Ops J.resolution.smooth) (hd : 0 < d) (h : d ≤ e) :
    J.cut d * cutAt s e X * J.cut d = cutAt s d X := by
  ext v
  rw [mul_assoc,← edge_column_cut hc hd X h,← mul_assoc,J.nested h,
    edge_column_cut hc hd X le_rfl, ContinuousLinearMap.mul_apply,cutAt,dif_pos hd]
  have hh : s.cut.core hd.le (J.cut d v) = s.cut.core hd.le v := by
    apply Subtype.ext
    change s.P d (J.cut d v) = s.P d v
    rw [← hc d hd.le,(J.cut_band d).idem]
  change s.P d (X.act (s.cut.core hd.le (J.cut d v)) : H) = _
  rw [hh]
  rfl

theorem edgeStage_eq (X Y : Ops J.resolution.smooth) (z : ℂ) (h : d ≤ e) :
    edgeStage J d (cutAt s e X) (cutAt s e Y) z =
      ContinuousLinearMap.adjoint (edgeColumn hc hd X.dagger) *
        ((J.cut e * edgeWave J z * J.cut e) * edgeColumn hc hd Y) := by
  rw [edgeStage,mul_assoc _ (cutAt s e Y),← edge_column_cut hc hd Y h,← edge_row_cut hc hd X h]
  simp only [mul_assoc]

theorem edgeStage_limit (X Y : Ops J.resolution.smooth) (hz : 0 ≤ z.re) (u : H) :
    Tendsto (fun j : ℕ => edgeStage J d (cutAt s j X) (cutAt s j Y) z u) atTop
      (𝓝 (edgeOrder hc hd X Y z u)) := by
  have hl := ((ContinuousLinearMap.adjoint (edgeColumn hc hd X.dagger)).continuous.tendsto _).comp
    ((edgeWave J z).continuous.tendsto _ |>.comp (J.cut_tendsto (edgeColumn hc hd Y u)))
  refine hl.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop d)] with n hn
  rw [edgeStage_eq hc hd X Y z hn]
  have hk : edgeWave J z * J.cut n = J.cut n * edgeWave J z :=
    (J.cut_comm (edgePhase_bounded hz) _).eq
  rw [← hk, mul_assoc _ (J.cut n) (J.cut n), J.nested (le_refl (n:ℝ))]
  rfl

#print axioms XuGap.EnergyUnits.edge_column_cut
#print axioms XuGap.EnergyUnits.edge_row_cut
#print axioms XuGap.EnergyUnits.edge_cut_nested
#print axioms XuGap.EnergyUnits.edgeStage_eq
#print axioms XuGap.EnergyUnits.edgeStage_limit

end EnergyUnits
end XuGap
