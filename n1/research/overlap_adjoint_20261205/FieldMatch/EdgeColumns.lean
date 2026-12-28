import EdgeWeight
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! # Two bounded energy moments of each actual finite input column -/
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

theorem edge_column_exists (s : Sector J.resolution.smooth)
    (hc : ∀ e, 0 ≤ e → J.cut e = s.P e) (hd : 0 < d) (X : Ops J.resolution.smooth) :
    ∃ A : Oph, ∀ u : H, A u = (X.act (s.cut.core hd.le u) : H) := by
  let a := fun n : ℕ => cutAt s (n:ℝ) X * s.P d
  let f := fun u : H => (X.act (s.cut.core hd.le u) : H)
  have hl : Tendsto (fun n u => a n u) atTop (𝓝 f) := by
    apply tendsto_pi_nhds.mpr
    intro u
    refine (J.cut_tendsto (f u)).congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop d)] with n hn
    have he := hd.trans_le hn
    have eq : s.cut.core he.le (s.P d u) = s.cut.core hd.le u := by
      apply Subtype.ext
      change s.P n (s.P d u) = s.P d u
      rw [← hc n he.le, ← hc _ hd.le, ← ContinuousLinearMap.mul_apply, cut_right J hn]
    unfold a
    rw [ContinuousLinearMap.mul_apply, cutAt, dif_pos he, hc _ he.le]
    change s.P n (f u) = s.P n (X.act (s.cut.core he.le (s.P d u)) : H)
    rw [eq]
  exact ⟨continuousLinearMapOfTendsto a hl, fun _ => rfl⟩

theorem edge_moment_exists (hG : IsTranslationGenerator J 0 G) (A : Oph)
    (a : H → J.resolution.smooth) (ha : ∀ u, A u = (a u : H)) :
    ∃ B : Oph, ∀ u, B u = (G (a u) : H) := by
  let b := fun n : ℕ => J.HP n * A
  let f := fun u : H => (G (a u) : H)
  have hl : Tendsto (fun n u => b n u) atTop (𝓝 f) := by
    refine tendsto_pi_nhds.mpr fun u => (J.cut_tendsto (f u)).congr fun n => ?_
    unfold f b
    rw [hG.energy n (Nat.cast_nonneg _),ContinuousLinearMap.mul_apply,ha u]
  exact ⟨continuousLinearMapOfTendsto b hl, fun _ => rfl⟩

theorem edge_moments (hG : IsTranslationGenerator J 0 G) (A : Oph)
    (a : H → J.resolution.smooth) (ha : ∀ u, A u = (a u : H)) :
    ∃ B D : Oph, ∀ e, 0 ≤ e → J.cut e * B = J.HP e * A ∧
      J.cut e * D = J.HP e * J.HP e * A := by
  obtain ⟨B,hb⟩ := edge_moment_exists hG A a ha
  obtain ⟨D,hD⟩ := edge_moment_exists hG B (fun u => G (a u)) hb
  refine ⟨B,D,fun e he => ?_⟩
  have hb' : J.cut e * B = J.HP e * A := by
    ext u
    rw [ContinuousLinearMap.mul_apply, hb u, hG.energy e he,
      ContinuousLinearMap.mul_apply, ha u]
  have hD' : J.cut e * D = J.HP e * B := by
    ext u
    rw [ContinuousLinearMap.mul_apply, hD u, hG.energy e he,
      ContinuousLinearMap.mul_apply, hb u]
  refine ⟨hb', ?_⟩
  have hh : J.HP e * J.cut e = J.HP e :=
    ((J.cut_comm (firstMoment_bounded e) e).eq.trans (J.cut_HP e e)).trans
      (by rw [min_self])
  rw [hD',mul_assoc,← hb',← mul_assoc,hh]

#print axioms XuGap.EnergyUnits.edge_column_exists
#print axioms XuGap.EnergyUnits.edge_moment_exists
#print axioms XuGap.EnergyUnits.edge_moments

end EnergyUnits
end XuGap
