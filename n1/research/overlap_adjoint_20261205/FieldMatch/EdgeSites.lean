import EdgeFields
import HeatSites

/-! # Simultaneous convergence of moving spatial sites and shrinking time tests -/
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

open Continuum (Point basis hookTests space)
variable {m₀ : Motion s} {α : Type} {p : Filter α} {Λ : Type*} {P₀ : PointFamily m₀ Λ}
    (g₀ : Generators m₀) (pos : ∀ u : J.resolution.smooth, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    {x y : Spacetime} {a b : Λ}

theorem edge_cut_translate (m₀ : Motion s) (he : 0 < e) (X : Ops J.resolution.smooth)
    (x : Spacetime) :
    cutAt s e (translateOp m₀ x X) = (m₀.tr e).orbit (cutAt s e X) x := by
  ext v
  apply ext_inner_left ℂ
  intro u
  have hl : s.cut.core he.le (ContinuousLinearMap.adjoint ((m₀.tr e).L x) u) =
      m₀.move x (s.cut.core he.le u) := Subtype.ext (m₀.left e he x u)
  have hr : s.cut.core he.le ((m₀.tr e).R x v) =
      m₀.move x (s.cut.core he.le v) := Subtype.ext (m₀.right e he x v)
  rw [word_matrix s he,translate_form,Translations.orbit,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,← ContinuousLinearMap.adjoint_inner_left,
    word_matrix s he,hl,hr]

theorem edge_site_limit (A : Point s) (he : 0 < e)
    {u : α → Spacetime} {j : α → ℕ} (hu : Tendsto u p (𝓝 x)) (hj : Tendsto j p atTop) :
    Tendsto (fun i => cutAt s e (siteRead g₀ pos A (j i) (u i))) p
      (𝓝 ((m₀.tr e).orbit (A.block e) x)) := by
  have h := site_cut_limit g₀ pos A he 0
  rw [Translations.origin] at h
  have ht := (((m₀.tr e).differentiable (A.block e)).continuous.tendsto x).comp hu
  apply ht.congr_dist
  have hl := tendsto_iff_norm_sub_tendsto_zero.mp (h.comp hj)
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hl
  rw [dist_comm,dist_eq_norm, Function.comp_apply]
  have t := heat_site_translate g₀ pos A 0 (u i) (j i)
  rw [zero_add] at t
  rw [← t,edge_cut_translate _ he]
  simpa only [Translations.orbit, mul_sub,sub_mul] using
    (m₀.tr e).bound (cutAt s e (siteRead g₀ pos A (j i) 0) - A.block e) (u i)

def edgeSite (P : Point s) (v : ℂ) (x : Spacetime) (j : ℕ) :=
  siteRead g₀ pos P j x + v • (1 : Ops J.resolution.smooth)

theorem edge_one (s : Sector J.resolution.smooth) (he : 0 < e) :
    cutAt s e 1 = s.P e := by
  ext u
  rw [cutAt,dif_pos he]
  exact s.cut.idem e he.le u

theorem edgeSite_cut (A : Point s) (he : 0 < e) (v : ℂ)
    {u : α → Spacetime} {j : α → ℕ} (hu : Tendsto u p (𝓝 x)) (hj : Tendsto j p atTop) :
    Tendsto (fun i => cutAt s e (edgeSite g₀ pos A v (u i) (j i))) p
      (𝓝 ((m₀.tr e).orbit (A.block e) x + v • s.P e)) := by
  simpa only [edgeSite,map_add,map_smul,edge_one _ he] using
    (edge_site_limit g₀ pos A he hu hj).add_const (v • s.P e)

theorem edgeSite_growth (A : Point s) (v : ℂ) (x : Spacetime) (j : ℕ) :
    cutGrowth s (edgeSite g₀ pos A v x j) (A.cost+‖v‖) A.order := by
  refine ⟨add_nonneg A.nonneg (norm_nonneg _),fun e he => ?_⟩
  rw [edgeSite,map_add,map_smul,edge_one _ he,add_mul]
  refine (norm_add_le _ _).trans (add_le_add
    ((site_single_bound g₀ pos A he x j).trans (A.bound he)) ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((s.cut.contract e he.le).trans
    (one_le_pow₀ (by linarith))) (norm_nonneg _)

theorem edgeSite_single (A : Point s) (v : ℂ)
    {u : α → Spacetime} {j : α → ℕ} (hu : Tendsto u p (𝓝 x)) (hj : Tendsto j p atTop) :
    edgeSingle s p (fun i => edgeSite g₀ pos A v (u i) (j i))
      (edgeSite g₀ pos A v x) (A.cost+‖v‖) A.order :=
  ⟨fun _ => edgeSite_growth g₀ pos A v _ _,edgeSite_growth g₀ pos A v x,
    fun _ he => ⟨_,edgeSite_cut g₀ pos A he v hu hj,
      edgeSite_cut g₀ pos A he v tendsto_const_nhds tendsto_id⟩⟩

#print axioms XuGap.EnergyUnits.edge_cut_translate
#print axioms XuGap.EnergyUnits.edge_site_limit
#print axioms XuGap.EnergyUnits.edge_one
#print axioms XuGap.EnergyUnits.edgeSite_cut
#print axioms XuGap.EnergyUnits.edgeSite_growth
#print axioms XuGap.EnergyUnits.edgeSite_single

end EnergyUnits
end XuGap
