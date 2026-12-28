import LocalBounds.ActualPoint

/-!
# Strong limits on an exterior energy band

The energy projection is inserted only at the input. There is no
projection after applying the common-domain operator.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {A B : Ops D} {x y : Spacetime} {U : D ≃ₗᵢ[ℂ] D} {a b : Bool}

theorem Compose.joint_motion (m : Motion s) {x : ℝ → Spacetime} {v : ℝ → H}
    (hx : Continuous x) (hv : Continuous v) :
    Continuous (fun t => m.U (x t) (v t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have a : Tendsto (fun r => m.U (x r) (v r) - m.U (x r) (v t)) (𝓝 t) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [← map_sub,m.unit_norm]
    exact tendsto_iff_norm_sub_tendsto_zero.mp (hv.tendsto t)
  have b := ((m.strong (v t)).comp hx).tendsto t
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using a.add b

theorem Compose.strong_translate (m : Motion s) (A : Ops D) {v : D} (he : 0 < e)
    (hv : s.P e v = (v:H)) :
    Continuous (fun t : ℝ => ((translateOp m (t • basis 0) A).act v : H)) ∧
    ∀ t : ℝ, ‖((translateOp m (t • basis 0) A).act v : H)‖ ≤ ‖s.right he.le A‖ * ‖v‖ := by
  have eq (t : ℝ) :
      ((translateOp m (t • basis 0) A).act v : H) =
        m.U (-(t • basis 0)) (s.right he.le A (m.U (t • basis 0) v)) := by
    have k : s.cut.core he.le (m.U (t • basis 0) v) = m.move (t • basis 0) v := by
      apply Subtype.ext
      exact (DFunLike.congr_fun (ambient_reduce m he.le (t • basis 0)).eq (v:H)).trans
        (congrArg (m.U (t • basis 0)) hv)
    change m.U _ (A.act (m.move _ v)) = m.U _ (A.act (s.cut.core he.le _))
    rw [k]
  simp only [eq]
  have ht : Continuous (fun t : ℝ => t • basis 0) := continuous_id.smul continuous_const
  refine ⟨joint_motion m ht.neg ((s.right he.le A).continuous.comp ((m.strong v).comp ht)),?_⟩
  intro t
  rw [m.unit_norm]
  exact ((s.right he.le A).le_opNorm _).trans_eq (by rw [m.unit_norm,Submodule.norm_coe])

theorem Compose.strong_smear {P : Point s} (A : Ops D)
    (hp : ∀ u v : D, P.regular.form u v = ⟪u,A.act v⟫_ℂ)
    {v : D} (he : 0 < e) (hv : s.P e v = (v:H)) :
    Tendsto (fun j => ((siteRead g pos P j 0).act v : H)) atTop (𝓝 (A.act v : H)) := by
  let X := fun t : ℝ => ((translateOp m (t • basis 0) A).act v : H)
  obtain ⟨hc,hb⟩ := strong_translate m A he hv
  have hi (j : ℕ) : Integrable (fun t => siteTest j t • X t) := by
    exact smear_integrable volume (siteTest j) hc hb
  have h₀ : X 0 = (A.act v : H) := by
    change m.U (-(0 • basis 0)) (A.act (m.move (0 • basis 0) v)) = _
    have z : m.move 0 v = v := Subtype.ext (by change m.U 0 v = (v:H);rw [m.zero];rfl)
    rw [zero_smul,neg_zero,z,m.zero];rfl
  rw [← h₀]
  refine (site_concentrate (U := X) hc hi).congr fun j => ?_
  apply s.dense.eq_of_inner_left
  intro u
  conv_lhs => rw [← inner_conj_symm]
  conv_rhs => rw [← inner_conj_symm]
  apply congrArg (conj : ℂ → ℂ)
  change innerSL ℂ (u:H) (∫ t, siteTest j t • X t) =
    ⟪u,(Chart.line 0).smear g pos P (siteTest j) v⟫_ℂ
  rw [← (innerSL ℂ (u:H)).integral_comp_comm (hi j),Chart.weak]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_smul,hp]
  change siteTest j t * ⟪u,(translateOp m (t • basis 0) A).act v⟫_ℂ =
    siteTest j t * ⟪m.move (0+t • basis 0) u,A.act (m.move (0+t • basis 0) v)⟫_ℂ
  rw [zero_add,translate_form]

#print axioms XuGap.Compose.joint_motion
#print axioms XuGap.Compose.strong_translate
#print axioms XuGap.Compose.strong_smear
end XuGap
