import ChargeLimit.MovingTest

/-! Strong continuity of the entire Poincaré action follows on the cyclic
space. The norm is constant, so weak continuity against polynomial bras
suffices in the word induction. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Physical
variable {T : QuantumTheory} (V : Kinematics T) (t : Tempered T)
include V t

theorem orbit_field (l : Paper.Field) (f : Test) (v : T.domain) (hv : OrbitContinuous T v) :
    OrbitContinuous T (T.field l f v) := by
  let w := T.field l f v
  let F := fun p : X × Spin => T.poincare p.1 p.2 w
  change Continuous F
  rw [continuous_iff_continuousAt]
  intro q
  have he : Continuous fun p => ⟪F q,F p⟫_ℂ :=
    moving_inner V t l f (act V q.1 q.2 w) v hv
  have h2 : Continuous fun p => ‖F q - F p‖^2 := by
    have hn (p) : ‖F p‖ = ‖(w:T.H)‖ := (T.poincare p.1 p.2).norm_map w
    simp_rw [norm_sub_sq (𝕜:=ℂ),hn]
    exact (continuous_const.sub
      (continuous_const.mul (Complex.continuous_re.comp he))).add continuous_const
  have hc : Continuous fun p => ‖F q - F p‖ := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using h2.sqrt
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  simpa only [sub_self,norm_zero,norm_sub_rev (F q)] using hc.tendsto q

lemma orbit_polynomial {v : T.domain} (hv : v ∈ polynomials V) :
    OrbitContinuous T v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    induction w with
    | nil =>
      change Continuous fun p : X × Spin => T.poincare p.1 p.2 T.vacuum
      simp only [V.vacuum_invariant]
      exact continuous_const
    | cons e w ih =>
      rcases e with ⟨l,f⟩
      exact orbit_field V t l f _ ih
  | zero =>
    simp only [OrbitContinuous,Submodule.coe_zero,map_zero]
    exact continuous_const
  | add u v _ _ hu hv =>
    simp only [OrbitContinuous,Submodule.coe_add,map_add]
    exact Continuous.add hu hv
  | smul z u _ hu =>
    simp only [OrbitContinuous,Submodule.coe_smul,map_smul]
    exact Continuous.const_smul hu z

theorem strong_continuity (hd : Dense (T.domain : Set T.H)) (hp : ∀ v, v ∈ polynomials V)
    (w : T.H) : OrbitContinuous T w := by
  let F := fun (v : T.H) (p : X × Spin) => T.poincare p.1 p.2 v
  change Continuous (F w)
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v,hv,he⟩ := hd.exists_dist_lt w (show 0 < ε/3 by positivity)
  have hc : Continuous (F v) := orbit_polynomial V t (hp ⟨v,hv⟩)
  filter_upwards [Metric.tendsto_nhds.mp (hc.tendsto p) (ε/3) (by positivity)] with q hq
  refine (dist_triangle4 _ (F v q) (F v p) _).trans_lt ?_
  have hi (s) : dist (F w s) (F v s) = dist w v := (T.poincare s.1 s.2).isometry.dist_eq w v
  rw [dist_comm (F v p),hi,hi]
  linarith

end ChargeLimit.Physical
