import TargetReconstruction.FluxInputs.JumpBump
open Complex MeasureTheory Filter Set Paper Function
open scoped Topology ContDiff
noncomputable section
namespace TargetReconstruction.Flux.Jump
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {T : Theory V} {k : ℕ}

variable {i : Fin k} {p : P k} {s τ ρ r d e : ℝ} {y : Space} {l : ℝ → ℝ}
  {J : Fin 4 → V} {D : V →ₗ[ℂ] V} {b : X → ℝ}

/-- The derivative of the plateau avoids zero, so each of its slices uses an ordinary tube order. -/
theorem time_good (H : Data o G T J D b τ ρ r) (B : Band i p s τ ρ d y)
    (u : Fin k → V) (L : Window e l) (he : 2*e ≤ d) (ep : 0 < e)
    (z : ℂ) (hz : z ∈ arc) (t : ℝ) (ht : t ∈ tsupport (deriv l)) (ξ : X) :
    Good o T (J 3) i u (curve p s t z,ξ) := by
  have hd := (abs_le.mpr (L.small (tsupport_deriv_subset ht))).trans he
  apply good_off H.W (B.room t hd z hz) (along_flat B.hi _ _ _)
  obtain ⟨a,_,rfl⟩ := hz
  rw [curve_gap B.hi]
  simpa using L.off ep ht

/-- Each term of the flux is analytic along the segment. -/
theorem term_analytic (H : Data o G T J D b τ ρ r) (B : Band i p s τ ρ d y)
    (u : Fin k → V) (L : Window e l) (he : 2*e ≤ d) (ep : 0 < e)
    (z : ℂ) (hz : z ∈ arc) (μ : Fin 4) :
    AnalyticAt ℂ (fun w => weight μ *
      total o T (J μ) i u p s (temporal l μ) (spatial b μ) w) z := by
  apply analyticAt_const.mul
  by_cases h : μ = 3
  · subst μ
    simp only [temporal,spatial,if_true]
    exact total_diff B.hi (L.smooth.continuous_deriv (by simp)) L.compact.deriv H.smooth.continuous
      H.compact (fun w hw t ht ξ _ => time_good H B u L he ep w hw t ht ξ) z hz
  · simp only [temporal,spatial,if_neg h]
    exact total_diff B.hi L.smooth.continuous L.compact (db_cont H.smooth μ)
      (db_compact H.compact μ) (fun w hw t ht _ hx =>
        spatial_good H B u μ hw ((abs_le.mpr (L.small ht)).trans he) hx) z hz

/-- Continue the full smooth flux identity to the physical time of the current. -/
theorem flux_I (H : Data o G T J D b τ ρ r) (B : Band i p s τ ρ d y)
    (u : Fin k → V) (L : Window e l) (he : 2*e ≤ d) (ep : 0 < e) :
    fluxSum o T J i u p s l b I = T.continued (update u i (D (u i))) p := by
  let v := update u i (D (u i))
  have diff : Differentiable ℂ (along p) := by unfold along; fun_prop
  have an : AnalyticOnNhd ℂ (fun z => T.continued v (along p z)) (along p ⁻¹' tube k) :=
    ((H.W.analytic v).comp diff.differentiableOn (fun _ h => h)).analyticOnNhd
      (Wick.isOpen_tube.preimage diff.continuous)
  have a : ∀ z ∈ arc, AnalyticAt ℂ (fun w => fluxSum o T J i u p s l b w -
      T.continued v (along p w)) z := by
    intro z hz

    have h := term_analytic H B u L he ep z hz
    have hf : AnalyticAt ℂ (fluxSum o T J i u p s l b) z := by
      unfold fluxSum
      simp only [Fin.sum_univ_four]
      exact ((((h 0).add (h 1)).add (h 2)).add (h 3)).neg
    exact hf.sub (an z (along_tube B.hp hz))
  have e' := along_unique a ((flux_real H B u L he ep).mono fun _ h => sub_eq_zero.mpr h)
  rw [along_I] at e'
  exact sub_eq_zero.mp e'

/-- The time term is the average of the continued slices against the plateau derivative. -/
theorem expand_flux (H : Data o G T J D b τ ρ r) (B : Band i p s τ ρ d y)
    (u : Fin k → V) (L : Window e l) (he : 2*e ≤ d) (ep : 0 < e) :
    -(∑ a : Fin 3, -I * total o T (J a.castSucc) i u p s l (db b a.castSucc) I) -
      (∫ t, ((deriv l t : ℝ) : ℂ) * slice o T (J 3) i u p s b t) =
      T.continued (update u i (D (u i))) p := by
  have h := flux_I H B u L he ep
  have eq := total_slice B.hi (L.smooth.continuous_deriv (by simp)) L.compact.deriv
    H.smooth.continuous H.compact (fun t ht ξ _ => time_good H B u L he ep I arc_I t ht ξ)
  have ne (a : Fin 3) : a.castSucc ≠ 3 := Fin.castSucc_ne_last _
  rw [fluxSum,Fin.sum_univ_castSucc] at h
  simp only [weight,temporal,spatial,show Fin.last 3 = 3 from rfl,if_true,if_neg (ne _),
    one_mul,eq,neg_add,sub_eq_add_neg] at h ⊢
  exact h


end TargetReconstruction.Flux.Jump
end
