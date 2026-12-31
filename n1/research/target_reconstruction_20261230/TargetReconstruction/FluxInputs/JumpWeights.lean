import TargetReconstruction.FluxInputs.JumpPath
open Complex MeasureTheory Filter Set Paper Function
open scoped Topology ContDiff
noncomputable section
namespace TargetReconstruction.Flux.Jump
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {T : Theory V} {k : ℕ}

def proj : Space →L[ℝ] X := ContinuousLinearMap.pi fun j => EuclideanSpace.proj j.castSucc

def db (b : X → ℝ) (μ : Fin 4) (ξ : X) :=
  fderiv ℝ b ξ (sp (EuclideanSpace.single μ 1))

def spatial (b : X → ℝ) (μ : Fin 4) := if μ = 3 then b else db b μ
def temporal (l : ℝ → ℝ) (μ : Fin 4) := if μ = 3 then deriv l else l

def test (b : X → ℝ) (l : ℝ → ℝ) (a : ℝ) (x : Space) := l (x 3 - a) * b (sp x)

variable {b : X → ℝ} {l : ℝ → ℝ} {r : ℝ}

/-- Spatial derivatives of the smooth cutoff are continuous. -/
theorem db_cont (cb : ContDiff ℝ ∞ b) (μ : Fin 4) : Continuous (db b μ) :=
  (cb.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The spatial derivative remains supported on the cutoff support. -/
theorem db_sub (b : X → ℝ) (μ : Fin 4) : tsupport (db b μ) ⊆ tsupport b := by
  refine (closure_mono (t:=support (fderiv ℝ b)) ?_).trans (tsupport_fderiv_subset ℝ)
  intro x hx h
  exact hx (by simp [db,h])

/-- The spatial derivative has compact support. -/
theorem db_compact (kb : HasCompactSupport b) (μ : Fin 4) : HasCompactSupport (db b μ) :=
  IsCompact.of_isClosed_subset kb (isClosed_tsupport _) (db_sub b μ)

/-- The derivatives of the spatial cutoff are supported outside the open ball. -/
theorem outside (hb : ∀ ξ, ∑ j, ξ j ^ 2 ≤ r ^ 2 → b ξ = 1) (μ : Fin 4) :
    tsupport (db b μ) ⊆ {ξ | r ^ 2 ≤ ∑ j, ξ j ^ 2} := by
  apply closure_minimal _ (isClosed_le continuous_const (by fun_prop))
  intro ξ h
  by_contra hn
  have lt : ∑ j, ξ j ^ 2 < r ^ 2 := lt_of_not_ge hn
  have e : b =ᶠ[𝓝 ξ] fun _ => 1 := by
    have c : Continuous (fun x : X => ∑ j, x j ^ 2) := by fun_prop
    filter_upwards [(isOpen_lt c continuous_const).eventually_mem lt] with x hx
    exact hb _ (le_of_lt hx)
  apply h
  rw [db,e.fderiv_eq]
  simp

/-- Combining time and space coordinates is continuous. -/
theorem mk_cont : Continuous fun w : ℝ × X => mk w.1 w.2 := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro a
  induction a using Fin.lastCases <;> simp <;> fun_prop

/-- The projections recover the full point. -/
theorem mk_sp (x : Space) : mk (x 3) (sp x) = x := by
  ext j
  induction j using Fin.lastCases with
  | last => exact mk_time _ _
  | cast a => exact mk_space _ _ _

/-- Compact spatial and temporal supports give a compact spacetime support. -/
theorem test_compact (kb : HasCompactSupport b) (kl : HasCompactSupport l) (a : ℝ) :
    HasCompactSupport (test b l a) := by
  have hc : Continuous fun w : ℝ × X => mk (w.1 + a) w.2 :=
    mk_cont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
  apply HasCompactSupport.of_support_subset_isCompact ((IsCompact.prod kl kb).image hc)
  intro x hx
  refine ⟨(x 3 - a,sp x),⟨?_,?_⟩,by simp [mk_sp]⟩
  · exact subset_closure (show x 3 - a ∈ support l from fun e => hx (by simp [test,e]))
  · exact subset_closure (show sp x ∈ support b from fun e => hx (by simp [test,e]))

/-- Smooth spatial and temporal factors give a smooth spacetime function. -/
theorem test_smooth (cb : ContDiff ℝ ∞ b) (cl : ContDiff ℝ ∞ l) (a : ℝ) :
    ContDiff ℝ ∞ (test b l a) :=
  (cl.comp ((EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 4) 3).contDiff.sub contDiff_const)).mul
    (cb.comp proj.contDiff)

/-- The derivative of the product separates into the time and space weights. -/
theorem test_deriv (cb : ContDiff ℝ ∞ b) (cl : ContDiff ℝ ∞ l) (a : ℝ) (μ : Fin 4)
    (t : ℝ) (ξ : X) :
    fderiv ℝ (test b l a) (mk (t+a) ξ) (EuclideanSpace.single μ 1) =
      temporal l μ t * spatial b μ ξ := by
  let x := mk (t+a) ξ
  let L : Space →L[ℝ] ℝ := EuclideanSpace.proj 3
  have c := (cl.differentiable (by simp) (L x - a)).hasDerivAt.hasFDerivAt.comp x
    (L.hasFDerivAt.sub_const a)
  have d := (cb.differentiable (by simp) (proj x)).hasFDerivAt.comp x proj.hasFDerivAt
  have e := congrArg (fun f : Space →L[ℝ] ℝ => f (EuclideanSpace.single μ 1)) (c.mul d).fderiv
  change _ = _ at e
  have lx : L x - a = t := by change mk (t+a) ξ 3 - a = _; simp
  have px : proj x = ξ := sp_mk _ _
  refine e.trans ?_
  simp only [comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, lx, px]
  by_cases h : μ = 3
  · subst μ
    have e3 : proj (EuclideanSpace.single 3 1) = 0 := by
      funext j
      change (EuclideanSpace.single 3 (1:ℝ) : Space) j.castSucc = 0
      simp [show j.castSucc ≠ 3 from Fin.castSucc_ne_last j]
    rw [e3]
    simp [L, temporal, spatial, mul_comm]
  · have e3 : L (EuclideanSpace.single μ 1) = 0 := by
      change (EuclideanSpace.single μ (1:ℝ) : Space) 3 = 0
      simp [Ne.symm h]
    rw [e3]
    simp [temporal, spatial, h, db, show ⇑proj = sp from rfl]

/-- Lebesgue measure splits into Euclidean time and the three spatial coordinates. -/
theorem split_integral (f : Space → ℂ) (a : ℝ) :
    (∫ x, f x) = ∫ w : ℝ × X, f (mk (w.1+a) w.2) := by
  have zero (f : Space → ℂ) : (∫ x, f x) = ∫ w : ℝ × X, f (mk w.1 w.2) := by
    have e := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).symm.integral_comp' f
    change (∫ x : Fin 4 → ℝ, f (WithLp.toLp 2 x)) = _ at e
    rw [← e, ← (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm.integral_comp']
    change (∫ w : ℝ × X, f (WithLp.toLp 2 (ins (Fin.last 3) w.1 w.2))) = _
    simp only [ins, Fin.insertNth_last', mk]
  rw [← integral_add_right_eq_self f (mk a 0), zero]
  apply integral_congr_ae
  refine ae_of_all _ fun w => congrArg f ?_
  ext j
  induction j using Fin.lastCases with
  | last => simp [show Fin.last 3 = 3 from rfl]
  | cast => simp


end TargetReconstruction.Flux.Jump
end
