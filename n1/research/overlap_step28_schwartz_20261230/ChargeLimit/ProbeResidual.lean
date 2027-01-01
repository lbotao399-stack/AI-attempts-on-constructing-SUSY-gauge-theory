import ChargeLimit.ProbeQuadratic

/-! The smooth transverse Taylor residual has zero full gradient on the horizontal axis. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : E → ℝ} {x : E} {A B K L : ℝ}


variable {g : E × F → G}

def residual (g : E × F → G) (p : E × F) :=
  g p - g (p.1,0) - fderiv ℝ g (p.1,0) (0,p.2)

lemma residual_smooth (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (residual g) :=
  (hg.sub (hg.comp (contDiff_fst.prodMk contDiff_const))).sub
    (((diff hg).comp (contDiff_fst.prodMk contDiff_const)).clm_apply
      (contDiff_const.prodMk contDiff_snd))

lemma residual_vanishes (hg : ContDiff ℝ ∞ g) : Vanishes (residual g) := by
  intro x
  constructor
  · simp [residual,show ((0:E),(0:F)) = 0 from rfl]
  let H := (ContinuousLinearMap.inl ℝ E F).comp (ContinuousLinearMap.fst ℝ E F)
  let V := (ContinuousLinearMap.inr ℝ E F).comp (ContinuousLinearMap.snd ℝ E F)
  have h1 := (D hg (x,0)).comp (x,(0:F)) H.hasFDerivAt
  have h2 := ((D (diff hg) (x,0)).comp (x,(0:F)) H.hasFDerivAt).clm_apply V.hasFDerivAt
  have h3 := ((D hg (x,0)).sub h1).sub h2
  refine h3.fderiv.trans ?_
  apply ContinuousLinearMap.ext
  rintro ⟨u,v⟩
  simp [H,V,show ((0:E),(0:F)) = 0 from rfl,← map_add,sub_eq_iff_eq_add]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma compact (n : ℕ) (hg : ContDiff ℝ ∞ g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖x‖ ≤ 1 → ∀ y : F, ‖y‖ ≤ 4 →
      ‖iteratedFDeriv ℝ n (fun z => g (z,y)) x‖ ≤ C := by
  induction n generalizing G with
  | zero =>
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E × F) 4).exists_bound_of_continuousOn
      hg.continuous.continuousOn
    refine ⟨C,(norm_nonneg _).trans (hC 0 (mem_closedBall_self (by norm_num))),fun x hx y hy => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact hC (x,y) (by simpa [Prod.norm_def] using And.intro (hx.trans (by norm_num : (1:ℝ)≤4)) hy)
  | succ n ih =>
    obtain ⟨C,hC,he⟩ := ih (horiz_smooth hg)
    refine ⟨C,hC,fun x hx y hy => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv,← horiz_eq hg y]
    exact he x hx y hy

end ChargeLimit.Laplace.Probe
