import ChargeLimit.ProbeJet

/-! A function and its differential vanish along the horizontal axis. So do all its horizontal derivatives. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : E → ℝ} {x : E} {A B K L : ℝ}


variable {g : E × F → G}

lemma diff {f : E → F} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fderiv ℝ f) :=
  h.fderiv_right (by simp)

lemma D {f : E → F} (h : ContDiff ℝ ∞ f) (x : E) :
    HasFDerivAt f (fderiv ℝ f x) x :=
  ((contDiff_infty.mp h 1).differentiable (by norm_num) x).hasFDerivAt

def horiz (g : E × F → G) (p : E × F) :=
  (fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ E F)

lemma horiz_smooth (h : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (horiz g) :=
  (diff h).clm_comp contDiff_const

lemma horiz_eq (h : ContDiff ℝ ∞ g) (y : F) :
    (fun x => horiz g (x,y)) = fderiv ℝ (fun x => g (x,y)) := by
  funext x
  exact ((D h (x,y)).comp x ((hasFDerivAt_id x).prodMk
    (hasFDerivAt_const (𝕜:=ℝ) y x))).fderiv.symm

def Vanishes (g : E × F → G) :=
  ∀ x, g (x,0) = 0 ∧ fderiv ℝ g (x,0) = 0

lemma Vanishes.horizontally (h : Vanishes g) (hg : ContDiff ℝ ∞ g) :
    Vanishes (horiz g) := by
  intro x
  have hu := (D (diff hg) (x,0)).comp x (ContinuousLinearMap.inl ℝ E F).hasFDerivAt
  have hz : fderiv ℝ g ∘ ContinuousLinearMap.inl ℝ E F =
      fun _ => (0 : E × F →L[ℝ] G) := funext fun z => (h z).2
  rw [hz] at hu
  have hm := hu.unique (hasFDerivAt_const (𝕜:=ℝ) (0 : E × F →L[ℝ] G) x)
  have he := ((D (diff hg) (x,0)).clm_comp
    (hasFDerivAt_const (𝕜:=ℝ) (ContinuousLinearMap.inl ℝ E F) (x,(0:F)))).fderiv
  constructor
  · simp [horiz,(h x).2]
  unfold horiz
  rw [he]
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have hw : fderiv ℝ (fderiv ℝ g) (x,0) (v,0) = 0 :=
    DFunLike.congr_fun hm v
  have hs := (contDiff_infty.mp hg 2).contDiffAt (x:=(x,0)) |>.isSymmSndFDerivAt
    (by norm_num) u (v,0)
  simp [hs,hw]

end ChargeLimit.Laplace.Probe
