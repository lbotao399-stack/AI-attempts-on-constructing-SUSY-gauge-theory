import D4Bridge.ShapeParts
import XuGap.SeparatedTests

/-! Put the first field on the shrinking Euclidean annulus, keeping the second at the origin. The admissible radius may depend on the spectator. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate ContDiff ENat

set_option synthInstance.maxHeartbeats 180000


variable {I V : Type} [AddCommGroup V] [Module ℂ V] {A₀ : SiteData I V}
    {i : I} {r : ℝ} {x : Momentum}
def embedSite (r : ℝ) : Momentum →L[ℝ] SitePair :=
  r • ((ContinuousLinearMap.id ℝ Momentum).prod (0 : Momentum →L[ℝ] Momentum))

theorem embed_eq (r : ℝ) (x : Momentum) : embedSite r x = r • (x, (0 : Momentum)) := rfl

def siteFits (A₀ : SiteData I V) (i : I) (r : ℝ) := 0 < r ∧ 2*r < A₀.radius i

theorem annular_separated (a : siteFits A₀ i r) (b : onAnnulus x) :
    separatedAt (A₀.radius i) (embedSite r x) := by
  rw [embed_eq]
  constructor
  · rw [norm_smul, Real.norm_of_nonneg a.1.le, Prod.norm_def]
    simp only [norm_zero, max_eq_left (norm_nonneg x)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left b.2 a.1.le) (by rw [mul_comm]; exact a.2)
  · change r • x ≠ r • (0 : Momentum)
    rw [smul_zero]
    exact smul_ne_zero a.1.ne' (norm_pos_iff.mp (lt_of_lt_of_le one_pos b.1))

theorem fits_eventually (A₀ : SiteData I V) (i : I) {s : ℕ → ℝ}
    (pos : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0)) :
    ∀ᶠ n in atTop, siteFits A₀ i (s n) := by
  have lim : Tendsto (fun n => 2*s n) atTop (𝓝 0) := by simpa using hs.const_mul 2
  filter_upwards [lim.eventually (gt_mem_nhds (A₀.pos i))] with n hn
  exact ⟨pos n,hn⟩

def siteResponse (A₀ : SiteData I V) (i : I) (r : ℝ) (v y : V) (x : Momentum) : ℂ :=
  A₀.obs i (embedSite r x) v y

theorem response_diff (a : siteFits A₀ i r) (v y : V) (x : Momentum) (b : onAnnulus x) :
    DifferentiableAt ℝ (siteResponse A₀ i r v y) x :=
  (A₀.smooth i _ (annular_separated a b) v y).comp x (embedSite r).differentiableAt

theorem response_derivative {Q : Fin 4 → Module.End ℂ V}
    (d : A₀.positionLaw Q) (a : siteFits A₀ i r) (v y : V) (j : Fin 4) (b : onAnnulus x) :
    fderiv ℝ (siteResponse A₀ i r v y) x (euclidAxis j) =
      (r:ℂ) * (wickPhase j * siteResponse A₀ i r (Q j v) y x) := by
  have small := annular_separated a b
  have l := (A₀.smooth i _ small v y).hasFDerivAt.comp x (embedSite r).hasFDerivAt
  unfold siteResponse
  rw [show (fun u => A₀.obs i (embedSite r u) v y) =
    (fun z => A₀.obs i z v y) ∘ embedSite r from rfl, l.fderiv]
  rw [ContinuousLinearMap.comp_apply,embed_eq r (euclidAxis j),map_smul,
    (d i _ small v y j).1, Complex.real_smul]

#print axioms XuGap.NativeSchwartz.embedSite
#print axioms XuGap.NativeSchwartz.embed_eq
#print axioms XuGap.NativeSchwartz.siteFits
#print axioms XuGap.NativeSchwartz.annular_separated
#print axioms XuGap.NativeSchwartz.fits_eventually
#print axioms XuGap.NativeSchwartz.siteResponse
#print axioms XuGap.NativeSchwartz.response_diff
#print axioms XuGap.NativeSchwartz.response_derivative
end XuGap.NativeSchwartz
