import ChargeLimit.Bulk.Fiber

/-! One volume-uniform lower bound on the small coarse cube and continuity of the true signed marginal. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open LocalHaar (Space put)
open TreeHaar (Free fill)
open Force (chord faces)
open Fluctuation (pf)
variable {N : ℕ+} {β r s t a b d k u l : ℝ} {c : SU2 → ℝ} {V : GaugeField N}
  {U : GaugeField (N*2)} {F : Links (Free N)} {A : Tree.Links N} {W : LocalHaar.Window}

theorem fiber_bound (hc : IsCutoff c) : Nonempty (FiberBound c) := by
  obtain ⟨d,l,hd,hl,h⟩ := collar hc
  obtain ⟨s,a,_,hs,ha,_,hu⟩ := Gibbs.Volume.cubic_mass
  refine ⟨⟨min s (d/4),lt_min hs (by positivity),a^45 * (Real.exp (-8)*l)^96,by positivity,?_⟩⟩
  intro N β r hb hr ht hrd V hv
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hrd
  have hm := (hu _ hr hr₁).1
  refine le_trans ?_ (density_lower hc hb hr ht
    (fun g hg => h g (hg.trans (by linarith only [hr₂]))) hl hv)
  have hp := factor_pos N β
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm _)
    (by positivity))
  rw [TreeHaar.card_free,pow_mul,← count]
  exact le_of_eq (by ring)

lemma integral_density (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) :
    Thermal.Signed.density β c V =
      ∫ F, Contact.density β c (fill V F) ∂law (Free N) := by
  simp only [Thermal.Signed.density,TreeHaar.density,Contact.density,TreeHaar.product,
    integral_mul_const]

theorem marginal (β : ℝ) (hc : IsCutoff c) :
    Continuous (Thermal.Signed.density (N:=N) β c) := by
  rw [show Thermal.Signed.density (N:=N) β c = fun V =>
    ∫ F, Contact.density β c (fill V F) ∂law (Free N) from funext (integral_density β c)]
  have he : Continuous (Function.uncurry (fun V : GaugeField N => fun F =>
      Contact.density β c (fill V F))) :=
    (Contact.density_continuous N β hc).comp (TreeHaar.fill_cont N)
  simpa only [MeasureTheory.setIntegral_univ] using!
    continuous_parametric_integral_of_continuous (μ:=law (Free N)) he isCompact_univ

end ChargeLimit.Bulk
