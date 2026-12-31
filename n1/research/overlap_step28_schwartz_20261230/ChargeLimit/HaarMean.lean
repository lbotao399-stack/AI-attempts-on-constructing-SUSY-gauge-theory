import ChargeLimit.HaarLattice
import ChargeLimit.HaarSupport

/-! The vacuum marginal is a positive law on the retained variables.
This scalar positivity makes no assertion about reflection positivity
of the whole Grassmann functional. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology
namespace ChargeLimit.Haar
variable {D E : Type}

variable {N : ℕ+}

open Contact
variable {c : SU2 → ℝ}

lemma retain_continuous (N : ℕ+) : Continuous (retain (N:=N)) :=
  links_continuous.prodMk (faces N).read_cont

lemma transfer {g : Retained N → ℝ} (hg : Continuous g) (β : ℝ) (hc : IsCutoff c) :
    (∫ U, g (retain U) * density β c U ∂gaugeMeasure (N*2)) =
      ∫ X, g X * vacuum β c X ∂product N := by
  have hi := ((hg.comp (retain_continuous N)).mul (density_continuous N β hc))
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ:=gaugeMeasure (N*2))
  refine (disintegrate hi).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [Pi.mul_apply,Function.comp_apply,retain_rebuild,integral_const_mul,vacuum,marginal]

def mass (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) : ℝ := ∫ X : Retained N, vacuum β c X ∂product N

lemma mass_eq (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    (∫ U, density β c U ∂gaugeMeasure (N*2)) = mass N β c :=
  disintegrate (density_integrable N β hc)

lemma mass_pos (N : ℕ+) (β : ℝ) (hc : IsCutoff c) : 0 < mass N β c :=
  (mass_eq N β hc) ▸ vacuum_pos N β hc

def mean (β : ℝ) (c : SU2 → ℝ) (g : Retained N → ℝ) : ℝ :=
  (∫ X, g X * vacuum β c X ∂product N) / mass N β c

lemma mean_one (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    mean β c (fun _ : Retained N => 1) = 1 := by
  simp only [mean,one_mul]
  exact div_self (mass_pos _ _ hc).ne'

theorem mean_positive {g : Retained N → ℝ} (hg : Continuous g) (β : ℝ) (hc : IsCutoff c)
    (hn : ∀ X, 0 ≤ g X) (he : ∀ S ∈ 𝓝 (1:Retained N), ∃ X ∈ S, 0 < g X) :
    0 < mean β c g := by
  have hd := vacuum_cont N β hc
  have h := hg.mul hd
  have hi := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ:=product N)
  rw [mean]
  refine div_pos ?_ (mass_pos _ _ hc)
  rw [integral_pos_iff_support_of_nonneg
    (fun X => mul_nonneg (hn X) (vacuum_nonneg β hc X)) hi]
  obtain ⟨X,hX,hgX⟩ := he _ (hd.continuousAt.eventually
    (lt_mem_nhds (vacuum_free N β hc)))
  have hp : 0 < g X * vacuum β c X := mul_pos hgX hX
  refine Measure.measure_pos_of_mem_nhds (x:=X) _ ?_
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds hp)] with Y hY
  exact ne_of_gt hY

end ChargeLimit.Haar
