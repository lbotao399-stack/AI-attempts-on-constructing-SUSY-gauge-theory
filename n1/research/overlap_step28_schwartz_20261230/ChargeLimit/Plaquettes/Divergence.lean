import ChargeLimit.Plaquettes.Moderation

/-! Every joint Schwartz test with nonzero diagonal integral detects supercritical growth. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Contact (weight distributionAt Protected)
open Bulk (count)
open scoped SchwartzMap
variable {ι : Type} {l : Filter ι} {n : ι → ℕ+} {a β : ι → ℝ} {z : ι → ℂ}
  {R : ℝ} {c : SU2 → ℝ} {i j : Fin 4} {L : Ordered.Regulators}

lemma Path.grid (p : Path l n a β c R) (f : 𝓢(Ordered.Points 2,ℂ)) :
    Tendsto (fun r => Cubes.quadrature (n r) (a r) (Cubes.diagonal f)) l (𝓝 (Contact.trace f)) := by
  rw [Contact.trace,← Cubes.diagonal_integral]
  exact p.converges _

theorem Path.diverge (p : Path l n a β c R) (h : i ≠ j)
    (ht : Tendsto (sizeScale a β z) l atTop)
    {f : 𝓢(Ordered.Points 2,ℂ)} (hf : Contact.trace f ≠ 0) :
    Tendsto (fun r => ‖distributionAt n a β c z i j r f‖) l atTop := by
  obtain ⟨H⟩ := fluctuations p.cutoff p.nonneg
  have hv := H.amplitude p.cutoff p.toScaling p.coupling p.growth z h
  have he : Tendsto (fun r => ‖weight n a β c z i j r‖) l atTop :=
    tendsto_atTop_mono' l (hv.mono fun _ hr => hr.2.1) (ht.atTop_mul_const H.low_pos)
  refine (he.atTop_mul_pos (norm_pos_iff.mpr hf) (p.grid f).norm).congr' ?_
  filter_upwards [p.exact β z i j] with r hr
  rw [hr,norm_mul]

lemma Path.comp (p : Path l n a β c R) {κ : Type} {m : Filter κ} {u : κ → ι}
    (hu : Tendsto u m l) : Path m (n ∘ u) (a ∘ u) (β ∘ u) c R :=
  ⟨⟨⟨hu.eventually p.pos,p.spacing.comp hu,p.period.comp hu⟩,
    p.cutoff,hu.eventually p.window⟩,p.coupling.comp hu,p.nonneg,hu.eventually p.growth⟩

end ChargeLimit.Plaquettes
