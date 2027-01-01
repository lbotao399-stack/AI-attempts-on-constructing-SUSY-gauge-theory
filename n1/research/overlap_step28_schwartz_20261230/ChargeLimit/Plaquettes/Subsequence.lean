import ChargeLimit.Plaquettes.Critical

/-! One common subsequence, nonzero strong limits in all ordered planes and one mixing matrix fixed before extraction. -/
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

theorem simultaneous {n : ℕ → ℕ+} {a β : ℕ → ℝ} (p : Path atTop n a β c R) :
    ∃ (φ : ℕ → ℕ) (u : Plane → ℝ), StrictMono φ ∧
      Tendsto (profile n β c ∘ φ) atTop (𝓝 u) ∧
      ∀ q : Plane, 0 < u q ∧ (u q : ℂ) • Contact.delta ≠ 0 ∧
        Tendsto (distributionAt n a β c (critical a β) q.val.1 q.val.2 ∘ φ)
          atTop (𝓝 ((u q : ℂ) • Contact.delta)) := by
  obtain ⟨H⟩ := fluctuations p.cutoff p.nonneg
  have hk : IsCompact (univ.pi (fun _ : Plane => Icc H.low H.hi)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨u,hu,φ,hφ,ht⟩ :=
    hk.tendsto_subseq' (x:=profile n β c) (p.profile_bounds H).frequently
  refine ⟨φ,u,hφ,ht,fun q => ?_⟩
  have hv := H.low_pos.trans_le (hu q (mem_univ q)).1
  refine ⟨hv,?_,(p.comp hφ.tendsto_atTop).critical_limit q ht⟩
  exact smul_ne_zero (Complex.ofReal_ne_zero.mpr hv.ne') Contact.delta_ne

theorem ordered_zero (p : Path l n a β c R) (z : ι → ℂ) (i j : Fin 4)
    {f : 𝓢(Ordered.Points 2,ℂ)} (hf : TimeOrdered f) :
    ∀ᶠ r in l, distributionAt n a β c z i j r f = 0 := by
  filter_upwards [p.window] with r hr
  exact (Contact.ordered (n r) (a r) (β r) (c:=c)
    (z r • (1:Finite.MatrixZ)) (Contact.doublet i j) hf).symm.trans
      (Contact.selection hr (a r) (β r) (fun _ => Contact.scalar_row (z r) _) (Contact.doublet_charge i j) f)

end ChargeLimit.Plaquettes
