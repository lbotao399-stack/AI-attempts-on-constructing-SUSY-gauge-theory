import ChargeLimit.SectorMoments

/-! Every theta derivative converges uniformly on the entire real
axis under the same finite sampling hypothesis. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {l : Fin k → Paper.Field}
  {x : Fin k → Lattice N} {Z : MatrixZ}
open Ordered
open scoped SchwartzMap
variable {L : Regulators} {g : 𝓢(Points k,ℂ)}

lemma moment_mem (k d : ℕ) (t : ℝ) : moment d t ∈ family k ((2*(k:ℝ))^d) := by
  intro j
  rw [moment,norm_mul,unit_angle,one_mul,norm_pow,norm_mul,norm_I,one_mul,
    Complex.norm_intCast]
  exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast bounded j) d

theorem derivatives (hl : L.Scaling) (hg : TimeOrdered g) (h : Samples L l g) (d : ℕ) :
    TendstoUniformly (fun n => iteratedDeriv d (fun t => rotated L l g t n))
      (iteratedDeriv d (series (recovered L l g))) atTop := by
  have he := uniform hl hg h ((2*(k:ℝ))^d)
  rw [Metric.tendstoUniformlyOn_iff] at he
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [he ε hε] with n hn
  intro t
  simp_rw [← probe_eq hl hg,probe_deriv hl,series_deriv]
  exact hn _ (moment_mem k d t)

theorem at_zero (hl : L.Scaling) (n d : ℕ) (l : Fin k → Paper.Field)
    (g : 𝓢(Points k,ℂ)) :
    iteratedDeriv d (fun t => probe L l g (phase t) n) 0 =
      probe L l g (fun z => (I*z)^d) n := by
  rw [probe_deriv hl]
  have he : moment d 0 = fun z => (I*z)^d := by
    funext z
    simp [moment,phase]
  rw [he]

end ChargeLimit.Sector
