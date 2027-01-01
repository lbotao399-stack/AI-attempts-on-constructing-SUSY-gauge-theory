import ChargeLimit.Plaquettes.Divergence

/-! Use the same explicit bare normalization for every ordered plane. No measured coefficient enters the mixing. -/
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

abbrev Plane := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}

def critical (a β : ι → ℝ) (r : ι) : ℂ := ↑(Real.sqrt (β r) / a r ^ 2)

def profile (n : ι → ℕ+) (β : ι → ℝ) (c : SU2 → ℝ) (r : ι) (p : Plane) :=
  β r * Contact.measured (β r) c (0:Paper.Lattice (n r)) p.val.1 p.val.2


lemma profile_eq {r : ι} (ha : 0 < a r) (hb : 0 ≤ β r) (p : Plane) :
    weight n a β c (critical a β) p.val.1 p.val.2 r = (profile n β c r p : ℂ) := by
  unfold weight Contact.amplitude critical profile
  norm_cast
  rw [div_pow,Real.sq_sqrt hb]
  field_simp

theorem Path.profile_bounds (p : Path l n a β c R) (H : Thermal c R) :
    ∀ᶠ r in l, profile n β c r ∈ univ.pi (fun _ : Plane => Icc H.low H.hi) := by
  filter_upwards [two p.toScaling,p.coupling.eventually (eventually_ge_atTop H.threshold),
    p.growth] with r hn hr hv
  exact fun q _ => H.contact p.cutoff hn hr hv 0 q.property

lemma Path.critical_limit (p : Path l n a β c R) (q : Plane) {u : Plane → ℝ}
    (ht : Tendsto (profile n β c) l (𝓝 u)) :
    Tendsto (distributionAt n a β c (critical a β) q.val.1 q.val.2)
      l (𝓝 ((u q : ℂ) • Contact.delta)) := by
  apply p.strong
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mp ht q)).congr' ?_
  filter_upwards [p.pos,p.coupling.eventually (eventually_ge_atTop 0)] with r hr hb
  exact (profile_eq hr hb q).symm

end ChargeLimit.Plaquettes
