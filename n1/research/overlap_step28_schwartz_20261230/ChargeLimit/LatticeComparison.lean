import ChargeLimit.FreeRunning
import ChargeLimit.FreePlacement

/-! The estimates here are on the original finite, signed and
normalized lattice correlations. The cutoff threshold is allowed
to depend on the probe, fixed separation, scale and tolerance. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.Ordered

def Regulators.finiteTable (L : Regulators) (n : ℕ) : Data where
  get l f := L.correlation l f n

end ChargeLimit.Ordered
namespace ChargeLimit.Free
open Ordered Physical Tubes

/-- The reflected comparison is one-sided. It is sufficient to have
it for large integer separations. The order of the two eventual
quantifiers in each estimate matters. -/
structure LatticeComparison (L : Regulators) (g : Test) (r z : ℕ → ℝ) : Prop where
  pos : ∀ q, 0 < r q
  scale : Tendsto r atTop (𝓝[>] 0)
  two : ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, ∀ᶠ n in atTop,
    ‖normPair (L.finiteTable n) g (r q) (z q) - mean g‖ ≤ ε
  four : ∀ᶠ j : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, ∀ᶠ n in atTop,
    (normDouble (L.finiteTable n) g (r q) (z q) j).re ≤ (doubleMean g j).re + ε

variable {r z : ℕ → ℝ} {L : Regulators} {g : Test} {s t : ℝ}

lemma pair_limit (h : L.Converges) (hg : Probe g) (hs : 0 < s) (a : ℝ) :
    Tendsto (fun n => normPair (L.finiteTable n) g s a)
      atTop (𝓝 (normPair L.table g s a)) :=
  (h.limit pairLabels _ (scaled_order hg.toBefore hs).ordered2).const_mul _

lemma double_limit (h : L.Converges) (hg : Probe g) (hs : 0 < s)
    (ht : Gap t (reflect g)) (a : ℝ) :
    Tendsto (fun n => (normDouble (L.finiteTable n) g s a t).re)
      atTop (𝓝 (normDouble L.table g s a t).re) :=
  Complex.continuous_re.continuousAt.tendsto.comp
    ((h.limit squareLabels _ ((scaled_order hg.toBefore hs).ordered4 (ht.scale hs))).const_mul
      ((a:ℂ)^4))

theorem LatticeComparison.pair (p : LatticeComparison L g r z) (h : L.Converges) (hg : Probe g) :
    Tendsto (fun q => normPair L.table g (r q) (z q)) atTop (𝓝 (mean g)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [p.two _ (half_pos he)] with q hq
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (le_of_tendsto
    ((pair_limit h hg (p.pos q) (z q)).sub_const (mean g)).norm hq) (half_lt_self he)

theorem LatticeComparison.upper (p : LatticeComparison L g r z) (h : L.Converges) (hg : Probe g) :
    ∀ᶠ j : ℕ in atTop, Gap j (reflect g) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop,
        (normDouble L.table g (r q) (z q) j).re ≤ (doubleMean g j).re + ε := by
  filter_upwards [p.four,tendsto_natCast_atTop_atTop.eventually
    (compact_gap (reflect_compact hg.compact))] with j hj hs
  refine ⟨hs,fun ε he => ?_⟩
  filter_upwards [hj ε he] with q hq
  exact le_of_tendsto (double_limit h hg (p.pos q) hs _) hq

end ChargeLimit.Free
