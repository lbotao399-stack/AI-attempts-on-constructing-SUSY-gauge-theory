import ChargeLimit.OrbitPatch.Cap

/-! A uniformly positive fraction of every orbit meeting the small cube is retained. No dependence on the size of its stabilizer. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.OrbitPatch

open Haar (Links law Edge)
open Force (chord)
open Bulk (count rotations bump)
variable {N : ℕ+} {r s t β δ R L : ℝ} {g h : Links (Lattice N)}
  {V W : GaugeField N} {a b u v : SU2} {f k : GaugeField N → ℝ}

def captured (β δ : ℝ) (V : GaugeField N) := mean (clip (β * count N) (8*δ)) V

lemma captured_cont (β δ : ℝ) (N : ℕ+) : Continuous (captured (N:=N) β δ) :=
  mean_cont (clip_cont ..)

lemma captured_nn (β δ : ℝ) (V : GaugeField N) : 0 ≤ captured β δ V :=
  integral_nonneg fun _ => clip_nn ..

lemma captured_le (β δ : ℝ) (V : GaugeField N) : captured β δ V ≤ 1 := by
  refine le_trans ?_ (unit (β * count N) V).le
  exact integral_mono (integrable (clip_cont ..) V) (integrable (density_cont ..) V)
    fun _ => clip_le ..

lemma retain (hb : 0 ≤ β) (hδ : 0 < δ) (hv : dist V 1 ≤ δ)
    (h : 2 ≤ Real.exp (β*δ) * Gibbs.mass δ) : 1/2 ≤ captured β δ V := by
  have hi := integrable (density_cont (β * count N) N) V
  have hj := integrable (clip_cont (β * count N) (8*δ) N) V
  have he := integral_mono hi ((integrable_const (1/2:ℝ)).add hj) (loss hb hδ hv h)
  simp only [Pi.add_apply] at he
  rw [integral_add (integrable_const _) hj,integral_const,probReal_univ,one_smul] at he
  change mean (density (β * count N)) V ≤ 1/2 + captured β δ V at he
  rw [unit] at he
  linarith only [he]

theorem orbit (hb : 0 ≤ β) (hδ : 0 < δ) (hv : ∃ g, dist (gaugeTransform g V) 1 ≤ δ)
    (h : 2 ≤ Real.exp (β*δ) * Gibbs.mass δ) : 1/2 ≤ captured β δ V := by
  obtain ⟨g,hg⟩ := hv
  have he := retain hb hδ hg h
  rwa [captured,invariant (clip_cont ..)] at he

end ChargeLimit.OrbitPatch
