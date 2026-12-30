import StressNoise.Perturb

/-! Three signed prefix totals can be checked without storing the individual measurements. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.StressNoise

set_option maxHeartbeats 600000

open XuGap.VacuumStress Calibration

def grow (u : ℕ → Triple) (N : ℕ) : Triple :=
  ⟨∑ i ∈ Finset.range N, (u i).first, ∑ i ∈ Finset.range N, (u i).second,
    ∑ i ∈ Finset.range N, (u i).third⟩

def pool (q : ℕ → Curve) (N : ℕ) : Curve :=
  ⟨∑ i ∈ Finset.range N, (q i).a, ∑ i ∈ Finset.range N, (q i).b,
    ∑ i ∈ Finset.range N, (q i).c⟩

theorem pool_eval (q : ℕ → Curve) (N : ℕ) (r : ℝ) :
    quad (pool q N) r = ∑ i ∈ Finset.range N, quad (q i) r := by
  simp only [pool,quad,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]

def signed (u : ℕ → Triple) (q : ℕ → Curve) : Prop :=
  tracks (fun n => (u n).first) (fun n => quad (q n) 1) ∧
  tracks (fun n => (u n).second) (fun n => quad (q n) 2) ∧
  tracks (fun n => (u n).third) (fun n => quad (q n) 3)

def totals (v : ℕ → Triple) (q : ℕ → Curve) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, accurate (v N) (pool q N) (N*δ)

theorem signed_totals {u : ℕ → Triple} {q : ℕ → Curve} :
    signed u q ↔ totals (grow u) q := by
  unfold signed totals tracks
  simp only [accurate,pool_eval,grow]
  constructor
  · rintro ⟨ha,hb,hc⟩ δ hd
    exact (ha δ hd).and ((hb δ hd).and (hc δ hd))
  · intro h
    exact ⟨fun δ hd => (h δ hd).mono fun _ hx => hx.1,
      fun δ hd => (h δ hd).mono fun _ hx => hx.2.1,
      fun δ hd => (h δ hd).mono fun _ hx => hx.2.2⟩

theorem totals_fit {v : ℕ → Triple} {q : ℕ → Curve} (h : totals v q)
    {k : ℝ} (hk : 0 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, |lowest (fit (v N)) k - lowest (pool q N) k| ≤ N * ε := by
  have hg := gain_pos hk
  filter_upwards [h _ (div_pos he hg)] with N hn
  refine (lowest_close hn hk).trans_eq ?_
  rw [mul_left_comm,mul_div_cancel₀ _ hg.ne']

#print axioms XuGap.StressNoise.grow
#print axioms XuGap.StressNoise.pool
#print axioms XuGap.StressNoise.pool_eval
#print axioms XuGap.StressNoise.signed
#print axioms XuGap.StressNoise.totals
#print axioms XuGap.StressNoise.signed_totals
#print axioms XuGap.StressNoise.totals_fit

end XuGap.StressNoise
