import KernelJets.Choices

/-! At the centre the integral price retains both the old and fresh representatives. The local domination constants play no role in the bound. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
open Filter Topology MeasureTheory MagneticGrid
open scoped ENNReal
variable {ι : Type} [Fintype ι] {chart : Set (ι → ℝ)}
open Guarded InteriorJets GroupedPaths
variable {T J χ Seed Out : Type} [Fintype χ] [Fintype Out]
    (coord : J × χ ↪ ι) (blocked : Seed → Finset T) {n : ℕ} (g : Fin n → Record T J)
    {R d₁ L H G P : ℝ} (pr : 0 < R) (lo : 1 < d₁) (hi : d₁ < 2)
    (hl : 0 ≤ L) (hh : 1 ≤ H) (loss : controls χ K d₁ H) (hg : 0 ≤ G) (hp : 0 ≤ P)
    {target : Out → chart → ℂ} (ext : Extension K u R L G P target)
    {W : chart → ℝ} {F : chart → E → ℂ} (q : Variation K u D W F)
variable {γ : Type} [Fintype γ] [DecidableEq ι] [DecidableEq J]
    (old : Finset J) {β : ℂ} {Kc Dc a : ℝ} {Q C : Matrix ι ι ℝ}
    {d : γ → ι → ℝ} {x : γ → ℝ} {ρ : γ → (ι → ℝ) → ℂ}
    (data : GaussianData Q C β Kc Dc a R 1 0 (embed coord old) d x ρ (fun _ => 1) chart)
    (dom : MeasurableSet chart) (hb : 0 ≤ B)
    (price : ∀ z, W z ≤ B * ∏ i, ratioPrice d x i z.val)
    {m : ℕ} (hm : m ≤ K) (v : Fin m → E) (hv : ∀ i, ‖v i‖ ≤ 1)

omit [DecidableEq ι] [DecidableEq J] in
include pr lo hi hl hh loss hg hp q price hm hv in
theorem center_bound (z : chart) :
    (∑ p, ∑ y, ‖entry coord blocked g ext.argument u (whole ext F) v R d₁ p y z‖) ≤
      ((4*(H*L)*(∑ i, ((g i).guards.length:ℝ))+(D+G))^m * (B*P)) * (∏ i, ratioPrice d x i z.val) * energy z.val^m := by
  have h := zero_le_one.trans hh
  have hd := q.rate
  have ep := energy_pos z.val
  have b := ext.bounds.self_of_nhds
  have bound := choices coord blocked g pr lo hi hl hh loss hg hp ext q (w := u) (z := z) hd
    (q.atCenter z) (b.1 z) (b.2 z) m hm
  refine le_trans ?_ (bound.trans ?_)
  · exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun y _ =>
      on_unit v hv (branch coord blocked g ext F d₁ p y z) u
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (price z) hp)
    (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

include pr lo hi hl hh loss hg hp q data dom hb price hm hv in
theorem moving_bound (μ : ℝ) :
    (∑ p, ENNReal.ofReal (Real.exp (μ*((fresh g old p).card:ℝ))) *
      ∑ y, ∫⁻ z, ENNReal.ofReal ‖reading Q β (branch coord blocked g ext F d₁ p y) u v z‖) ≤
      ENNReal.ofReal (Real.exp (factor (Fintype.card χ) Kc a R μ * (guards g \ old).card)) *
        integralPrice β Kc Dc a R 1 m (embed coord old) x ((4*(H*L)*(∑ i, ((g i).guards.length:ℝ))+(D+G))^m * (B*P)) := by
  have h := zero_le_one.trans hh
  have hd := q.rate
  have sm := smooth_whole ext q
  exact fresh_estimate coord old data g
    (entry coord blocked g ext.argument u (whole ext F) v R d₁) dom
    (entry_measured coord blocked g ext.argument u ext.smooth ext.measured (whole ext F)
      sm (measured_whole ext q) hm v R d₁)
    (by positivity) (center_bound coord blocked g pr lo hi hl hh loss hg hp ext q price hm v hv)
    (entry_support coord blocked g pr lo ext.argument u ext.smooth ext.center (whole ext F) v) μ

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.center_bound
#print axioms XuGap.KernelJets.moving_bound
