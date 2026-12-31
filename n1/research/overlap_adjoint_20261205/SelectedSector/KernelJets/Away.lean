import KernelJets.MovingIntegral
import InteriorJets.LocalPrice

/-! Away from the centre use the full polynomial on the reference positions and the reserved Gaussian decay. No fresh-event gain is used here. -/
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
variable {γ : Type} [Fintype γ] [DecidableEq ι]
    (old : Finset J) {β : ℂ} {Kc Dc a : ℝ} {Q C : Matrix ι ι ℝ}
    {d : γ → ι → ℝ} {x : γ → ℝ} {ρ : γ → (ι → ℝ) → ℂ}
    (data : GaussianData Q C β Kc Dc a R 1 0 (embed coord old) d x ρ (fun _ => 1) chart)
    (dom : MeasurableSet chart)
    {m : ℕ} (hm : m ≤ K) (v : Fin m → E) (hv : ∀ i, ‖v i‖ ≤ 1)
variable {A b₀ : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ b₀) {w : E}
    (valid : ext.valid w)
    (cap : ∀ z, priced K w (A*energy z.val)
      (b₀ * (∏ i, ratioPrice d x i z.val) * Real.exp (1/(16*Kc)*energy z.val)) (F z))

include pr lo hi hl hh loss hg hp q data hm hv ha hb valid cap in
theorem away (z : ι → ℝ) :
    (∑ p, ∑ y, ‖reading Q β (branch coord blocked g ext F d₁ p y) w v z‖) ≤
      major Q β Kc d x K z * (b₀ * ((4*(H*L)*(∑ i, ((g i).guards.length:ℝ))+(A+G))^m * P)) := by
  classical
  have h := zero_le_one.trans hh
  by_cases hz : z ∈ chart
  · let a : chart := ⟨z,hz⟩
    have r := choices coord blocked g pr lo hi hl hh loss hg hp ext q (w := w) (z := a) ha
      (cap a) (valid.1 a) (valid.2 a) m hm
    simp only [reading,GroupedPaths.clipped,dif_pos hz,norm_mul,← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (le_trans ?_ r) (norm_nonneg _)).trans ?_
    · exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun y _ =>
        on_unit v hv (branch coord blocked g ext F d₁ p y a) w
    have nn : 0 ≤ ∏ i, ratioPrice d x i z :=
      Finset.prod_nonneg fun i _ => mul_nonneg (data.price i) (Real.exp_nonneg _)
    have ep := energy_pos z
    have t := pow_le_pow_right₀ (energy_one z) hm
    dsimp only [major,a]
    rw [mul_pow]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t (Real.exp_nonneg _))
        (by positivity)) (by positivity))
    ring
  simp only [reading,GroupedPaths.clipped,dif_neg hz,mul_zero,norm_zero,Finset.sum_const_zero]
  exact mul_nonneg (major_nn data K z) (by positivity)

include pr lo hi hl hh loss hg hp q data hm hv ha hb valid cap in
theorem single_away (p : picks g) (y : Out) (z : ι → ℝ) :
    ‖reading Q β (branch coord blocked g ext F d₁ p y) w v z‖ ≤
      major Q β Kc d x K z * (b₀ * ((4*(H*L)*(∑ i, ((g i).guards.length:ℝ))+(A+G))^m * P)) :=
  (partial_sum (fun p y => ‖reading Q β (branch coord blocked g ext F d₁ p y) w v z‖)
    (fun _ _ => norm_nonneg _) p y).trans
    (away coord blocked g pr lo hi hl hh loss hg hp ext q old data hm v hv ha hb valid cap z)

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.away
#print axioms XuGap.KernelJets.single_away
