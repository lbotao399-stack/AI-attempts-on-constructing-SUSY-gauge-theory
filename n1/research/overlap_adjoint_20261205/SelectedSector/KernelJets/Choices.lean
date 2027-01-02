import KernelJets.Array

/-! Charge guards only at the positions that they read. The single quadratic moment is per derivative of the whole integrand. -/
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

include pr lo hi hl hh loss hg hp q in
theorem choices {w : E} {z : chart} {A B : ℝ} (ha : 0 ≤ A)
    (s : priced K w (A*energy z.val) B (F z))
    (arg : ∀ i, 1 ≤ i → i ≤ K →
      ‖iteratedFDeriv ℝ i (ext.argument z) w‖ ≤ R*L^i)
    (val : ∀ i, i ≤ K → ∑ y, ‖iteratedFDeriv ℝ i (ext.value y z) w‖ ≤ G^i*P)
    (k : ℕ) (hk : k ≤ K) :
    (∑ p, ∑ y, ‖iteratedFDeriv ℝ k (branch coord blocked g ext F d₁ p y z) w‖) ≤
      ((4*(H*L)*(∑ i, ((g i).guards.length:ℝ))+(A+G))*energy z.val)^k * (B*P) := by
  have v := held_price coord blocked g pr lo hi (ext.argument z) w (ext.smooth z) hl hh
    (loss coord pr hl _ w (ext.smooth z) arg)
    (fun y => whole ext F y z) (fun y => smooth_whole ext q y z)
    (array_product s (fun y => ext.value y z) (fun y => ext.smoothValue y z) val) k hk
  have hh' := zero_le_one.trans hh
  have ep := energy_pos z.val
  refine v.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _)
    (mul_nonneg ((norm_nonneg _).trans s.value) hp))
  rw [add_mul,add_mul]
  exact add_le_add (le_mul_of_one_le_right (by positivity) (energy_one _))
    (add_le_add le_rfl (le_mul_of_one_le_right hg (energy_one _)))

theorem partial_sum {I Y : Type} [Fintype I] [Fintype Y] (q : I → Y → ℝ)
    (nn : ∀ i j, 0 ≤ q i j) (i : I) (j : Y) :
    q i j ≤ ∑ l, ∑ y, q l y :=
  (Finset.single_le_sum (f := q i) (fun y _ => nn i y) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun l => ∑ y, q l y)
      (fun l _ => Finset.sum_nonneg fun y _ => nn l y) (Finset.mem_univ i))

include pr lo hi hl hh loss hg hp q in
theorem common (p : picks g) (y : Out) :
    Variation K u (4*(H*L)*(∑ i, ((g i).guards.length:ℝ))+(D+G)) (fun z => W z * P)
      (branch coord blocked g ext F d₁ p y) := by
  have h := zero_le_one.trans hh
  have hd := q.rate
  have sub (w : E) (z : chart) (k : ℕ) :
      ‖iteratedFDeriv ℝ k (branch coord blocked g ext F d₁ p y z) w‖ ≤
      ∑ i, ∑ j, ‖iteratedFDeriv ℝ k (branch coord blocked g ext F d₁ i j z) w‖ :=
    partial_sum (fun i j => ‖iteratedFDeriv ℝ k (branch coord blocked g ext F d₁ i j z) w‖)
      (fun _ _ => norm_nonneg _) p y
  have sm (z : chart) := split_smooth coord blocked g _ (ext.smooth z) _ (smooth_whole ext q y z) p
    (R := R) (d := d₁)
  refine ⟨by positivity,fun z => mul_nonneg (q.pos z) hp,
    fun w => split_measured coord blocked g ext.argument ext.measured (whole ext F) (measured_whole ext q) p y w R d₁,
    fun z => ⟨sm z,fun k hk => ?_⟩,fun δ hδ => ?_⟩
  · have b := ext.bounds.self_of_nhds
    exact (sub u z k).trans (choices coord blocked g pr lo hi hl hh loss hg hp ext q (w := u) (z := z) hd
      (q.atCenter z) (b.1 z) (b.2 z) k hk)
  obtain ⟨A,M,ha,hm,b⟩ := q.near δ hδ
  refine ⟨4*(H*L)*(∑ i, ((g i).guards.length:ℝ))+(A+G),M,by positivity,hm,?_⟩
  filter_upwards [b,ext.bounds] with w hw h₁ z
  refine ⟨sm z,fun k hk => (sub w z k).trans ?_⟩
  exact (choices coord blocked g pr lo hi hl hh loss hg hp ext q (w := w) (z := z) ha
    (hw z) (h₁.1 z) (h₁.2 z) k hk).trans_eq (by ring)

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.choices
#print axioms XuGap.KernelJets.partial_sum
#print axioms XuGap.KernelJets.common
